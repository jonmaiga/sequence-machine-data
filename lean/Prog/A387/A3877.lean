import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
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
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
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
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A387704: Size of the maximum subset S of {1,2,...,n} such that for all a, b, c in S not necessarily distinct, a+b+c is unique up to permutation.

The programs for A387704, there is no canonical definition to state claims against.
-/

/-! ## A387704.P10824303842660455006

`floor(log(∑[A160573(n)]))`
-/

namespace A387704.P10824303842660455006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160573 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ)⌋

end

end A387704.P10824303842660455006

/-! ## A387704.P7254106695076848226

`A055980(∑[A143584(2*n+5)])-3`
-/

namespace A387704.P7254106695076848226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143584 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055980 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - 3

end

end A387704.P7254106695076848226

/-! ## A387704.P11747147526762472696

`floor(log2(A173153(n+1-A037833(n+1))))`
-/

namespace A387704.P11747147526762472696
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A173153 ((n + 1 : ℤ) - A037833 (n + 1)).toNat).toNat

end

end A387704.P11747147526762472696

/-! ## A387704.P1522750812168863430

`floor(log2(A173153(1+n)))`
-/

namespace A387704.P1522750812168863430
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A173153 (1 + n)).toNat

end

end A387704.P1522750812168863430

/-! ## A387704.P14640447746167915555

`A000523(A173153(n+1))`
-/

namespace A387704.P14640447746167915555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A173153 (n + 1)).toNat

end

end A387704.P14640447746167915555

/-! ## A387704.P1146874091215713654

`A284248(A352246(n))`
-/

namespace A387704.P1146874091215713654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284248 (A352246 n).toNat

end

end A387704.P1146874091215713654

/-! ## A387704.P7613320470549522607

`A244317(A172233(n+1))`
-/

namespace A387704.P7613320470549522607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244317 (A172233 (n + 1)).toNat

end

end A387704.P7613320470549522607

/-! ## A387704.P7660572137902489345

`A345379(A326848(n+1))`
-/

namespace A387704.P7660572137902489345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345379 (A326848 (n + 1)).toNat

end

end A387704.P7660572137902489345

/-! ## A387704.P9528860399266458733

`A111972(A130228(n+1))`
-/

namespace A387704.P9528860399266458733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111972 (A130228 (n + 1)).toNat

end

end A387704.P9528860399266458733

/-!
# A387707: a(n) = A337345(A023196(n)), where A337345 is the number of divisors d of n for which A003961(d) > 2*d, and A023196 lists the nondeficient numbers, numbers k such that sigma(k) >= 2*k.

The programs for A387707, the canonical program `A387707.P1369852853517030567` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387707 has offset 1).

The definition of A387707 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023196, A337345, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A387707.P1369852853517030567

`A337345(A023196(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A387707

/-- `A337345(A023196(n+1))` -/
def P1369852853517030567.Spec : Prop :=
  ∀ n, P1369852853517030567.a n = A387707 (n + 1)

theorem P1369852853517030567.correct : P1369852853517030567.Spec := by
  intro n
  simp only [A387707, Nat.add_sub_cancel]

end A387707

/-!
# A387708: a(n) = A337541(A023196(n)), where A337541 is the number of divisors d of n for which sigma(A003961(d)) >= 2*sigma(d), and A023196 lists the nondeficient numbers, numbers k such that sigma(k) >= 2*k.

The programs for A387708, there is no canonical definition to state claims against.
-/

/-! ## A387708.P456126070693026510

`A337541(A023196(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A387708.P456126070693026510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337541 (A023196 (n + 1)).toNat

end

end A387708.P456126070693026510

/-!
# A387710: Numbers k for which A003959(k) < 2*k, where A003959 is multiplicative with a(p^e) = (p+1)^e.

The programs for A387710, the canonical program `A387710.P1843881796241010643` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387710 has offset 1).

The definition of A387710 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A387710.P9350624261168761849

`lt[A348508(n+1), 0]+1`
-/

namespace A387710.P9350624261168761849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348508 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A387710.P9350624261168761849

namespace A387710

/-- `lt[A348508(n+1), 0]+1` -/
def P9350624261168761849.Spec : Prop :=
  ∀ n, (P9350624261168761849.a n : ℤ) = A387710 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9350624261168761849.correct : P9350624261168761849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387710] [A387710.P9350624261168761849.f1, A387710.P9350624261168761849.f2, A387710.P9350624261168761849.a, A387710.P1843881796241010643.f1, A387710.P1843881796241010643.f2, A387710.P1843881796241010643.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A348508, A348508.P7080885370460745572.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a]

end A387710

/-! ## A387710.P1843881796241010643

`lt[A003959(n+1), 2*(n+1)]+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A387710

/-- `lt[A003959(n+1), 2*(n+1)]+1` -/
def P1843881796241010643.Spec : Prop :=
  ∀ n, (P1843881796241010643.a n : ℤ) = A387710 (n + 1)

theorem P1843881796241010643.correct : P1843881796241010643.Spec := by
  intro n
  simp only [A387710, Nat.add_sub_cancel]

end A387710

/-! ## A387710.P7346616509067877716

`lt[A003959(n+1)-(A000027(n+1)+1), n]+1`
-/

namespace A387710.P7346616509067877716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (n + 1) - (A000027 (n + 1) + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A387710.P7346616509067877716

namespace A387710

/-- `lt[A003959(n+1)-(A000027(n+1)+1), n]+1` -/
def P7346616509067877716.Spec : Prop :=
  ∀ n, (P7346616509067877716.a n : ℤ) = A387710 (n + 1)

end A387710

/-! ## A387710.P11894304034213022678

`lt[A348507(n+1), 1+n]+1`
-/

namespace A387710.P11894304034213022678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348507 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A387710.P11894304034213022678

namespace A387710

/-- `lt[A348507(n+1), 1+n]+1` -/
def P11894304034213022678.Spec : Prop :=
  ∀ n, (P11894304034213022678.a n : ℤ) = A387710 (n + 1)

end A387710

/-! ## A387710.P11864913939556615160

`lt[A348507(A028310(n)), n]`
-/

namespace A387710.P11864913939556615160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348507 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A387710.P11864913939556615160

namespace A387710

/-- `lt[A348507(A028310(n)), n]` -/
def P11864913939556615160.Spec : Prop :=
  ∀ n, (P11864913939556615160.a n : ℤ) = A387710 (n + 1)

end A387710

/-! ## A387710.P15702749378416239178

`lt[A003959(A028310(n)), A004277(n)]`
-/

namespace A387710.P15702749378416239178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387710.P15702749378416239178

namespace A387710

/-- `lt[A003959(A028310(n)), A004277(n)]` -/
def P15702749378416239178.Spec : Prop :=
  ∀ n, (P15702749378416239178.a n : ℤ) = A387710 (n + 1)

end A387710

/-! ## A387710.P487213683994805493

`lt[A003415(A008592(n)), A008597(n)]`
-/

namespace A387710.P487213683994805493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A008592 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008597 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387710.P487213683994805493

namespace A387710

/-- `lt[A003415(A008592(n)), A008597(n)]` -/
def P487213683994805493.Spec : Prop :=
  ∀ n, (P487213683994805493.a n : ℤ) = A387710 (n + 1)

end A387710

/-! ## A387710.P254516946484361242

`lt[A315518(A003415(n)), A311447(n)]`
-/

namespace A387710.P254516946484361242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315518 (A003415 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311447 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387710.P254516946484361242

namespace A387710

/-- `lt[A315518(A003415(n)), A311447(n)]` -/
def P254516946484361242.Spec : Prop :=
  ∀ n, (P254516946484361242.a n : ℤ) = A387710 (n + 1)

end A387710

/-! ## A387710.P4815189339558332346

`lt[A314167(A003415(n)), A312935(n)]`
-/

namespace A387710.P4815189339558332346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314167 (A003415 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A312935 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387710.P4815189339558332346

namespace A387710

/-- `lt[A314167(A003415(n)), A312935(n)]` -/
def P4815189339558332346.Spec : Prop :=
  ∀ n, (P4815189339558332346.a n : ℤ) = A387710 (n + 1)

end A387710

/-! ## A387710.P15976477413155825556

`lt[A314167(A003415(n)), A312941(n)]`
-/

namespace A387710.P15976477413155825556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314167 (A003415 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A312941 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387710.P15976477413155825556

namespace A387710

/-- `lt[A314167(A003415(n)), A312941(n)]` -/
def P15976477413155825556.Spec : Prop :=
  ∀ n, (P15976477413155825556.a n : ℤ) = A387710 (n + 1)

end A387710

/-! ## A387710.P7523241666574313439

`lt[A314167(A003415(n)), A312956(n)]`
-/

namespace A387710.P7523241666574313439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314167 (A003415 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A312956 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387710.P7523241666574313439

namespace A387710

/-- `lt[A314167(A003415(n)), A312956(n)]` -/
def P7523241666574313439.Spec : Prop :=
  ∀ n, (P7523241666574313439.a n : ℤ) = A387710 (n + 1)

end A387710

/-! ## A387710.P7544006837510669533

`lt[A168036(3*n), A105514(A049094(n+1))]`
-/

namespace A387710.P7544006837510669533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168036 (3 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105514 (A049094 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387710.P7544006837510669533

namespace A387710

/-- `lt[A168036(3*n), A105514(A049094(n+1))]` -/
def P7544006837510669533.Spec : Prop :=
  ∀ n, (P7544006837510669533.a n : ℤ) = A387710 (n + 1)

end A387710

/-!
# A387711: Numbers k for which A003959(k) > 2*k, where A003959 is multiplicative with a(p^e) = (p+1)^e.

The programs for A387711, the canonical program `A387711.P8670169942287001865` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387711 has offset 1).

The definition of A387711 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A387711.P8670169942287001865

`lt[2*(n+1), A003959(n+1)]+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A387711

/-- `lt[2*(n+1), A003959(n+1)]+1` -/
def P8670169942287001865.Spec : Prop :=
  ∀ n, (P8670169942287001865.a n : ℤ) = A387711 (n + 1)

theorem P8670169942287001865.correct : P8670169942287001865.Spec := by
  intro n
  simp only [A387711, Nat.add_sub_cancel]

end A387711

/-! ## A387711.P1208272330288901104

`∪[A387712(n+1), A387713(n+1)]`
-/

namespace A387711.P1208272330288901104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387712 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387713 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A387711.P1208272330288901104

namespace A387711

/-- `∪[A387712(n+1), A387713(n+1)]` -/
def P1208272330288901104.Spec : Prop :=
  ∀ n, (P1208272330288901104.a n : ℤ) = A387711 (n + 1)

end A387711

/-! ## A387711.P5388415183621998152

`lt[A003946(A387715(n+1))%2, 1]+1`
-/

namespace A387711.P5388415183621998152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003946 (A387715 (n + 1)).toNat) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A387711.P5388415183621998152

namespace A387711

/-- `lt[A003946(A387715(n+1))%2, 1]+1` -/
def P5388415183621998152.Spec : Prop :=
  ∀ n, (P5388415183621998152.a n : ℤ) = A387711 (n + 1)

end A387711

/-! ## A387711.P6046225080921809574

`lt[0, A348508(n+1)]+1`
-/

namespace A387711.P6046225080921809574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348508 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A387711.P6046225080921809574

namespace A387711

/-- `lt[0, A348508(n+1)]+1` -/
def P6046225080921809574.Spec : Prop :=
  ∀ n, (P6046225080921809574.a n : ℤ) = A387711 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6046225080921809574.correct : P6046225080921809574.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387711] [A387711.P6046225080921809574.f1, A387711.P6046225080921809574.f2, A387711.P6046225080921809574.a, A387711.P8670169942287001865.f1, A387711.P8670169942287001865.f2, A387711.P8670169942287001865.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A348508, A348508.P7080885370460745572.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a]

end A387711

/-! ## A387711.P6193655570528160116

`lt[1+n, A348507(n+1)]+1`
-/

namespace A387711.P6193655570528160116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348507 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A387711.P6193655570528160116

namespace A387711

/-- `lt[1+n, A348507(n+1)]+1` -/
def P6193655570528160116.Spec : Prop :=
  ∀ n, (P6193655570528160116.a n : ℤ) = A387711 (n + 1)

end A387711

/-! ## A387711.P3699382546752552241

`lt[0, A348508(A028310(n))]`
-/

namespace A387711.P3699382546752552241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348508 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A387711.P3699382546752552241

namespace A387711

/-- `lt[0, A348508(A028310(n))]` -/
def P3699382546752552241.Spec : Prop :=
  ∀ n, (P3699382546752552241.a n : ℤ) = A387711 (n + 1)

end A387711

/-! ## A387711.P4223115939582868394

`lt[A004277(n), A003959(A028310(n))]`
-/

namespace A387711.P4223115939582868394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387711.P4223115939582868394

namespace A387711

/-- `lt[A004277(n), A003959(A028310(n))]` -/
def P4223115939582868394.Spec : Prop :=
  ∀ n, (P4223115939582868394.a n : ℤ) = A387711 (n + 1)

end A387711

/-! ## A387711.P7465354422704938439

`lt[row(n²+(n+1)²), A064478(n)]`
-/

namespace A387711.P7465354422704938439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (n ^ 2 + (n + 1) ^ 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064478 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A387711.P7465354422704938439

namespace A387711

/-- `lt[row(n²+(n+1)²), A064478(n)]` -/
def P7465354422704938439.Spec : Prop :=
  ∀ n, (P7465354422704938439.a n : ℤ) = A387711 (n + 1)

end A387711

/-! ## A387711.P9057288962315982071

`lt[A005899(n), A064478(n)²]`
-/

namespace A387711.P9057288962315982071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005899 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064478 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387711.P9057288962315982071

namespace A387711

/-- `lt[A005899(n), A064478(n)²]` -/
def P9057288962315982071.Spec : Prop :=
  ∀ n, (P9057288962315982071.a n : ℤ) = A387711 (n + 1)

end A387711

/-! ## A387711.P6294276152119194673

`lt[A000328(3*(n+1)), A303299(A003415(3*n))]`
-/

namespace A387711.P6294276152119194673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000328 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303299 (A003415 (3 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387711.P6294276152119194673

namespace A387711

/-- `lt[A000328(3*(n+1)), A303299(A003415(3*n))]` -/
def P6294276152119194673.Spec : Prop :=
  ∀ n, (P6294276152119194673.a n : ℤ) = A387711 (n + 1)

end A387711

/-!
# A387712: Primitive terms of A387711: numbers k for which A003959(k) > 2*k, but for all whose proper divisors d|k, d<k, A003959(d) <= 2*d.

The programs for A387712, there is no canonical definition to state claims against.
-/

/-! ## A387712.P1667264379181751212

`eq[1, A387715(n+1)]+1`
-/

namespace A387712.P1667264379181751212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387715 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A387712.P1667264379181751212

/-! ## A387712.P5940577465272405476

`filter[A002808(n+1), A387715(#)]`
-/

namespace A387712.P5940577465272405476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A387715 (f1 j).toNat = 1) n)

end

end A387712.P5940577465272405476

/-! ## A387712.P18241602855371237613

`A009056(eq[1, A387715(n+2)])`
-/

namespace A387712.P18241602855371237613
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387715 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A387712.P18241602855371237613

/-! ## A387712.P13681566308249305243

`eq[1, A387715(A028310(n))]`
-/

namespace A387712.P13681566308249305243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387715 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A387712.P13681566308249305243

/-!
# A387713: Nonprimitive terms of A387711: numbers k for which A387715(k) > 1.

The programs for A387713, there is no canonical definition to state claims against.
-/

/-! ## A387713.P3518112893135557624

`lt[1, A387715(1+n)]+1`
-/

namespace A387713.P3518112893135557624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387715 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A387713.P3518112893135557624

/-! ## A387713.P16637596620365063869

`lt[1, A387715(A028310(n))]`
-/

namespace A387713.P16637596620365063869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387715 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A387713.P16637596620365063869

/-! ## A387713.P7935169467363633132

`lt[A268676(A383685(n+1)), A168036(n)]`
-/

namespace A387713.P7935169467363633132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268676 (A383685 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168036 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387713.P7935169467363633132

/-! ## A387713.P15841490819586692579

`lt[A053669(A017221(3*(1+n))), A168036(n)]`
-/

namespace A387713.P15841490819586692579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053669 (A017221 (3 * (1 + n))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168036 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387713.P15841490819586692579

/-! ## A387713.P14723264953354957604

`lt[A268676(A245444(3*n+4)), A168036(n)]`
-/

namespace A387713.P14723264953354957604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268676 (A245444 (3 * n + 4)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168036 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387713.P14723264953354957604

/-! ## A387713.P9467098102191324676

`lt[A060950(A306469(2*n+1)), A168036(n)]`
-/

namespace A387713.P9467098102191324676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060950 (A306469 (2 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168036 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387713.P9467098102191324676

/-! ## A387713.P12596999338125818403

`lt[A034074(n+3), A034074(A003415(n))]`
-/

namespace A387713.P12596999338125818403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034074 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034074 (A003415 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387713.P12596999338125818403

/-! ## A387713.P11332928603722945044

`lt[A010874(A006567(n+1)), A168036(n)]`
-/

namespace A387713.P11332928603722945044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010874 (A006567 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168036 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387713.P11332928603722945044

/-! ## A387713.P4859389480044782340

`lt[A049076(A116371(n+1)), A168036(n)]`
-/

namespace A387713.P4859389480044782340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049076 (A116371 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168036 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387713.P4859389480044782340

/-!
# A387714: E.g.f. A(x) satisfies A(x) = 1 + x*exp(x^2)*A(x)^2.

The programs for A387714, the canonical program `A387714.P7551135850345193575` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387714 has offset 0).

The definition of A387714 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387714.P7551135850345193575

`n!*∑{#}[floor(n/2), (n-2*#)^#*A000108(n-2*#)/#!]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A387714

/-- `n!*∑{#}[floor(n/2), (n-2*#)^#*A000108(n-2*#)/#!]` -/
def P7551135850345193575.Spec : Prop :=
  ∀ n, P7551135850345193575.a n = (A387714 n : ℚ)

end A387714

/-!
# A387715: Number of divisors d of n for which A003959(d) > 2*d, where A003959 is multiplicative with a(p^e) = (p+1)^e.

The programs for A387715, there is no canonical definition to state claims against.
-/

/-! ## A387715.P6071428846612352255

`A384480(A036583(3*n)*A368413(3*(n+1)))`
-/

namespace A387715.P6071428846612352255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384480 (A036583 (3 * n) * A368413 (3 * (n + 1))).toNat

end

end A387715.P6071428846612352255

/-! ## A387715.P4891975864049967944

`A049419(A298882(n+1))-A318369(n+1)`
-/

namespace A387715.P4891975864049967944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049419 (A298882 (n + 1)).toNat - A318369 (n + 1)

end

end A387715.P4891975864049967944

/-! ## A387715.P16159340601251098133

`A056626(A298822(n+1))`
-/

namespace A387715.P16159340601251098133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056626 (A298822 (n + 1)).toNat

end

end A387715.P16159340601251098133

/-! ## A387715.P6678308803456636017

`C(A048105(n+1), A337565(A009766(n)))`
-/

namespace A387715.P6678308803456636017
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A048105 (n + 1)).toNat (A337565 (A009766 n).toNat).toNat

end

end A387715.P6678308803456636017

/-! ## A387715.P17136651258735725115

`A065966(A268448(n+5))%A336424(n+1)`
-/

namespace A387715.P17136651258735725115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065966 (A268448 (n + 5)).toNat) (A336424 (n + 1))

end

end A387715.P17136651258735725115

/-!
# A387716: Greatest divisor d of n such that sigma(d) < 2*d < A003961(d), or 1 if no such divisor exists, where A003961 is fully multiplicative with a(p) = nextprime(p).

The programs for A387716, there is no canonical definition to state claims against.
-/

/-! ## A387716.P14733982433908856428

`A378664(n+1)-A353836(A175240(n+3))`
-/

namespace A387716.P14733982433908856428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378664 (n + 1) - A353836 (A175240 (n + 3)).toNat

end

end A387716.P14733982433908856428

/-!
# A387717: Greatest deficient divisor of n.

The programs for A387717, there is no canonical definition to state claims against.
-/

/-! ## A387717.P9589005678607039972

`(n+1)/A387718(n+1)`
-/

namespace A387717.P9589005678607039972
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A387718 (n + 1) : ℚ)

end

end A387717.P9589005678607039972

/-! ## A387717.P11949768459752093352

`(1+n)/A378660(A256017(n+1))`
-/

namespace A387717.P11949768459752093352
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A378660 (A256017 (n + 1)).toNat : ℚ)

end

end A387717.P11949768459752093352

/-! ## A387717.P14732228854619540299

`(1+n)/A378660(A004928(n+1))`
-/

namespace A387717.P14732228854619540299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A378660 (A004928 (n + 1)).toNat : ℚ)

end

end A387717.P14732228854619540299

/-! ## A387717.P12734763811015887793

`A125746(n+1)-A000122(A078408(n+3))`
-/

namespace A387717.P12734763811015887793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125746 (n + 1) - A000122 (A078408 (n + 3)).toNat

end

end A387717.P12734763811015887793

/-! ## A387717.P18131648720176840147

`(n+1)/A325534(∑{d}[n+1, val(#², n+1+#)]+1)%A364674(2*n+3)`
-/

namespace A387717.P18131648720176840147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.tmod (A325534 (∑ d ∈ Nat.divisors (f1 n), SequenceMachineLib.valuation (d ^ 2) (n + 1 + d) + 1)) (A364674 (2 * n + 3)) : ℚ)

end

end A387717.P18131648720176840147

/-!
# A387718: Smallest divisor d of n such that n/d is deficient, i.e., sigma(n/d) < 2*(n/d).

The programs for A387718, there is no canonical definition to state claims against.
-/

/-! ## A387718.P16974988494098895599

`(n+1)/A387717(n+1)`
-/

namespace A387718.P16974988494098895599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A387717 (n + 1) : ℚ)

end

end A387718.P16974988494098895599

/-! ## A387718.P9031908326881754909

`A378660(A256017(1+n))`
-/

namespace A387718.P9031908326881754909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378660 (A256017 (1 + n)).toNat

end

end A387718.P9031908326881754909

/-! ## A387718.P7878684250563860892

`A378660(A004928(1+n))`
-/

namespace A387718.P7878684250563860892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378660 (A004928 (1 + n)).toNat

end

end A387718.P7878684250563860892

/-! ## A387718.P590613572008425781

`A300826(A054496(n+1))`
-/

namespace A387718.P590613572008425781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300826 (A054496 (n + 1)).toNat

end

end A387718.P590613572008425781

/-! ## A387718.P14553572177777719359

`A179953(A113196(n+1))`
-/

namespace A387718.P14553572177777719359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179953 (A113196 (n + 1)).toNat

end

end A387718.P14553572177777719359

/-!
# A387720: Numbers k for which A107758(k) < 2*k, where A107758 is sigma+, multiplicative function with a(p^e) = 1+sigma(p^e).

The programs for A387720, the canonical program `A387720.P14118648609453806553` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387720 has offset 1).

The definition of A387720 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4432 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A387720.P14118648609453806553

`lt[A107758(n+1), 2*(n+1)]+1`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A387720

/-- `lt[A107758(n+1), 2*(n+1)]+1` -/
def P14118648609453806553.Spec : Prop :=
  ∀ n, (P14118648609453806553.a n : ℤ) = A387720 (n + 1)

theorem P14118648609453806553.correct : P14118648609453806553.Spec := by
  intro n
  simp only [A387720, Nat.add_sub_cancel]

end A387720

/-! ## A387720.P3710228084503036447

`∩[A084820(n+1), A336358(n+1)]`
-/

namespace A387720.P3710228084503036447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084820 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336358 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A387720.P3710228084503036447

namespace A387720

/-- `∩[A084820(n+1), A336358(n+1)]` -/
def P3710228084503036447.Spec : Prop :=
  ∀ n, (P3710228084503036447.a n : ℤ) = A387720 (n + 1)

end A387720

/-! ## A387720.P1157855915341748323

`∩[A084820(n+1), A381432(n+1)]`
-/

namespace A387720.P1157855915341748323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084820 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381432 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A387720.P1157855915341748323

namespace A387720

/-- `∩[A084820(n+1), A381432(n+1)]` -/
def P1157855915341748323.Spec : Prop :=
  ∀ n, (P1157855915341748323.a n : ℤ) = A387720 (n + 1)

end A387720

/-! ## A387720.P1600015833953804594

`lt[A032741(n), A024363(A212959(n))]`
-/

namespace A387720.P1600015833953804594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024363 (A212959 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387720.P1600015833953804594

namespace A387720

/-- `lt[A032741(n), A024363(A212959(n))]` -/
def P1600015833953804594.Spec : Prop :=
  ∀ n, (P1600015833953804594.a n : ℤ) = A387720 (n + 1)

end A387720

/-! ## A387720.P12553296793013793753

`record[A336898(comp[A093005(n+1)])]`
-/

namespace A387720.P12553296793013793753
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093005 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336898 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A387720.P12553296793013793753

namespace A387720

/-- `record[A336898(comp[A093005(n+1)])]` -/
def P12553296793013793753.Spec : Prop :=
  ∀ n, P12553296793013793753.a n = A387720 (n + 1)

end A387720

/-!
# A387721: Numbers k for which A107758(k) > 2*k, where A107758 is sigma+, multiplicative function with a(p^e) = 1+sigma(p^e).

The programs for A387721, the canonical program `A387721.P8750990091940802958` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387721 has offset 1).

The definition of A387721 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5554 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A387721.P10553293970377822591

`∪[A387722(1+n), A387723(n+1)]`
-/

namespace A387721.P10553293970377822591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387722 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387723 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A387721.P10553293970377822591

namespace A387721

/-- `∪[A387722(1+n), A387723(n+1)]` -/
def P10553293970377822591.Spec : Prop :=
  ∀ n, (P10553293970377822591.a n : ℤ) = A387721 (n + 1)

end A387721

/-! ## A387721.P6119408943771449255

`lt[2, A000040(1+A387725(n+1))]+1`
-/

namespace A387721.P6119408943771449255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (1 + A387725 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A387721.P6119408943771449255

namespace A387721

/-- `lt[2, A000040(1+A387725(n+1))]+1` -/
def P6119408943771449255.Spec : Prop :=
  ∀ n, (P6119408943771449255.a n : ℤ) = A387721 (n + 1)

end A387721

/-! ## A387721.P8750990091940802958

`lt[2*(n+1), A107758(n+1)]+1`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A387721

/-- `lt[2*(n+1), A107758(n+1)]+1` -/
def P8750990091940802958.Spec : Prop :=
  ∀ n, (P8750990091940802958.a n : ℤ) = A387721 (n + 1)

theorem P8750990091940802958.correct : P8750990091940802958.Spec := by
  intro n
  simp only [A387721, Nat.add_sub_cancel]

end A387721

/-! ## A387721.P7796486776161913289

`lt[A014567(n+1), A002202(A225244(n))]`
-/

namespace A387721.P7796486776161913289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002202 (A225244 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387721.P7796486776161913289

namespace A387721

/-- `lt[A014567(n+1), A002202(A225244(n))]` -/
def P7796486776161913289.Spec : Prop :=
  ∀ n, (P7796486776161913289.a n : ℤ) = A387721 (n + 1)

end A387721

/-! ## A387721.P9896456451384971913

`lt[A045344(n+1), A037123(A225244(n))]`
-/

namespace A387721.P9896456451384971913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037123 (A225244 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387721.P9896456451384971913

namespace A387721

/-- `lt[A045344(n+1), A037123(A225244(n))]` -/
def P9896456451384971913.Spec : Prop :=
  ∀ n, (P9896456451384971913.a n : ℤ) = A387721 (n + 1)

end A387721

/-!
# A387722: Numbers k for which A107758(k) > 2*k, but for all whose proper divisors d|k, d<k, A107758(d) <= 2*d.

The programs for A387722, there is no canonical definition to state claims against.
-/

/-! ## A387722.P2046353929642194167

`filter[A162730(n+1), A387725(#)]`
-/

namespace A387722.P2046353929642194167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162730 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A387725 (f1 j).toNat = 1) n)

end

end A387722.P2046353929642194167

/-! ## A387722.P16491684574101815730

`∩[A032517(n), A162730(n+1)]`
-/

namespace A387722.P16491684574101815730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032517 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162730 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A387722.P16491684574101815730

/-! ## A387722.P7375202412653245832

`∩[A162730(n+1), A387721(n+1)]`
-/

namespace A387722.P7375202412653245832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162730 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387721 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A387722.P7375202412653245832

/-! ## A387722.P5440378153152697864

`filter[A351096(n+1), A387725(#)]`
-/

namespace A387722.P5440378153152697864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351096 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A387725 (f1 j).toNat = 1) n)

end

end A387722.P5440378153152697864

/-! ## A387722.P1003427439655352248

`∩[A351096(n+1), A387721(n+1)]`
-/

namespace A387722.P1003427439655352248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351096 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387721 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A387722.P1003427439655352248

/-!
# A387723: Numbers k for which A107758(k) > 2*k, and also for some of the proper divisors d|k, d<k, A107758(d) > 2*d.

The programs for A387723, there is no canonical definition to state claims against.
-/

/-! ## A387723.P5685023279135446410

`lt[A095346(n+2)+1, A066882(n)]`
-/

namespace A387723.P5685023279135446410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095346 (n + 2) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066882 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A387723.P5685023279135446410

/-! ## A387723.P4549484600833057088

`∩[A102467(n+1), A355670(n+1)]`
-/

namespace A387723.P4549484600833057088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102467 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A387723.P4549484600833057088

/-! ## A387723.P16807176230559692309

`∩[A033942(n+1), A340325(n+1)]`
-/

namespace A387723.P16807176230559692309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033942 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340325 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A387723.P16807176230559692309

/-! ## A387723.P17222362307291116238

`∩[A058080(n+1), A340325(n+1)]`
-/

namespace A387723.P17222362307291116238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058080 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340325 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A387723.P17222362307291116238

/-! ## A387723.P8541016934948055656

`∩[A102467(n+1), A340325(n+1)]`
-/

namespace A387723.P8541016934948055656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102467 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340325 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A387723.P8541016934948055656

/-!
# A387725: Number of unitary divisors d of n for which A107758(d) > 2*d, where A107758 is sigma+, multiplicative function with a(p^e) = 1+sigma(p^e).

The programs for A387725, there is no canonical definition to state claims against.
-/

/-! ## A387725.P1207668710756239563

`A000295(gcd(A001221(n+1), A186748(n+4)))`
-/

namespace A387725.P1207668710756239563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000295 (Int.gcd (A001221 (n + 1)) (A186748 (n + 4)))

end

end A387725.P1207668710756239563

/-! ## A387725.P15889140930297956128

`A335484(A335442(n+1))%A335449(n+1)`
-/

namespace A387725.P15889140930297956128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A335484 (A335442 (n + 1)).toNat) (A335449 (n + 1))

end

end A387725.P15889140930297956128

/-! ## A387725.P3872868389427300147

`A141213(A365394(3*(n+1)))%A336391(A046523(n+1))`
-/

namespace A387725.P3872868389427300147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A141213 (A365394 (3 * (n + 1))).toNat) (A336391 (A046523 (n + 1)).toNat)

end

end A387725.P3872868389427300147

/-! ## A387725.P12017701427103773646

`and(A093319(n+1), A327517(n+1))`
-/

namespace A387725.P12017701427103773646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A093319 (n + 1)) (A327517 (n + 1))

end

end A387725.P12017701427103773646

/-! ## A387725.P6170007090551347627

`and(A093319(n+1), A376504(n+1))`
-/

namespace A387725.P6170007090551347627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A093319 (n + 1)) (A376504 (n + 1))

end

end A387725.P6170007090551347627

/-!
# A387726: Powerful part of the sum of divisors of n: a(n) = A057521(A000203(n)).

The programs for A387726, the canonical program `A387726.P10728749570483671412` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387726 has offset 1).

The definition of A387726 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A057521(A000203(n+1))` (program `A387726.P10728749570483671412`, by `A387726.P10728749570483671412.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A387726.P18344658017813317507

`A064549(A387156(n+1))`
-/

namespace A387726.P18344658017813317507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064549 (A387156 (n + 1)).toNat

end

end A387726.P18344658017813317507

namespace A387726

/-- `A064549(A387156(n+1))` -/
def P18344658017813317507.Spec : Prop :=
  ∀ n, P18344658017813317507.a n = A387726 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18344658017813317507.correct : P18344658017813317507.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387726] [A387726.P18344658017813317507.a, A387726.P10728749570483671412.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A057521, A057521.P7284310941140114823.a, A064549, A064549.P18019400484953624932.a, A387156, A387156.P9057070292798782768.a, A003557, A003557.P6364735403900941810.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A387726

/-! ## A387726.P10728749570483671412

`A057521(A000203(n+1))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A387726

/-- `A057521(A000203(n+1))` -/
def P10728749570483671412.Spec : Prop :=
  ∀ n, P10728749570483671412.a n = A387726 (n + 1)

theorem P10728749570483671412.correct : P10728749570483671412.Spec := by
  intro n
  simp only [A387726, Nat.add_sub_cancel]

end A387726

/-! ## A387726.P14419836871069707827

`∑{d}[n+1, #]/A055231(∑{d}[n+1, #])`
-/

namespace A387726.P14419836871069707827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / (A055231 (∑ d ∈ Nat.divisors (f2 n), d) : ℚ)

end

end A387726.P14419836871069707827

namespace A387726

/-- `∑{d}[n+1, #]/A055231(∑{d}[n+1, #])` -/
def P14419836871069707827.Spec : Prop :=
  ∀ n, P14419836871069707827.a n = (A387726 (n + 1) : ℚ)

end A387726

/-! ## A387726.P1730501592481732197

`A057521(∑{d}[1+n, #])`
-/

namespace A387726.P1730501592481732197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057521 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A387726.P1730501592481732197

namespace A387726

/-- `A057521(∑{d}[1+n, #])` -/
def P1730501592481732197.Spec : Prop :=
  ∀ n, P1730501592481732197.a n = A387726 (n + 1)

end A387726

/-! ## A387726.P9577587007211934842

`gcd(∑{d}[n+1, #], A351244(∑{d}[n+1, #]))`
-/

namespace A387726.P9577587007211934842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A351244 (∑ d ∈ Nat.divisors (f2 n), d))

end

end A387726.P9577587007211934842

namespace A387726

/-- `gcd(∑{d}[n+1, #], A351244(∑{d}[n+1, #]))` -/
def P9577587007211934842.Spec : Prop :=
  ∀ n, (P9577587007211934842.a n : ℤ) = A387726 (n + 1)

end A387726

/-!
# A387727: Numbers k such that the powerful part of the sum of divisors of k (A387726) is greater than or equal to k.

The programs for A387727, the canonical program `A387727.P7943591316893590562` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387727 has offset 1).

The definition of A387727 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 871 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A387727.P7943591316893590562

`comp[A387728(n+1)-1]+1`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A387727

/-- `comp[A387728(n+1)-1]+1` -/
def P7943591316893590562.Spec : Prop :=
  ∀ n, (P7943591316893590562.a n : ℤ) = A387727 (n + 1)

theorem P7943591316893590562.correct : P7943591316893590562.Spec := by
  intro n
  simp only [A387727, Nat.add_sub_cancel]

end A387727

/-!
# A387728: Numbers k such that the powerful part of the sum of divisors of k (A387726) is less than k.

The programs for A387728, the canonical program `A387728.P12558144183525184501` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387728 has offset 1).

The definition of A387728 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9195 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A387728.P12558144183525184501

`lt[A387726(1+n), n+1]+1`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A387728

/-- `lt[A387726(1+n), n+1]+1` -/
def P12558144183525184501.Spec : Prop :=
  ∀ n, (P12558144183525184501.a n : ℤ) = A387728 (n + 1)

theorem P12558144183525184501.correct : P12558144183525184501.Spec := by
  intro n
  simp only [A387728, Nat.add_sub_cancel]

end A387728

/-! ## A387728.P12349335765316547014

`lt[A387726(A028310(n)), n]`
-/

namespace A387728.P12349335765316547014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387726 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A387728.P12349335765316547014

namespace A387728

/-- `lt[A387726(A028310(n)), n]` -/
def P12349335765316547014.Spec : Prop :=
  ∀ n, (P12349335765316547014.a n : ℤ) = A387728 (n + 1)

end A387728

/-! ## A387728.P85238204826864779

`lt[A057521(A000203(1+n)), n+1]+1`
-/

namespace A387728.P85238204826864779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057521 (A000203 (1 + n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A387728.P85238204826864779

namespace A387728

/-- `lt[A057521(A000203(1+n)), n+1]+1` -/
def P85238204826864779.Spec : Prop :=
  ∀ n, (P85238204826864779.a n : ℤ) = A387728 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P85238204826864779.correct : P85238204826864779.Spec := by
  sequence_tactic Tactics.offset_window_closers [A387728] [A387728.P85238204826864779.f1, A387728.P85238204826864779.f2, A387728.P85238204826864779.a, A387728.P12558144183525184501.f1, A387728.P12558144183525184501.f2, A387728.P12558144183525184501.a] []

end A387728

/-! ## A387728.P12990237667753187434

`lt[A295879(A072861(n+1))%2, 1]+1`
-/

namespace A387728.P12990237667753187434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A295879 (A072861 (n + 1)).toNat) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A387728.P12990237667753187434

namespace A387728

/-- `lt[A295879(A072861(n+1))%2, 1]+1` -/
def P12990237667753187434.Spec : Prop :=
  ∀ n, (P12990237667753187434.a n : ℤ) = A387728 (n + 1)

end A387728

/-! ## A387728.P15561719030007419783

`lt[and(1, A295879(A000203(n+1)²)), 1]+1`
-/

namespace A387728.P15561719030007419783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A295879 (A000203 (n + 1) ^ 2).toNat)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A387728.P15561719030007419783

namespace A387728

/-- `lt[and(1, A295879(A000203(n+1)²)), 1]+1` -/
def P15561719030007419783.Spec : Prop :=
  ∀ n, (P15561719030007419783.a n : ℤ) = A387728 (n + 1)

end A387728

/-!
# A387732: Highly powerful numbers that are perfect powers.

The programs for A387732, there is no canonical definition to state claims against.
-/

/-! ## A387732.P11979580882701195910

`∩[A005934(n+1), A368681(n+1)]`
-/

namespace A387732.P11979580882701195910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005934 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368681 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A387732.P11979580882701195910

/-! ## A387732.P4394915667297103578

`∩[A001597(n+1), A005934(n+1)]`
-/

namespace A387732.P4394915667297103578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005934 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A387732.P4394915667297103578

/-! ## A387732.P12991092097586530967

`filter[A005934(n+1), A075802(#)]`
-/

namespace A387732.P12991092097586530967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005934 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A387732.P12991092097586530967

/-! ## A387732.P9886314787740501974

`filter[A349111(n+1), A075802(#)]`
-/

namespace A387732.P9886314787740501974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349111 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A387732.P9886314787740501974

/-! ## A387732.P14749166614056992774

`filter[A349111(n+1), A373550(#)]`
-/

namespace A387732.P14749166614056992774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349111 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373550 (f1 j).toNat = 1) n)

end

end A387732.P14749166614056992774

/-!
# A387734: Expansion of (1/x) * Series_Reversion( x / ((1+x)^2 * (1+x^3*(1+x))) ).

The programs for A387734, the canonical program `A387734.P11628801153974302354` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387734 has offset 0).

The definition of A387734 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387734.P11628801153974302354

`1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(2*n+#+2, n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387734

/-- `1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(2*n+#+2, n-3*#)]` -/
def P11628801153974302354.Spec : Prop :=
  ∀ n, P11628801153974302354.a n = (A387734 n : ℚ)

end A387734

/-! ## A387734.P6790736075147809945

`A387669(n)-A044940(A007613(n))`
-/

namespace A387734.P6790736075147809945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387669 n - A044940 (A007613 n).toNat

end

end A387734.P6790736075147809945

namespace A387734

/-- `A387669(n)-A044940(A007613(n))` -/
def P6790736075147809945.Spec : Prop :=
  ∀ n, P6790736075147809945.a n = A387734 n

end A387734

/-! ## A387734.P8536116176031496477

`A387669(n)-A025441(A151245(n))`
-/

namespace A387734.P8536116176031496477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387669 n - A025441 (A151245 n).toNat

end

end A387734.P8536116176031496477

namespace A387734

/-- `A387669(n)-A025441(A151245(n))` -/
def P8536116176031496477.Spec : Prop :=
  ∀ n, P8536116176031496477.a n = A387734 n

end A387734

/-!
# A387735: Number of partitions of n such that the largest part is >= n/2 and adjacent parts differ by at least 2.

The programs for A387735, there is no canonical definition to state claims against.
-/

/-! ## A387735.P13988063436563081067

`A287355(A268188(n+1))`
-/

namespace A387735.P13988063436563081067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287355 (A268188 (n + 1)).toNat

end

end A387735.P13988063436563081067

/-! ## A387735.P2102097474854226639

`A367329(A342497(n+1))`
-/

namespace A387735.P2102097474854226639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367329 (A342497 (n + 1)).toNat

end

end A387735.P2102097474854226639

/-! ## A387735.P921783517216670130

`A319951(A240144(2*(n+1))-A239880(2*n))`
-/

namespace A387735.P921783517216670130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319951 (A240144 (2 * (n + 1) + 64) - A239880 (2 * n)).toNat

end

end A387735.P921783517216670130

/-! ## A387735.P12155372537910062186

`∑{#}[row(A325468(3*n+4)), (#%3)%2]`
-/

namespace A387735.P12155372537910062186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A325468 (3 * n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), k % 3 % 2

end

end A387735.P12155372537910062186

/-! ## A387735.P1943828362947741976

`A319951(A325535(n+1)+A089942(n))`
-/

namespace A387735.P1943828362947741976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319951 (A325535 (n + 1) + A089942 n).toNat

end

end A387735.P1943828362947741976

/-!
# A387736: Number of partitions of n such that the largest part is >= n/2, adjacent parts differ by at least 2, and the smallest part >= 2.

The programs for A387736, there is no canonical definition to state claims against.
-/

/-! ## A387736.P5206895600120869403

`A319951(A386638(n))`
-/

namespace A387736.P5206895600120869403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319951 (A386638 n).toNat

end

end A387736.P5206895600120869403

/-!
# A387737: Number of partitions of n such that the largest part is >= n/2 and if the partition has k parts then the smallest part is >= k.

The programs for A387737, there is no canonical definition to state claims against.
-/

/-! ## A387737.P11380645772670986722

`∑{#}[A065033(n), A003106(#)]`
-/

namespace A387737.P11380645772670986722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A003106 k

end

end A387737.P11380645772670986722

/-! ## A387737.P5044723093882191890

`∑{#}[A110654(n), A003106(#)]`
-/

namespace A387737.P5044723093882191890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A003106 k

end

end A387737.P5044723093882191890

/-! ## A387737.P17428386196010052663

`∑{#}[A023416(A060546(n)), A003106(#)]`
-/

namespace A387737.P17428386196010052663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (A060546 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A003106 k

end

end A387737.P17428386196010052663

/-! ## A387737.P13420002657192793981

`A292582(A056449(n))`
-/

namespace A387737.P13420002657192793981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292582 (A056449 n).toNat

end

end A387737.P13420002657192793981

/-! ## A387737.P3512235822756309911

`A127321(A152113(n+2))`
-/

namespace A387737.P3512235822756309911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127321 (A152113 (n + 2)).toNat

end

end A387737.P3512235822756309911

/-!
# A387739: Number of partitions of n such that the largest part is >= n/2 and each part is congruent to 1 or 4 (mod 5).

The programs for A387739, there is no canonical definition to state claims against.
-/

/-! ## A387739.P13111715886104977435

`A329320(xor(A001285(n+3), A316194(n+1)))`
-/

namespace A387739.P13111715886104977435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329320 (Int.xor (A001285 (n + 3)) (A316194 (n + 1))).toNat

end

end A387739.P13111715886104977435

/-!
# A387741: Positive integers that cannot be represented as the sum plus product of a multiset of at least two integers greater than 1.

The programs for A387741, there is no canonical definition to state claims against.
-/

/-! ## A387741.P16547783890473468497

`eq[A349615(n+1), A377128(n+1)]`
-/

namespace A387741.P16547783890473468497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349615 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377128 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A387741.P16547783890473468497

/-! ## A387741.P15356600285194914523

`A254636(A077342(n+2))`
-/

namespace A387741.P15356600285194914523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254636 (A077342 (n + 2)).toNat

end

end A387741.P15356600285194914523

/-! ## A387741.P17494966476297427255

`eq[A151660(n), A255361(n)]`
-/

namespace A387741.P17494966476297427255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151660 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255361 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A387741.P17494966476297427255

/-! ## A387741.P13851341160270572599

`eq[A137579(n), A349615(n+1)]`
-/

namespace A387741.P13851341160270572599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137579 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349615 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A387741.P13851341160270572599

/-! ## A387741.P15447160820604923972

`eq[A151660(n), A349615(n+1)]`
-/

namespace A387741.P15447160820604923972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151660 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349615 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A387741.P15447160820604923972

/-!
# A387742: a(n) = (1/2) * Sum_{k=0..n-1} binomial(4*n,4*k+2).

The programs for A387742, the canonical program `A387742.P12791655691872336082` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387742 has offset 0).

The definition of A387742 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387742.P511023872233824437

`ogf((3x-8x^2)/(1-12x-64x^2))`
-/

namespace A387742.P511023872233824437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -8] [1, -12, -64] n

end

end A387742.P511023872233824437

namespace A387742

/-- `ogf((3x-8x^2)/(1-12x-64x^2))` -/
def P511023872233824437.Spec : Prop :=
  ∀ n, P511023872233824437.a n = A387742 n

/-- Found by the tactic `generating_function`. -/
theorem P511023872233824437.correct : P511023872233824437.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A387742, Nat.add_sub_cancel, A387742.P511023872233824437.a, A387742.P12791655691872336082.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A387742

/-! ## A387742.P12791655691872336082

`12*a(n-1)+64*a(n-2)` with `a(0)=0, a(1)=3, a(2)=28`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387742

/-- `12*a(n-1)+64*a(n-2)` -/
def P12791655691872336082.Spec : Prop :=
  ∀ n, (P12791655691872336082.a n : ℤ) = A387742 n

theorem P12791655691872336082.correct : P12791655691872336082.Spec := by
  intro n
  simp only [A387742]

end A387742

/-! ## A387742.P15005968367748997826

`1/2*∑{#}[n-1, C(4*n, 4*#+2)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A387742.P15005968367748997826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (4 * n) (4 * k + 2) : ℕ) : ℚ)

end

end A387742.P15005968367748997826

namespace A387742

/-- `1/2*∑{#}[n-1, C(4*n, 4*#+2)]` -/
def P15005968367748997826.Spec : Prop :=
  ∀ n, P15005968367748997826.a n = (A387742 n : ℚ)

end A387742

/-! ## A387742.P2646965299976703436

`A038505(A131098(n+1))`
-/

namespace A387742.P2646965299976703436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038505 (A131098 (n + 1)).toNat

end

end A387742.P2646965299976703436

namespace A387742

/-- `A038505(A131098(n+1))` -/
def P2646965299976703436.Spec : Prop :=
  ∀ n, P2646965299976703436.a n = A387742 n

end A387742

/-! ## A387742.P16688678377769252151

`A038504(A008574(n)-1)`
-/

namespace A387742.P16688678377769252151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038504 (A008574 n - 1).toNat

end

end A387742.P16688678377769252151

namespace A387742

/-- `A038504(A008574(n)-1)` -/
def P16688678377769252151.Spec : Prop :=
  ∀ n, P16688678377769252151.a n = A387742 n

end A387742

/-! ## A387742.P8329012776263108109

`record[A009545(2*n)+A009545(n)]`
-/

namespace A387742.P8329012776263108109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009545 (2 * n) + A009545 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A387742.P8329012776263108109

namespace A387742

/-- `record[A009545(2*n)+A009545(n)]` -/
def P8329012776263108109.Spec : Prop :=
  ∀ n, P8329012776263108109.a n = A387742 n

end A387742

/-! ## A387742.P812983782935024709

`record[A033999(3*(n+1))*A038505(2*n+1)]`
-/

namespace A387742.P812983782935024709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (3 * (n + 1)) * A038505 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A387742.P812983782935024709

namespace A387742

/-- `record[A033999(3*(n+1))*A038505(2*n+1)]` -/
def P812983782935024709.Spec : Prop :=
  ∀ n, P812983782935024709.a n = A387742 n

end A387742

/-!
# A387743: a(n) = (1/5) * Sum_{k=0..n-1} binomial(5*n,5*k+1).

The programs for A387743, the canonical program `A387743.P5774746120698566391` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387743 has offset 0).

The definition of A387743 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387743.P468633259973433093

`ogf((x+23x^2)/(1-21x-353x^2+32x^3))`
-/

namespace A387743.P468633259973433093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 23] [1, -21, -353, 32] n

end

end A387743.P468633259973433093

namespace A387743

/-- `ogf((x+23x^2)/(1-21x-353x^2+32x^3))` -/
def P468633259973433093.Spec : Prop :=
  ∀ n, P468633259973433093.a n = A387743 n

/-- Found by the tactic `generating_function`. -/
theorem P468633259973433093.correct : P468633259973433093.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A387743, Nat.add_sub_cancel, A387743.P468633259973433093.a, A387743.P5774746120698566391.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A387743

/-! ## A387743.P5774746120698566391

`21*a(n-1)+353*a(n-2)-32*a(n-3)` with `a(0)=0, a(1)=1, a(2)=44`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387743

/-- `21*a(n-1)+353*a(n-2)-32*a(n-3)` -/
def P5774746120698566391.Spec : Prop :=
  ∀ n, P5774746120698566391.a n = A387743 n

theorem P5774746120698566391.correct : P5774746120698566391.Spec := by
  intro n
  simp only [A387743]

end A387743

/-! ## A387743.P1559122676465256731

`1/5*∑{#}[n-1, C(5*n, 5*#+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A387743.P1559122676465256731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 5 * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (5 * n) (5 * k + 1) : ℕ) : ℚ)

end

end A387743.P1559122676465256731

namespace A387743

/-- `1/5*∑{#}[n-1, C(5*n, 5*#+1)]` -/
def P1559122676465256731.Spec : Prop :=
  ∀ n, P1559122676465256731.a n = (A387743 n : ℚ)

end A387743

/-!
# A387744: a(n) = (1/5) * Sum_{k=0..n-1} binomial(5*n,5*k+2).

The programs for A387744, the canonical program `A387744.P3944545666817136554` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387744 has offset 0).

The definition of A387744 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387744.P13720388534737230587

`ogf((2x-9x^2)/(1-21x-353x^2+32x^3))`
-/

namespace A387744.P13720388534737230587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -9] [1, -21, -353, 32] n

end

end A387744.P13720388534737230587

namespace A387744

/-- `ogf((2x-9x^2)/(1-21x-353x^2+32x^3))` -/
def P13720388534737230587.Spec : Prop :=
  ∀ n, P13720388534737230587.a n = A387744 n

/-- Found by the tactic `generating_function`. -/
theorem P13720388534737230587.correct : P13720388534737230587.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A387744, Nat.add_sub_cancel, A387744.P13720388534737230587.a, A387744.P3944545666817136554.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A387744

/-! ## A387744.P3944545666817136554

`21*a(n-1)+353*a(n-2)-32*a(n-3)` with `a(0)=0, a(1)=2, a(2)=33`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387744

/-- `21*a(n-1)+353*a(n-2)-32*a(n-3)` -/
def P3944545666817136554.Spec : Prop :=
  ∀ n, P3944545666817136554.a n = A387744 n

theorem P3944545666817136554.correct : P3944545666817136554.Spec := by
  intro n
  simp only [A387744]

end A387744

/-! ## A387744.P4861286126168715737

`1/5*∑{#}[n-1, C(5*n, 5*#+2)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A387744.P4861286126168715737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 5 * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (5 * n) (5 * k + 2) : ℕ) : ℚ)

end

end A387744.P4861286126168715737

namespace A387744

/-- `1/5*∑{#}[n-1, C(5*n, 5*#+2)]` -/
def P4861286126168715737.Spec : Prop :=
  ∀ n, P4861286126168715737.a n = (A387744 n : ℚ)

end A387744

/-! ## A387744.P6014153186338345672

`A139714(A047220(3*n+1))/5`
-/

namespace A387744.P6014153186338345672
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139714 (A047220 (3 * n + 1)).toNat : ℚ) / 5

end

end A387744.P6014153186338345672

namespace A387744

/-- `A139714(A047220(3*n+1))/5` -/
def P6014153186338345672.Spec : Prop :=
  ∀ n, P6014153186338345672.a n = (A387744 n : ℚ)

end A387744

/-!
# A387745: a(n) = (1/6) * Sum_{k=0..n-1} binomial(6*n,6*k+1).

The programs for A387745, the canonical program `A387745.P7081039743744724030` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387745 has offset 0).

The definition of A387745 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387745.P7081039743744724030

`1/6*∑{#}[n-1, C(6*n, 6*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387745

/-- `1/6*∑{#}[n-1, C(6*n, 6*#+1)]` -/
def P7081039743744724030.Spec : Prop :=
  ∀ n, P7081039743744724030.a n = (A387745 n : ℚ)

end A387745

/-!
# A387746: a(n) = (1/3) * Sum_{k=0..n-1} binomial(6*n,6*k+2).

The programs for A387746, the canonical program `A387746.P9898250421001738916` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387746 has offset 0).

The definition of A387746 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387746.P9898250421001738916

`1/3*∑{#}[n-1, C(6*n, 6*#+2)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387746

/-- `1/3*∑{#}[n-1, C(6*n, 6*#+2)]` -/
def P9898250421001738916.Spec : Prop :=
  ∀ n, P9898250421001738916.a n = (A387746 n : ℚ)

end A387746

/-! ## A387746.P1847169593019401987

`A192356(A016777(n))/3`
-/

namespace A387746.P1847169593019401987
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192356 (A016777 n).toNat : ℚ) / 3

end

end A387746.P1847169593019401987

namespace A387746

/-- `A192356(A016777(n))/3` -/
def P1847169593019401987.Spec : Prop :=
  ∀ n, P1847169593019401987.a n = (A387746 n : ℚ)

end A387746

/-! ## A387746.P13013265444665823608

`A192356(A000027(3*n+1))/3`
-/

namespace A387746.P13013265444665823608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192356 (A000027 (3 * n + 1)).toNat : ℚ) / 3

end

end A387746.P13013265444665823608

namespace A387746

/-- `A192356(A000027(3*n+1))/3` -/
def P13013265444665823608.Spec : Prop :=
  ∀ n, P13013265444665823608.a n = (A387746 n : ℚ)

end A387746

/-!
# A387747: a(n) = (1/4) * Sum_{k=0..n-1} binomial(6*n,6*k+3).

The programs for A387747, the canonical program `A387747.P6859710845336322196` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387747 has offset 0).

The definition of A387747 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387747.P6859710845336322196

`1/4*∑{#}[n-1, C(6*n, 6*#+3)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387747

/-- `1/4*∑{#}[n-1, C(6*n, 6*#+3)]` -/
def P6859710845336322196.Spec : Prop :=
  ∀ n, P6859710845336322196.a n = (A387747 n : ℚ)

end A387747

/-!
# A387748: a(n) = (1/7) * Sum_{k=0..n-1} binomial(7*n,7*k+1).

The programs for A387748, the canonical program `A387748.P13163586356741093242` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387748 has offset 0).

The definition of A387748 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387748.P13163586356741093242

`1/7*∑{#}[n-1, C(7*n, 7*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387748

/-- `1/7*∑{#}[n-1, C(7*n, 7*#+1)]` -/
def P13163586356741093242.Spec : Prop :=
  ∀ n, P13163586356741093242.a n = (A387748 n : ℚ)

end A387748

/-!
# A387749: a(n) = (1/7) * Sum_{k=0..n-1} binomial(7*n,7*k+2).

The programs for A387749, the canonical program `A387749.P9336334017450658333` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387749 has offset 0).

The definition of A387749 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387749.P9336334017450658333

`1/7*∑{#}[n-1, C(7*n, 7*#+2)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387749

/-- `1/7*∑{#}[n-1, C(7*n, 7*#+2)]` -/
def P9336334017450658333.Spec : Prop :=
  ∀ n, P9336334017450658333.a n = (A387749 n : ℚ)

end A387749

/-!
# A387750: a(n) = (1/7) * Sum_{k=0..n-1} binomial(7*n,7*k+3).

The programs for A387750, the canonical program `A387750.P16731909472983543130` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387750 has offset 0).

The definition of A387750 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387750.P16731909472983543130

`1/7*∑{#}[n-1, C(7*n, 7*#+3)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387750

/-- `1/7*∑{#}[n-1, C(7*n, 7*#+3)]` -/
def P16731909472983543130.Spec : Prop :=
  ∀ n, P16731909472983543130.a n = (A387750 n : ℚ)

end A387750

/-!
# A387751: a(n) = (1/8) * Sum_{k=0..n-1} binomial(8*n,8*k+1).

The programs for A387751, the canonical program `A387751.P15975800609028629331` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387751 has offset 0).

The definition of A387751 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387751.P15975800609028629331

`1/8*∑{#}[n-1, C(8*n, 8*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387751

/-- `1/8*∑{#}[n-1, C(8*n, 8*#+1)]` -/
def P15975800609028629331.Spec : Prop :=
  ∀ n, P15975800609028629331.a n = (A387751 n : ℚ)

end A387751

/-!
# A387752: a(n) = (1/9) * Sum_{k=0..n-1} binomial(9*n,9*k+1).

The programs for A387752, the canonical program `A387752.P15044640115349981314` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387752 has offset 0).

The definition of A387752 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387752.P15044640115349981314

`1/9*∑{#}[n-1, C(9*n, 9*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387752

/-- `1/9*∑{#}[n-1, C(9*n, 9*#+1)]` -/
def P15044640115349981314.Spec : Prop :=
  ∀ n, P15044640115349981314.a n = (A387752 n : ℚ)

end A387752

/-!
# A387753: a(n) = (1/10) * Sum_{k=0..n-1} binomial(10*n,10*k+1).

The programs for A387753, the canonical program `A387753.P134300331600763150` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387753 has offset 0).

The definition of A387753 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387753.P134300331600763150

`1/10*∑{#}[n-1, C(10*n, 10*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387753

/-- `1/10*∑{#}[n-1, C(10*n, 10*#+1)]` -/
def P134300331600763150.Spec : Prop :=
  ∀ n, P134300331600763150.a n = (A387753 n : ℚ)

end A387753

/-!
# A387754: a(n) = (1/11) * Sum_{k=0..n-1} binomial(11*n,11*k+1).

The programs for A387754, the canonical program `A387754.P11321936135843933004` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387754 has offset 0).

The definition of A387754 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387754.P11321936135843933004

`1/11*∑{#}[n-1, C(11*n, 11*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387754

/-- `1/11*∑{#}[n-1, C(11*n, 11*#+1)]` -/
def P11321936135843933004.Spec : Prop :=
  ∀ n, P11321936135843933004.a n = (A387754 n : ℚ)

end A387754

/-!
# A387755: a(n) = (1/4) * Sum_{k=0..n-1} binomial(10*n,10*k+5).

The programs for A387755, the canonical program `A387755.P14420909033498216401` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387755 has offset 0).

The definition of A387755 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387755.P14420909033498216401

`1/4*∑{#}[n-1, C(10*n, 10*#+5)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387755

/-- `1/4*∑{#}[n-1, C(10*n, 10*#+5)]` -/
def P14420909033498216401.Spec : Prop :=
  ∀ n, P14420909033498216401.a n = (A387755 n : ℚ)

end A387755

/-!
# A387756: a(n) = Sum_{k=0..n} (-1)^k * binomial(5*n-k+1,n-k).

The programs for A387756, the canonical program `A387756.P371821151067568539` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387756 has offset 0).

The definition of A387756 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(5*n-#+1, n-#)]` (program `A387756.P371821151067568539`, by `A387756.P371821151067568539.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A387756.P12139197361911505143

`∑{#}[floor(n/2), C(5*n-2*#, n-2*#)]`
-/

namespace A387756.P12139197361911505143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((5 * n : ℤ) - (2 * k : ℤ)).toNat ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A387756.P12139197361911505143

namespace A387756

/-- `∑{#}[floor(n/2), C(5*n-2*#, n-2*#)]` -/
def P12139197361911505143.Spec : Prop :=
  ∀ n, (P12139197361911505143.a n : ℤ) = A387756 n

end A387756

/-! ## A387756.P371821151067568539

`∑{#}[n, (-1)^#*C(5*n-#+1, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387756

/-- `∑{#}[n, (-1)^#*C(5*n-#+1, n-#)]` -/
def P371821151067568539.Spec : Prop :=
  ∀ n, P371821151067568539.a n = A387756 n

theorem P371821151067568539.correct : P371821151067568539.Spec := by
  intro n
  simp only [A387756]

end A387756

/-! ## A387756.P17587427566285905501

`A092879(A062725(n))`
-/

namespace A387756.P17587427566285905501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092879 (A062725 n).toNat

end

end A387756.P17587427566285905501

namespace A387756

/-- `A092879(A062725(n))` -/
def P17587427566285905501.Spec : Prop :=
  ∀ n, P17587427566285905501.a n = A387756 n

end A387756

/-! ## A387756.P5820480458959594698

`A158909(A062728(n))`
-/

namespace A387756.P5820480458959594698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158909 (A062728 n).toNat

end

end A387756.P5820480458959594698

namespace A387756

/-- `A158909(A062728(n))` -/
def P5820480458959594698.Spec : Prop :=
  ∀ n, P5820480458959594698.a n = A387756 n

end A387756

/-! ## A387756.P5241605845830251911

`A109244(A125201(n+1))`
-/

namespace A387756.P5241605845830251911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109244 (A125201 (n + 1)).toNat

end

end A387756.P5241605845830251911

namespace A387756

/-- `A109244(A125201(n+1))` -/
def P5241605845830251911.Spec : Prop :=
  ∀ n, P5241605845830251911.a n = A387756 n

end A387756

/-!
# A387760: Numbers k such that 64 * 3^k - 1 is prime.

The programs for A387760, there is no canonical definition to state claims against.
-/

/-! ## A387760.P7192898224186419707

`A170898(A007067(4^n-1))`
-/

namespace A387760.P7192898224186419707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170898 (A007067 (4 ^ n - 1)).toNat

end

end A387760.P7192898224186419707

/-!
# A387762: a(n) = Sum_{k=0..floor(n/2)} 2^k * binomial(2*k,2*n-4*k).

The programs for A387762, the canonical program `A387762.P12428423988796832324` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387762 has offset 0).

The definition of A387762 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), 2^#*C(2*#, 2*n-4*#)]` (program `A387762.P12428423988796832324`, by `A387762.P12428423988796832324.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A387762.P2089283664622095075

`ogf((1-2x^2-2x^3)/(1-4x^2-4x^3+4x^4-8x^5+4x^6))`
-/

namespace A387762.P2089283664622095075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, -2] [1, 0, -4, -4, 4, -8, 4] n

end

end A387762.P2089283664622095075

namespace A387762

/-- `ogf((1-2x^2-2x^3)/(1-4x^2-4x^3+4x^4-8x^5+4x^6))` -/
def P2089283664622095075.Spec : Prop :=
  ∀ n, P2089283664622095075.a n = A387762 n

end A387762

/-! ## A387762.P12428423988796832324

`∑{#}[floor(n/2), 2^#*C(2*#, 2*n-4*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387762

/-- `∑{#}[floor(n/2), 2^#*C(2*#, 2*n-4*#)]` -/
def P12428423988796832324.Spec : Prop :=
  ∀ n, (P12428423988796832324.a n : ℤ) = A387762 n

theorem P12428423988796832324.correct : P12428423988796832324.Spec := by
  intro n
  simp only [A387762]

end A387762

/-!
# A387763: a(n) = Sum_{k=0..floor(n/3)} 2^k * binomial(2*k,2*n-6*k).

The programs for A387763, the canonical program `A387763.P11108837322801970826` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387763 has offset 0).

The definition of A387763 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), 2^#*C(2*#, 2*n-6*#)]` (program `A387763.P11108837322801970826`, by `A387763.P11108837322801970826.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A387763.P11108837322801970826

`∑{#}[floor(n/3), 2^#*C(2*#, 2*n-6*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387763

/-- `∑{#}[floor(n/3), 2^#*C(2*#, 2*n-6*#)]` -/
def P11108837322801970826.Spec : Prop :=
  ∀ n, (P11108837322801970826.a n : ℤ) = A387763 n

theorem P11108837322801970826.correct : P11108837322801970826.Spec := by
  intro n
  simp only [A387763]

end A387763

/-! ## A387763.P2011991279096586465

`ogf((1-2x^3-2x^4)/(1-4x^3-4x^4+4x^6-8x^7+4x^8))`
-/

namespace A387763.P2011991279096586465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -2, -2] [1, 0, 0, -4, -4, 0, 4, -8, 4] n

end

end A387763.P2011991279096586465

namespace A387763

/-- `ogf((1-2x^3-2x^4)/(1-4x^3-4x^4+4x^6-8x^7+4x^8))` -/
def P2011991279096586465.Spec : Prop :=
  ∀ n, P2011991279096586465.a n = A387763 n

end A387763

/-!
# A387764: a(n) = Sum_{k=0..n} 2^k * binomial(2*k+1,2*n-2*k).

The programs for A387764, the canonical program `A387764.P415108043164366715` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387764 has offset 0).

The definition of A387764 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, 2^#*C(2*#+1, 2*n-2*#)]` (program `A387764.P415108043164366715`, by `A387764.P415108043164366715.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A387764.P2171568694026534114

`ogf((1-2x+2x^2)/(1-4x-8x^3+4x^4))`
-/

namespace A387764.P2171568694026534114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 2] [1, -4, 0, -8, 4] n

end

end A387764.P2171568694026534114

namespace A387764

/-- `ogf((1-2x+2x^2)/(1-4x-8x^3+4x^4))` -/
def P2171568694026534114.Spec : Prop :=
  ∀ n, P2171568694026534114.a n = A387764 n

end A387764

/-! ## A387764.P415108043164366715

`∑{#}[n, 2^#*C(2*#+1, 2*n-2*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387764

/-- `∑{#}[n, 2^#*C(2*#+1, 2*n-2*#)]` -/
def P415108043164366715.Spec : Prop :=
  ∀ n, (P415108043164366715.a n : ℤ) = A387764 n

theorem P415108043164366715.correct : P415108043164366715.Spec := by
  intro n
  simp only [A387764]

end A387764

/-! ## A387764.P8004577650379743226

`4*a(n-1)+8*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=2, a(2)=10, a(3)=48`
-/

namespace A387764.P8004577650379743226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 10, 48] fun n a =>
  4 * a (n - 1) + 8 * a (n - 3) - 4 * a (n - 4)

end

end A387764.P8004577650379743226

namespace A387764

/-- `4*a(n-1)+8*a(n-3)-4*a(n-4)` -/
def P8004577650379743226.Spec : Prop :=
  ∀ n, P8004577650379743226.a n = A387764 n

end A387764

/-!
# A387765: a(n) = Sum_{k=0..floor(n/2)} 2^k * binomial(2*k+1,2*n-4*k).

The programs for A387765, the canonical program `A387765.P941778908712306356` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387765 has offset 0).

The definition of A387765 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), 2^#*C(2*#+1, 2*n-4*#)]` (program `A387765.P941778908712306356`, by `A387765.P941778908712306356.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A387765.P5856886756362386422

`ogf((1-2x^2+2x^3)/(1-4x^2-4x^3+4x^4-8x^5+4x^6))`
-/

namespace A387765.P5856886756362386422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 2] [1, 0, -4, -4, 4, -8, 4] n

end

end A387765.P5856886756362386422

namespace A387765

/-- `ogf((1-2x^2+2x^3)/(1-4x^2-4x^3+4x^4-8x^5+4x^6))` -/
def P5856886756362386422.Spec : Prop :=
  ∀ n, P5856886756362386422.a n = A387765 n

end A387765

/-! ## A387765.P941778908712306356

`∑{#}[floor(n/2), 2^#*C(2*#+1, 2*n-4*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387765

/-- `∑{#}[floor(n/2), 2^#*C(2*#+1, 2*n-4*#)]` -/
def P941778908712306356.Spec : Prop :=
  ∀ n, (P941778908712306356.a n : ℤ) = A387765 n

theorem P941778908712306356.correct : P941778908712306356.Spec := by
  intro n
  simp only [A387765]

end A387765

/-!
# A387766: a(n) = Sum_{k=0..floor(n/3)} 2^k * binomial(2*k+1,2*n-6*k).

The programs for A387766, the canonical program `A387766.P15593946582904401456` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387766 has offset 0).

The definition of A387766 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), 2^#*C(2*#+1, 2*n-6*#)]` (program `A387766.P15593946582904401456`, by `A387766.P15593946582904401456.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A387766.P15593946582904401456

`∑{#}[floor(n/3), 2^#*C(2*#+1, 2*n-6*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387766

/-- `∑{#}[floor(n/3), 2^#*C(2*#+1, 2*n-6*#)]` -/
def P15593946582904401456.Spec : Prop :=
  ∀ n, (P15593946582904401456.a n : ℤ) = A387766 n

theorem P15593946582904401456.correct : P15593946582904401456.Spec := by
  intro n
  simp only [A387766]

end A387766

/-! ## A387766.P9394357803092034531

`ogf((1-2x^3+2x^4)/(1-4x^3-4x^4+4x^6-8x^7+4x^8))`
-/

namespace A387766.P9394357803092034531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -2, 2] [1, 0, 0, -4, -4, 0, 4, -8, 4] n

end

end A387766.P9394357803092034531

namespace A387766

/-- `ogf((1-2x^3+2x^4)/(1-4x^3-4x^4+4x^6-8x^7+4x^8))` -/
def P9394357803092034531.Spec : Prop :=
  ∀ n, P9394357803092034531.a n = A387766 n

end A387766

/-!
# A387767: a(n) = Sum_{k=0..n} 2^k * binomial(2*k+1,2*n-2*k+1).

The programs for A387767, the canonical program `A387767.P5209128300026726139` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387767 has offset 0).

The definition of A387767 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, 2^#*C(2*#+1, 2*n-2*#+1)]` (program `A387767.P5209128300026726139`, by `A387767.P5209128300026726139.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A387767.P17348812126977114137

`ogf((1+2x-2x^2)/(1-4x-8x^3+4x^4))`
-/

namespace A387767.P17348812126977114137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -2] [1, -4, 0, -8, 4] n

end

end A387767.P17348812126977114137

namespace A387767

/-- `ogf((1+2x-2x^2)/(1-4x-8x^3+4x^4))` -/
def P17348812126977114137.Spec : Prop :=
  ∀ n, P17348812126977114137.a n = A387767 n

end A387767

/-! ## A387767.P5209128300026726139

`∑{#}[n, 2^#*C(2*#+1, 2*n-2*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387767

/-- `∑{#}[n, 2^#*C(2*#+1, 2*n-2*#+1)]` -/
def P5209128300026726139.Spec : Prop :=
  ∀ n, (P5209128300026726139.a n : ℤ) = A387767 n

theorem P5209128300026726139.correct : P5209128300026726139.Spec := by
  intro n
  simp only [A387767]

end A387767

/-! ## A387767.P15140854620593512084

`4*a(n-1)+8*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=6, a(2)=22, a(3)=96`
-/

namespace A387767.P15140854620593512084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 22, 96] fun n a =>
  4 * a (n - 1) + 8 * a (n - 3) - 4 * a (n - 4)

end

end A387767.P15140854620593512084

namespace A387767

/-- `4*a(n-1)+8*a(n-3)-4*a(n-4)` -/
def P15140854620593512084.Spec : Prop :=
  ∀ n, P15140854620593512084.a n = A387767 n

end A387767

/-! ## A387767.P18308972686347590777

`A374512(2*n+1)+A108485(n)`
-/

namespace A387767.P18308972686347590777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374512 (2 * n + 1) + A108485 n

end

end A387767.P18308972686347590777

namespace A387767

/-- `A374512(2*n+1)+A108485(n)` -/
def P18308972686347590777.Spec : Prop :=
  ∀ n, P18308972686347590777.a n = A387767 n

end A387767

/-! ## A387767.P16500844138254194574

`A374512(2*n+1)+A374512(2*n)`
-/

namespace A387767.P16500844138254194574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374512 (2 * n + 1) + A374512 (2 * n)

end

end A387767.P16500844138254194574

namespace A387767

/-- `A374512(2*n+1)+A374512(2*n)` -/
def P16500844138254194574.Spec : Prop :=
  ∀ n, P16500844138254194574.a n = A387767 n

end A387767

/-! ## A387767.P16207389286738302835

`A387764(n+1)+A108485(n)-A108485(n+1)`
-/

namespace A387767.P16207389286738302835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387764 (n + 1) + (A108485 n - A108485 (n + 1))

end

end A387767.P16207389286738302835

namespace A387767

/-- `A387764(n+1)+A108485(n)-A108485(n+1)` -/
def P16207389286738302835.Spec : Prop :=
  ∀ n, P16207389286738302835.a n = A387767 n

end A387767

/-!
# A387768: a(n) = Sum_{k=0..floor(n/2)} 2^k * binomial(2*k+1,2*n-4*k+1).

The programs for A387768, the canonical program `A387768.P4032976425027417525` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387768 has offset 0).

The definition of A387768 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), 2^#*C(2*#+1, 2*n-4*#+1)]` (program `A387768.P4032976425027417525`, by `A387768.P4032976425027417525.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A387768.P1679505588200175910

`ogf((1+2x^2-2x^3)/(1-4x^2-4x^3+4x^4-8x^5+4x^6))`
-/

namespace A387768.P1679505588200175910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 2, -2] [1, 0, -4, -4, 4, -8, 4] n

end

end A387768.P1679505588200175910

namespace A387768

/-- `ogf((1+2x^2-2x^3)/(1-4x^2-4x^3+4x^4-8x^5+4x^6))` -/
def P1679505588200175910.Spec : Prop :=
  ∀ n, P1679505588200175910.a n = A387768 n

end A387768

/-! ## A387768.P4032976425027417525

`∑{#}[floor(n/2), 2^#*C(2*#+1, 2*n-4*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387768

/-- `∑{#}[floor(n/2), 2^#*C(2*#+1, 2*n-4*#+1)]` -/
def P4032976425027417525.Spec : Prop :=
  ∀ n, (P4032976425027417525.a n : ℤ) = A387768 n

theorem P4032976425027417525.correct : P4032976425027417525.Spec := by
  intro n
  simp only [A387768]

end A387768

/-! ## A387768.P13262056056399529134

`A387765(n+1)-Δ[A387762(n)]`
-/

namespace A387768.P13262056056399529134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387762 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387765 (n + 1) - (f1 (n + 1) - f1 n)

end

end A387768.P13262056056399529134

namespace A387768

/-- `A387765(n+1)-Δ[A387762(n)]` -/
def P13262056056399529134.Spec : Prop :=
  ∀ n, P13262056056399529134.a n = A387768 n

end A387768

/-! ## A387768.P12915513247758179395

`A387765(n+1)+A387762(n)-A387762(n+1)`
-/

namespace A387768.P12915513247758179395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387765 (n + 1) + (A387762 n - A387762 (n + 1))

end

end A387768.P12915513247758179395

namespace A387768

/-- `A387765(n+1)+A387762(n)-A387762(n+1)` -/
def P12915513247758179395.Spec : Prop :=
  ∀ n, P12915513247758179395.a n = A387768 n

end A387768

/-!
# A387769: a(n) = Sum_{k=0..floor(n/3)} 2^k * binomial(2*k+1,2*n-6*k+1).

The programs for A387769, the canonical program `A387769.P15147850039568178826` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387769 has offset 0).

The definition of A387769 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), 2^#*C(2*#+1, 2*n-6*#+1)]` (program `A387769.P15147850039568178826`, by `A387769.P15147850039568178826.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A387769.P15147850039568178826

`∑{#}[floor(n/3), 2^#*C(2*#+1, 2*n-6*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387769

/-- `∑{#}[floor(n/3), 2^#*C(2*#+1, 2*n-6*#+1)]` -/
def P15147850039568178826.Spec : Prop :=
  ∀ n, (P15147850039568178826.a n : ℤ) = A387769 n

theorem P15147850039568178826.correct : P15147850039568178826.Spec := by
  intro n
  simp only [A387769]

end A387769

/-! ## A387769.P6650946799687395231

`ogf((1+2x^3-2x^4)/(1-4x^3-4x^4+4x^6-8x^7+4x^8))`
-/

namespace A387769.P6650946799687395231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 2, -2] [1, 0, 0, -4, -4, 0, 4, -8, 4] n

end

end A387769.P6650946799687395231

namespace A387769

/-- `ogf((1+2x^3-2x^4)/(1-4x^3-4x^4+4x^6-8x^7+4x^8))` -/
def P6650946799687395231.Spec : Prop :=
  ∀ n, P6650946799687395231.a n = A387769 n

end A387769

/-! ## A387769.P7489100494021931065

`A387766(1+n)-Δ[A387763(n)]`
-/

namespace A387769.P7489100494021931065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387763 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387766 (1 + n) - (f1 (n + 1) - f1 n)

end

end A387769.P7489100494021931065

namespace A387769

/-- `A387766(1+n)-Δ[A387763(n)]` -/
def P7489100494021931065.Spec : Prop :=
  ∀ n, P7489100494021931065.a n = A387769 n

end A387769

/-! ## A387769.P9028361146627696143

`A387766(n+1)+A387763(n)-A387763(n+1)`
-/

namespace A387769.P9028361146627696143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387766 (n + 1) + (A387763 n - A387763 (n + 1))

end

end A387769.P9028361146627696143

namespace A387769

/-- `A387766(n+1)+A387763(n)-A387763(n+1)` -/
def P9028361146627696143.Spec : Prop :=
  ∀ n, P9028361146627696143.a n = A387769 n

end A387769

/-!
# A387774: Expansion of (1/x) * Series_Reversion( x / ((1+x)^2 * (1+x^3*(1+x)^2)) ).

The programs for A387774, the canonical program `A387774.P12563125816409423682` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387774 has offset 0).

The definition of A387774 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387774.P12563125816409423682

`1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(2*n+2*#+2, n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387774

/-- `1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(2*n+2*#+2, n-3*#)]` -/
def P12563125816409423682.Spec : Prop :=
  ∀ n, P12563125816409423682.a n = (A387774 n : ℚ)

end A387774

/-! ## A387774.P12312955969049345049

`A369599(n)-A044940(A007613(n))`
-/

namespace A387774.P12312955969049345049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369599 n - A044940 (A007613 n).toNat

end

end A387774.P12312955969049345049

namespace A387774

/-- `A369599(n)-A044940(A007613(n))` -/
def P12312955969049345049.Spec : Prop :=
  ∀ n, P12312955969049345049.a n = A387774 n

end A387774

/-! ## A387774.P1435504578779662052

`A369599(n)-A025441(A151245(n))`
-/

namespace A387774.P1435504578779662052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369599 n - A025441 (A151245 n).toNat

end

end A387774.P1435504578779662052

namespace A387774

/-- `A369599(n)-A025441(A151245(n))` -/
def P1435504578779662052.Spec : Prop :=
  ∀ n, P1435504578779662052.a n = A387774 n

end A387774

/-!
# A387776: Primes p = 1 (mod 8) for which the quartic Gauss sum is larger than the quadratic Gauss sum.

The programs for A387776, there is no canonical definition to state claims against.
-/

/-! ## A387776.P17671107055536714387

`∩[A156284(n+1), A211432(n)]`
-/

namespace A387776.P17671107055536714387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156284 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211432 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A387776.P17671107055536714387

/-! ## A387776.P9950271560107394164

`A007519(A186154(n+1)^A284098(n+1))`
-/

namespace A387776.P9950271560107394164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (SequenceMachineLib.roundAway ((A186154 (n + 1) : ℚ) ^ (A284098 (n + 1) : ℤ))).toNat

end

end A387776.P9950271560107394164

/-!
# A387777: Expansion of (1/x) * Series_Reversion( x / ((1+x)^2 * (1+x^3*(1+x)^3)) ).

The programs for A387777, the canonical program `A387777.P17252701491779669195` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387777 has offset 0).

The definition of A387777 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387777.P17252701491779669195

`1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(2*n+3*#+2, n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387777

/-- `1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(2*n+3*#+2, n-3*#)]` -/
def P17252701491779669195.Spec : Prop :=
  ∀ n, P17252701491779669195.a n = (A387777 n : ℚ)

end A387777

/-! ## A387777.P17607063813885065436

`A387671(n)-A025441(A151245(n))`
-/

namespace A387777.P17607063813885065436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387671 n - A025441 (A151245 n).toNat

end

end A387777.P17607063813885065436

namespace A387777

/-- `A387671(n)-A025441(A151245(n))` -/
def P17607063813885065436.Spec : Prop :=
  ∀ n, P17607063813885065436.a n = A387777 n

end A387777

/-! ## A387777.P11122746748122735464

`A387671(n)-A184974(A000045(n))`
-/

namespace A387777.P11122746748122735464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387671 n - A184974 (A000045 n).toNat

end

end A387777.P11122746748122735464

namespace A387777

/-- `A387671(n)-A184974(A000045(n))` -/
def P11122746748122735464.Spec : Prop :=
  ∀ n, P11122746748122735464.a n = A387777 n

end A387777

/-!
# A387778: Lower (1/2)-midsequence of (F(2n)) and (F(2n+1)), where F=A000045 (Fibonacci numbers); see Comments.

The programs for A387778, the canonical program `A387778.P3671002558961841931` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387778 has offset 0).

The definition of A387778 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387778.P8097791196715063815

`ogf((x+x^2-x^3)/(1-3x+x^2-x^3+3x^4-x^5))`
-/

namespace A387778.P8097791196715063815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, -1] [1, -3, 1, -1, 3, -1] n

end

end A387778.P8097791196715063815

namespace A387778

/-- `ogf((x+x^2-x^3)/(1-3x+x^2-x^3+3x^4-x^5))` -/
def P8097791196715063815.Spec : Prop :=
  ∀ n, P8097791196715063815.a n = A387778 n

/-- Found by the tactic `generating_function`. -/
theorem P8097791196715063815.correct : P8097791196715063815.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A387778, Nat.add_sub_cancel, A387778.P8097791196715063815.a, A387778.P3671002558961841931.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A387778

/-! ## A387778.P3671002558961841931

`3*a(n-1)-a(n-2)+a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=10, a(4)=27`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387778

/-- `3*a(n-1)-a(n-2)+a(n-3)-3*a(n-4)+a(n-5)` -/
def P3671002558961841931.Spec : Prop :=
  ∀ n, P3671002558961841931.a n = A387778 n

theorem P3671002558961841931.correct : P3671002558961841931.Spec := by
  intro n
  simp only [A387778]

end A387778

/-! ## A387778.P17039122810966898210

`floor(1/2*(A000045(2*n)+A000045(2*n+1)))`
-/

namespace A387778.P17039122810966898210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 : ℚ) / 2 * (A000045 (2 * n) + A000045 (2 * n + 1) : ℚ)⌋

end

end A387778.P17039122810966898210

namespace A387778

/-- `floor(1/2*(A000045(2*n)+A000045(2*n+1)))` -/
def P17039122810966898210.Spec : Prop :=
  ∀ n, P17039122810966898210.a n = A387778 n

end A387778

/-! ## A387778.P13370883679444395722

`ceil(A035508(n)/2)`
-/

namespace A387778.P13370883679444395722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A035508 n : ℚ) / 2⌉

end

end A387778.P13370883679444395722

namespace A387778

/-- `ceil(A035508(n)/2)` -/
def P13370883679444395722.Spec : Prop :=
  ∀ n, P13370883679444395722.a n = A387778 n

end A387778

/-! ## A387778.P13953563251113505411

`A004695(2*(1+n))`
-/

namespace A387778.P13953563251113505411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004695 (2 * (1 + n))

end

end A387778.P13953563251113505411

namespace A387778

/-- `A004695(2*(1+n))` -/
def P13953563251113505411.Spec : Prop :=
  ∀ n, P13953563251113505411.a n = A387778 n

end A387778

/-! ## A387778.P15826556139077342391

`A173434(2*(n+1))`
-/

namespace A387778.P15826556139077342391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173434 (2 * (n + 1))

end

end A387778.P15826556139077342391

namespace A387778

/-- `A173434(2*(n+1))` -/
def P15826556139077342391.Spec : Prop :=
  ∀ n, P15826556139077342391.a n = A387778 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P15826556139077342391.correct : P15826556139077342391.Spec := by
  sequence_tactic Tactics.window7_closers_references [A387778] [A387778.P15826556139077342391.a, A387778.P3671002558961841931.a] [A173434, A173434.P2348795158739368342.a]

end A387778

/-! ## A387778.P600589507536660785

`A173673(4*(n+1))`
-/

namespace A387778.P600589507536660785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173673 (4 * (n + 1))

end

end A387778.P600589507536660785

namespace A387778

/-- `A173673(4*(n+1))` -/
def P600589507536660785.Spec : Prop :=
  ∀ n, P600589507536660785.a n = A387778 n

end A387778

/-! ## A387778.P7393688103856214204

`∑[record[A106511(n+1)]]`
-/

namespace A387778.P7393688103856214204
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106511 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A387778.P7393688103856214204

namespace A387778

/-- `∑[record[A106511(n+1)]]` -/
def P7393688103856214204.Spec : Prop :=
  ∀ n, P7393688103856214204.a n = A387778 n

end A387778

/-! ## A387778.P5276680348567116624

`∑[A106511(2*(n+1))]`
-/

namespace A387778.P5276680348567116624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106511 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A387778.P5276680348567116624

namespace A387778

/-- `∑[A106511(2*(n+1))]` -/
def P5276680348567116624.Spec : Prop :=
  ∀ n, P5276680348567116624.a n = A387778 n

end A387778

/-! ## A387778.P11103601869061166150

`A147997(2*(n+1))-1`
-/

namespace A387778.P11103601869061166150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147997 (2 * (n + 1)) - 1

end

end A387778.P11103601869061166150

namespace A387778

/-- `A147997(2*(n+1))-1` -/
def P11103601869061166150.Spec : Prop :=
  ∀ n, P11103601869061166150.a n = A387778 n

end A387778

/-! ## A387778.P568706793988967069

`A104221(2*(n+1))/2`
-/

namespace A387778.P568706793988967069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104221 (2 * (n + 1)) : ℚ) / 2

end

end A387778.P568706793988967069

namespace A387778

/-- `A104221(2*(n+1))/2` -/
def P568706793988967069.Spec : Prop :=
  ∀ n, P568706793988967069.a n = (A387778 n : ℚ)

end A387778

/-! ## A387778.P3595834819389039866

`A376716(n)-A079978(n)`
-/

namespace A387778.P3595834819389039866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376716 n - A079978 n

end

end A387778.P3595834819389039866

namespace A387778

/-- `A376716(n)-A079978(n)` -/
def P3595834819389039866.Spec : Prop :=
  ∀ n, P3595834819389039866.a n = A387778 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3595834819389039866.correct : P3595834819389039866.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387778] [A387778.P3595834819389039866.a, A387778.P3671002558961841931.a] [A079978, A079978.P10382542118278163374.a, A376716, A376716.P2280350946720743706.a]

end A387778

/-! ## A387778.P18308621779137852113

`A001906(n+1)-A387779(n)`
-/

namespace A387778.P18308621779137852113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 1) - A387779 n

end

end A387778.P18308621779137852113

namespace A387778

/-- `A001906(n+1)-A387779(n)` -/
def P18308621779137852113.Spec : Prop :=
  ∀ n, P18308621779137852113.a n = A387778 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18308621779137852113.correct : P18308621779137852113.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387778] [A387778.P18308621779137852113.a, A387778.P3671002558961841931.a] [A001906, A001906.P15149022156944616941.a, A387779, A387779.P1712524356062452920.a]

end A387778

/-! ## A387778.P13932606632772435610

`A001654(n)+2*A115730(n)`
-/

namespace A387778.P13932606632772435610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 n + 2 * A115730 n

end

end A387778.P13932606632772435610

namespace A387778

/-- `A001654(n)+2*A115730(n)` -/
def P13932606632772435610.Spec : Prop :=
  ∀ n, P13932606632772435610.a n = A387778 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13932606632772435610.correct : P13932606632772435610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387778] [A387778.P13932606632772435610.a, A387778.P3671002558961841931.a] [A001654, A001654.P2587154079132953885.a, A115730, A115730.P18108402953925044374.a]

end A387778

/-! ## A387778.P2389802922967632397

`A094686(2*n+1)-A079978(n+2)`
-/

namespace A387778.P2389802922967632397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094686 (2 * n + 1) - A079978 (n + 2)

end

end A387778.P2389802922967632397

namespace A387778

/-- `A094686(2*n+1)-A079978(n+2)` -/
def P2389802922967632397.Spec : Prop :=
  ∀ n, P2389802922967632397.a n = A387778 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2389802922967632397.correct : P2389802922967632397.Spec := by
  sequence_tactic Tactics.window7_closers_references [A387778] [A387778.P2389802922967632397.a, A387778.P3671002558961841931.a] [A079978, A079978.P10382542118278163374.a, A094686, A094686.P17669754225829605447.a]

end A387778

/-! ## A387778.P13283240913052524957

`A293505(2*n+1)+A293505(2*n)`
-/

namespace A387778.P13283240913052524957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293505 (2 * n + 1) + A293505 (2 * n)

end

end A387778.P13283240913052524957

namespace A387778

/-- `A293505(2*n+1)+A293505(2*n)` -/
def P13283240913052524957.Spec : Prop :=
  ∀ n, P13283240913052524957.a n = A387778 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13283240913052524957.correct : P13283240913052524957.Spec := by
  sequence_tactic Tactics.window7_closers_references [A387778] [A387778.P13283240913052524957.a, A387778.P3671002558961841931.a] [A293505, A293505.P15013580207223254228.a]

end A387778

/-! ## A387778.P4389259935226215895

`A227047(2*n+1)+A004697(2*n+1)`
-/

namespace A387778.P4389259935226215895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227047 (2 * n + 1) + A004697 (2 * n + 1)

end

end A387778.P4389259935226215895

namespace A387778

/-- `A227047(2*n+1)+A004697(2*n+1)` -/
def P4389259935226215895.Spec : Prop :=
  ∀ n, P4389259935226215895.a n = A387778 n

end A387778

/-! ## A387778.P17826517730837704568

`A130578(2*n+1)-A201864(2*n+1)`
-/

namespace A387778.P17826517730837704568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130578 (2 * n + 1) - A201864 (2 * n + 1)

end

end A387778.P17826517730837704568

namespace A387778

/-- `A130578(2*n+1)-A201864(2*n+1)` -/
def P17826517730837704568.Spec : Prop :=
  ∀ n, P17826517730837704568.a n = A387778 n

end A387778

/-! ## A387778.P3452229240559237863

`A173433(2*(n+1))-A173432(2*(n+1))`
-/

namespace A387778.P3452229240559237863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173433 (2 * (n + 1)) - A173432 (2 * (n + 1))

end

end A387778.P3452229240559237863

namespace A387778

/-- `A173433(2*(n+1))-A173432(2*(n+1))` -/
def P3452229240559237863.Spec : Prop :=
  ∀ n, P3452229240559237863.a n = A387778 n

end A387778

/-! ## A387778.P12064882468574040266

`A087953(n+1)+A087953(n)-A246640(n)`
-/

namespace A387778.P12064882468574040266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087953 (n + 1) + (A087953 n - A246640 n)

end

end A387778.P12064882468574040266

namespace A387778

/-- `A087953(n+1)+A087953(n)-A246640(n)` -/
def P12064882468574040266.Spec : Prop :=
  ∀ n, P12064882468574040266.a n = A387778 n

end A387778

/-!
# A387779: Upper (1/2)-midsequence of (F(2n)) and (F(2n+1)), where F=A000045 (Fibonacci numbers); see Comments.

The programs for A387779, the canonical program `A387779.P1712524356062452920` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387779 has offset 0).

The definition of A387779 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387779.P11967719995153186437

`ogf((1-x-x^2)/(1-3x+x^2-x^3+3x^4-x^5))`
-/

namespace A387779.P11967719995153186437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -3, 1, -1, 3, -1] n

end

end A387779.P11967719995153186437

namespace A387779

/-- `ogf((1-x-x^2)/(1-3x+x^2-x^3+3x^4-x^5))` -/
def P11967719995153186437.Spec : Prop :=
  ∀ n, P11967719995153186437.a n = A387779 n

/-- Found by the tactic `generating_function`. -/
theorem P11967719995153186437.correct : P11967719995153186437.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A387779, Nat.add_sub_cancel, A387779.P11967719995153186437.a, A387779.P1712524356062452920.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A387779

/-! ## A387779.P1712524356062452920

`3*a(n-1)-a(n-2)+a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=11, a(4)=28`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387779

/-- `3*a(n-1)-a(n-2)+a(n-3)-3*a(n-4)+a(n-5)` -/
def P1712524356062452920.Spec : Prop :=
  ∀ n, P1712524356062452920.a n = A387779 n

theorem P1712524356062452920.correct : P1712524356062452920.Spec := by
  intro n
  simp only [A387779]

end A387779

/-! ## A387779.P11890196197205184436

`ceil(1/2*(A000045(2*n)+A000045(2*n+1)))`
-/

namespace A387779.P11890196197205184436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(1 : ℚ) / 2 * (A000045 (2 * n) + A000045 (2 * n + 1) : ℚ)⌉

end

end A387779.P11890196197205184436

namespace A387779

/-- `ceil(1/2*(A000045(2*n)+A000045(2*n+1)))` -/
def P11890196197205184436.Spec : Prop :=
  ∀ n, P11890196197205184436.a n = A387779 n

end A387779

/-! ## A387779.P11252475925042594972

`∑[A108479(n)]`
-/

namespace A387779.P11252475925042594972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108479 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A387779.P11252475925042594972

namespace A387779

/-- `∑[A108479(n)]` -/
def P11252475925042594972.Spec : Prop :=
  ∀ n, P11252475925042594972.a n = A387779 n

end A387779

/-! ## A387779.P12298303836065241126

`∑[A005252(2*n)]`
-/

namespace A387779.P12298303836065241126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005252 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A387779.P12298303836065241126

namespace A387779

/-- `∑[A005252(2*n)]` -/
def P12298303836065241126.Spec : Prop :=
  ∀ n, P12298303836065241126.a n = A387779 n

end A387779

/-! ## A387779.P769795493739660969

`∑[A094686(2*n)]`
-/

namespace A387779.P769795493739660969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094686 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A387779.P769795493739660969

namespace A387779

/-- `∑[A094686(2*n)]` -/
def P769795493739660969.Spec : Prop :=
  ∀ n, P769795493739660969.a n = A387779 n

end A387779

/-! ## A387779.P10782430941355519074

`A173173(2*(n+1))`
-/

namespace A387779.P10782430941355519074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173173 (2 * (n + 1))

end

end A387779.P10782430941355519074

namespace A387779

/-- `A173173(2*(n+1))` -/
def P10782430941355519074.Spec : Prop :=
  ∀ n, P10782430941355519074.a n = A387779 n

end A387779

/-! ## A387779.P14552098464173064097

`A173433(2*(n+1))`
-/

namespace A387779.P14552098464173064097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173433 (2 * (n + 1))

end

end A387779.P14552098464173064097

namespace A387779

/-- `A173433(2*(n+1))` -/
def P14552098464173064097.Spec : Prop :=
  ∀ n, P14552098464173064097.a n = A387779 n

end A387779

/-! ## A387779.P13792880302903826028

`A293014(2*(n+2))`
-/

namespace A387779.P13792880302903826028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293014 (2 * (n + 2))

end

end A387779.P13792880302903826028

namespace A387779

/-- `A293014(2*(n+2))` -/
def P13792880302903826028.Spec : Prop :=
  ∀ n, P13792880302903826028.a n = A387779 n

end A387779

/-! ## A387779.P14248279508144555173

`A201864(2*(n+1))+1`
-/

namespace A387779.P14248279508144555173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201864 (2 * (n + 1)) + 1

end

end A387779.P14248279508144555173

namespace A387779

/-- `A201864(2*(n+1))+1` -/
def P14248279508144555173.Spec : Prop :=
  ∀ n, P14248279508144555173.a n = A387779 n

end A387779

/-! ## A387779.P5868834882586276548

`A173673(A004766(n+1))`
-/

namespace A387779.P5868834882586276548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173673 (A004766 (n + 1)).toNat

end

end A387779.P5868834882586276548

namespace A387779

/-- `A173673(A004766(n+1))` -/
def P5868834882586276548.Spec : Prop :=
  ∀ n, P5868834882586276548.a n = A387779 n

end A387779

/-! ## A387779.P3454936365423357959

`A174618(A083030(n+2))`
-/

namespace A387779.P3454936365423357959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174618 (A083030 (n + 2)).toNat

end

end A387779.P3454936365423357959

namespace A387779

/-- `A174618(A083030(n+2))` -/
def P3454936365423357959.Spec : Prop :=
  ∀ n, P3454936365423357959.a n = A387779 n

end A387779

/-! ## A387779.P11645916028369614518

`A001906(n+1)-A387778(n)`
-/

namespace A387779.P11645916028369614518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 1) - A387778 n

end

end A387779.P11645916028369614518

namespace A387779

/-- `A001906(n+1)-A387778(n)` -/
def P11645916028369614518.Spec : Prop :=
  ∀ n, P11645916028369614518.a n = A387779 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11645916028369614518.correct : P11645916028369614518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387779] [A387779.P11645916028369614518.a, A387779.P1712524356062452920.a] [A001906, A001906.P15149022156944616941.a, A387778, A387778.P3671002558961841931.a]

end A387779

/-! ## A387779.P2707862885845765776

`A094686(2*n+1)+A079978(n)`
-/

namespace A387779.P2707862885845765776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094686 (2 * n + 1) + A079978 n

end

end A387779.P2707862885845765776

namespace A387779

/-- `A094686(2*n+1)+A079978(n)` -/
def P2707862885845765776.Spec : Prop :=
  ∀ n, P2707862885845765776.a n = A387779 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2707862885845765776.correct : P2707862885845765776.Spec := by
  sequence_tactic Tactics.window7_closers_references [A387779] [A387779.P2707862885845765776.a, A387779.P1712524356062452920.a] [A079978, A079978.P10382542118278163374.a, A094686, A094686.P17669754225829605447.a]

end A387779

/-! ## A387779.P1782011757209769104

`A293552(2*n)+A079962(2*n)`
-/

namespace A387779.P1782011757209769104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293552 (2 * n) + A079962 (2 * n)

end

end A387779.P1782011757209769104

namespace A387779

/-- `A293552(2*n)+A079962(2*n)` -/
def P1782011757209769104.Spec : Prop :=
  ∀ n, P1782011757209769104.a n = A387779 n

end A387779

/-! ## A387779.P3773420081731890224

`A147997(2*n+1)+A004695(2*n)`
-/

namespace A387779.P3773420081731890224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147997 (2 * n + 1) + A004695 (2 * n)

end

end A387779.P3773420081731890224

namespace A387779

/-- `A147997(2*n+1)+A004695(2*n)` -/
def P3773420081731890224.Spec : Prop :=
  ∀ n, P3773420081731890224.a n = A387779 n

end A387779

/-! ## A387779.P12804823484351048372

`A131132(2*n)-A004697(2*n+1)`
-/

namespace A387779.P12804823484351048372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131132 (2 * n) - A004697 (2 * n + 1)

end

end A387779.P12804823484351048372

namespace A387779

/-- `A131132(2*n)-A004697(2*n+1)` -/
def P12804823484351048372.Spec : Prop :=
  ∀ n, P12804823484351048372.a n = A387779 n

end A387779

/-! ## A387779.P11786429638739520746

`A131132(2*n)-A293553(2*n+1)`
-/

namespace A387779.P11786429638739520746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131132 (2 * n) - A293553 (2 * n + 1)

end

end A387779.P11786429638739520746

namespace A387779

/-- `A131132(2*n)-A293553(2*n+1)` -/
def P11786429638739520746.Spec : Prop :=
  ∀ n, P11786429638739520746.a n = A387779 n

end A387779

/-! ## A387779.P15096012283979848211

`A079962(2*n+1)-A004697(2*n+1)`
-/

namespace A387779.P15096012283979848211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079962 (2 * n + 1) - A004697 (2 * n + 1)

end

end A387779.P15096012283979848211

namespace A387779

/-- `A079962(2*n+1)-A004697(2*n+1)` -/
def P15096012283979848211.Spec : Prop :=
  ∀ n, P15096012283979848211.a n = A387779 n

end A387779

/-! ## A387779.P4077892622219431158

`A079962(2*n+1)-A293553(2*n+1)`
-/

namespace A387779.P4077892622219431158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079962 (2 * n + 1) - A293553 (2 * n + 1)

end

end A387779.P4077892622219431158

namespace A387779

/-- `A079962(2*n+1)-A293553(2*n+1)` -/
def P4077892622219431158.Spec : Prop :=
  ∀ n, P4077892622219431158.a n = A387779 n

end A387779

/-!
# A387780: Lower (3/2)-midsequence of (F(2n)) and (F(2n+1)), where F=A000045 (Fibonacci numbers); see Comments.

The programs for A387780, the canonical program `A387780.P16098913679345694359` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387780 has offset 0).

The definition of A387780 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387780.P11893339959243087439

`ogf((1+x+x^2-2x^3)/(1-3x+x^2-x^3+3x^4-x^5))`
-/

namespace A387780.P11893339959243087439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, -2] [1, -3, 1, -1, 3, -1] n

end

end A387780.P11893339959243087439

namespace A387780

/-- `ogf((1+x+x^2-2x^3)/(1-3x+x^2-x^3+3x^4-x^5))` -/
def P11893339959243087439.Spec : Prop :=
  ∀ n, P11893339959243087439.a n = A387780 n

/-- Found by the tactic `generating_function`. -/
theorem P11893339959243087439.correct : P11893339959243087439.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A387780, Nat.add_sub_cancel, A387780.P11893339959243087439.a, A387780.P16098913679345694359.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A387780

/-! ## A387780.P16098913679345694359

`3*a(n-1)-a(n-2)+a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=1, a(1)=4, a(2)=12, a(3)=31, a(4)=82`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387780

/-- `3*a(n-1)-a(n-2)+a(n-3)-3*a(n-4)+a(n-5)` -/
def P16098913679345694359.Spec : Prop :=
  ∀ n, P16098913679345694359.a n = A387780 n

theorem P16098913679345694359.correct : P16098913679345694359.Spec := by
  intro n
  simp only [A387780]

end A387780

/-! ## A387780.P3080565463881654924

`floor(3/2*A000045(2*n+2))`
-/

namespace A387780.P3080565463881654924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℚ) / 2 * (A000045 (2 * n + 2) : ℚ)⌋

end

end A387780.P3080565463881654924

namespace A387780

/-- `floor(3/2*A000045(2*n+2))` -/
def P3080565463881654924.Spec : Prop :=
  ∀ n, P3080565463881654924.a n = A387780 n

end A387780

/-! ## A387780.P2932540373645063559

`A390350(2*n)`
-/

namespace A387780.P2932540373645063559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390350 (2 * n)

end

end A387780.P2932540373645063559

namespace A387780

/-- `A390350(2*n)` -/
def P2932540373645063559.Spec : Prop :=
  ∀ n, P2932540373645063559.a n = A387780 n

end A387780

/-! ## A387780.P15341447922649639671

`A279890(2*(n+1))`
-/

namespace A387780.P15341447922649639671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279890 (2 * (n + 1))

end

end A387780.P15341447922649639671

namespace A387780

/-- `A279890(2*(n+1))` -/
def P15341447922649639671.Spec : Prop :=
  ∀ n, P15341447922649639671.a n = A387780 n

end A387780

/-! ## A387780.P5112121092210871947

`∑[A286311(2*n+1)]`
-/

namespace A387780.P5112121092210871947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286311 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A387780.P5112121092210871947

namespace A387780

/-- `∑[A286311(2*n+1)]` -/
def P5112121092210871947.Spec : Prop :=
  ∀ n, P5112121092210871947.a n = A387780 n

end A387780

/-! ## A387780.P3742774719336523060

`A025169(n)-A387779(n)`
-/

namespace A387780.P3742774719336523060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025169 n - A387779 n

end

end A387780.P3742774719336523060

namespace A387780

/-- `A025169(n)-A387779(n)` -/
def P3742774719336523060.Spec : Prop :=
  ∀ n, P3742774719336523060.a n = A387780 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3742774719336523060.correct : P3742774719336523060.Spec := by
  sequence_tactic Tactics.window7_closers_references [A387780] [A387780.P3742774719336523060.a, A387780.P16098913679345694359.a] [A025169, A025169.P17253545654404444570.a, A387779, A387779.P1712524356062452920.a, A000045, A000045.P11838749114346432762.a]

end A387780

/-! ## A387780.P15767251965548533186

`A387781(n)-A010892(n)²`
-/

namespace A387780.P15767251965548533186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387781 n - A010892 n ^ 2

end

end A387780.P15767251965548533186

namespace A387780

/-- `A387781(n)-A010892(n)²` -/
def P15767251965548533186.Spec : Prop :=
  ∀ n, P15767251965548533186.a n = A387780 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15767251965548533186.correct : P15767251965548533186.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387780] [A387780.P15767251965548533186.a, A387780.P16098913679345694359.a] [A010892, A010892.P4802983290749115514.a, A387781, A387781.P9312498711878284071.a]

end A387780

/-! ## A387780.P14815395162221128753

`A387778(n)+A001906(n+1)`
-/

namespace A387780.P14815395162221128753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387778 n + A001906 (n + 1)

end

end A387780.P14815395162221128753

namespace A387780

/-- `A387778(n)+A001906(n+1)` -/
def P14815395162221128753.Spec : Prop :=
  ∀ n, P14815395162221128753.a n = A387780 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14815395162221128753.correct : P14815395162221128753.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387780] [A387780.P14815395162221128753.a, A387780.P16098913679345694359.a] [A001906, A001906.P15149022156944616941.a, A387778, A387778.P3671002558961841931.a]

end A387780

/-! ## A387780.P13707495786918267278

`A173714(2*n+1)+A000045(2*n)`
-/

namespace A387780.P13707495786918267278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173714 (2 * n + 1) + A000045 (2 * n)

end

end A387780.P13707495786918267278

namespace A387780

/-- `A173714(2*n+1)+A000045(2*n)` -/
def P13707495786918267278.Spec : Prop :=
  ∀ n, P13707495786918267278.a n = A387780 n

end A387780

/-! ## A387780.P10023883370236092400

`A293633(2*(n+1))+A293631(2*(n+1))`
-/

namespace A387780.P10023883370236092400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293633 (2 * (n + 1)) + A293631 (2 * (n + 1))

end

end A387780.P10023883370236092400

namespace A387780

/-- `A293633(2*(n+1))+A293631(2*(n+1))` -/
def P10023883370236092400.Spec : Prop :=
  ∀ n, P10023883370236092400.a n = A387780 n

end A387780

/-! ## A387780.P11967081816317250785

`A387778(n)+A387779(n)+A387778(n)`
-/

namespace A387780.P11967081816317250785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387778 n + (A387779 n + A387778 n)

end

end A387780.P11967081816317250785

namespace A387780

/-- `A387778(n)+A387779(n)+A387778(n)` -/
def P11967081816317250785.Spec : Prop :=
  ∀ n, P11967081816317250785.a n = A387780 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11967081816317250785.correct : P11967081816317250785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387780] [A387780.P11967081816317250785.a, A387780.P16098913679345694359.a] [A387778, A387778.P3671002558961841931.a, A387779, A387779.P1712524356062452920.a]

end A387780

/-! ## A387780.P5879203388979494341

`A387778(n)+A387784(n)+A387783(n)`
-/

namespace A387780.P5879203388979494341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387778 n + (A387784 n + A387783 n)

end

end A387780.P5879203388979494341

namespace A387780

/-- `A387778(n)+A387784(n)+A387783(n)` -/
def P5879203388979494341.Spec : Prop :=
  ∀ n, P5879203388979494341.a n = A387780 n

end A387780

/-! ## A387780.P8014124232274195086

`A387778(n)-(A387779(n)-A387781(n))`
-/

namespace A387780.P8014124232274195086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387778 n - (A387779 n - A387781 n)

end

end A387780.P8014124232274195086

namespace A387780

/-- `A387778(n)-(A387779(n)-A387781(n))` -/
def P8014124232274195086.Spec : Prop :=
  ∀ n, P8014124232274195086.a n = A387780 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8014124232274195086.correct : P8014124232274195086.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387780] [A387780.P8014124232274195086.a, A387780.P16098913679345694359.a] [A387778, A387778.P3671002558961841931.a, A387779, A387779.P1712524356062452920.a, A387781, A387781.P9312498711878284071.a]

end A387780

/-! ## A387780.P10096218309722948116

`A116847(n+1)+A387778(n)+A004006(n)`
-/

namespace A387780.P10096218309722948116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116847 (n + 1) + (A387778 n + A004006 n)

end

end A387780.P10096218309722948116

namespace A387780

/-- `A116847(n+1)+A387778(n)+A004006(n)` -/
def P10096218309722948116.Spec : Prop :=
  ∀ n, P10096218309722948116.a n = A387780 n

end A387780

/-! ## A387780.P984503138217385451

`A387782(n+1)+A387785(n)+A387778(n)`
-/

namespace A387780.P984503138217385451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387782 (n + 1) + (A387785 n + A387778 n)

end

end A387780.P984503138217385451

namespace A387780

/-- `A387782(n+1)+A387785(n)+A387778(n)` -/
def P984503138217385451.Spec : Prop :=
  ∀ n, P984503138217385451.a n = A387780 n

end A387780

/-! ## A387780.P13137582251815776096

`A001906(n+1)+A001906(n+1)-A387779(n)`
-/

namespace A387780.P13137582251815776096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 1) + (A001906 (n + 1) - A387779 n)

end

end A387780.P13137582251815776096

namespace A387780

/-- `A001906(n+1)+A001906(n+1)-A387779(n)` -/
def P13137582251815776096.Spec : Prop :=
  ∀ n, P13137582251815776096.a n = A387780 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13137582251815776096.correct : P13137582251815776096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387780] [A387780.P13137582251815776096.a, A387780.P16098913679345694359.a] [A001906, A001906.P15149022156944616941.a, A387779, A387779.P1712524356062452920.a]

end A387780

/-!
# A387781: Upper (3/2)-midsequence of (F(2n)) and (F(2n+1)), where F=A000045 (Fibonacci numbers); see Comments.

The programs for A387781, the canonical program `A387781.P9312498711878284071` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387781 has offset 0).

The definition of A387781 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387781.P4269399697153661876

`ogf((2-x-x^2-x^3)/(1-3x+x^2-x^3+3x^4-x^5))`
-/

namespace A387781.P4269399697153661876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1, -1, -1] [1, -3, 1, -1, 3, -1] n

end

end A387781.P4269399697153661876

namespace A387781

/-- `ogf((2-x-x^2-x^3)/(1-3x+x^2-x^3+3x^4-x^5))` -/
def P4269399697153661876.Spec : Prop :=
  ∀ n, P4269399697153661876.a n = A387781 n

/-- Found by the tactic `generating_function`. -/
theorem P4269399697153661876.correct : P4269399697153661876.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A387781, Nat.add_sub_cancel, A387781.P4269399697153661876.a, A387781.P9312498711878284071.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A387781

/-! ## A387781.P9312498711878284071

`3*a(n-1)-a(n-2)+a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=2, a(1)=5, a(2)=12, a(3)=32, a(4)=83`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387781

/-- `3*a(n-1)-a(n-2)+a(n-3)-3*a(n-4)+a(n-5)` -/
def P9312498711878284071.Spec : Prop :=
  ∀ n, P9312498711878284071.a n = A387781 n

theorem P9312498711878284071.correct : P9312498711878284071.Spec := by
  intro n
  simp only [A387781]

end A387781

/-! ## A387781.P15223313152207158658

`A390351(2*n)`
-/

namespace A387781.P15223313152207158658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390351 (2 * n)

end

end A387781.P15223313152207158658

namespace A387781

/-- `A390351(2*n)` -/
def P15223313152207158658.Spec : Prop :=
  ∀ n, P15223313152207158658.a n = A387781 n

end A387781

/-! ## A387781.P1070959715530639991

`∑[record[A286390(n+1)]]`
-/

namespace A387781.P1070959715530639991
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286390 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A387781.P1070959715530639991

namespace A387781

/-- `∑[record[A286390(n+1)]]` -/
def P1070959715530639991.Spec : Prop :=
  ∀ n, P1070959715530639991.a n = A387781 n

end A387781

/-! ## A387781.P6273312240478227711

`∑[A286350(2*n+1)]`
-/

namespace A387781.P6273312240478227711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286350 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A387781.P6273312240478227711

namespace A387781

/-- `∑[A286350(2*n+1)]` -/
def P6273312240478227711.Spec : Prop :=
  ∀ n, P6273312240478227711.a n = A387781 n

end A387781

/-! ## A387781.P12221187823692762153

`∑[A286390(2*n+1)]`
-/

namespace A387781.P12221187823692762153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286390 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A387781.P12221187823692762153

namespace A387781

/-- `∑[A286390(2*n+1)]` -/
def P12221187823692762153.Spec : Prop :=
  ∀ n, P12221187823692762153.a n = A387781 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12221187823692762153.correct : P12221187823692762153.Spec := by
  sequence_tactic Tactics.window7_closers_references [A387781] [A387781.P12221187823692762153.f1, A387781.P12221187823692762153.a, A387781.P9312498711878284071.a] [A286390, A286390.P8792468669886763114.a]

end A387781

/-! ## A387781.P10551275115131661288

`A025169(n)-A387778(n)`
-/

namespace A387781.P10551275115131661288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025169 n - A387778 n

end

end A387781.P10551275115131661288

namespace A387781

/-- `A025169(n)-A387778(n)` -/
def P10551275115131661288.Spec : Prop :=
  ∀ n, P10551275115131661288.a n = A387781 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10551275115131661288.correct : P10551275115131661288.Spec := by
  sequence_tactic Tactics.window7_closers_references [A387781] [A387781.P10551275115131661288.a, A387781.P9312498711878284071.a] [A025169, A025169.P17253545654404444570.a, A387778, A387778.P3671002558961841931.a, A000045, A000045.P11838749114346432762.a]

end A387781

/-! ## A387781.P12007328756322055925

`A387779(n)+A001906(n+1)`
-/

namespace A387781.P12007328756322055925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387779 n + A001906 (n + 1)

end

end A387781.P12007328756322055925

namespace A387781

/-- `A387779(n)+A001906(n+1)` -/
def P12007328756322055925.Spec : Prop :=
  ∀ n, P12007328756322055925.a n = A387781 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12007328756322055925.correct : P12007328756322055925.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387781] [A387781.P12007328756322055925.a, A387781.P9312498711878284071.a] [A001906, A001906.P15149022156944616941.a, A387779, A387779.P1712524356062452920.a]

end A387781

/-! ## A387781.P16753483108895607799

`A105073(n+2)-A027941(n)`
-/

namespace A387781.P16753483108895607799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105073 (n + 2) - A027941 n

end

end A387781.P16753483108895607799

namespace A387781

/-- `A105073(n+2)-A027941(n)` -/
def P16753483108895607799.Spec : Prop :=
  ∀ n, P16753483108895607799.a n = A387781 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16753483108895607799.correct : P16753483108895607799.Spec := by
  sequence_tactic Tactics.window7_closers_references [A387781] [A387781.P16753483108895607799.a, A387781.P9312498711878284071.a] [A027941, A027941.P8226647174057246379.a, A105073, A105073.P4637949737583558919.a, A000045, A000045.P11838749114346432762.a]

end A387781

/-! ## A387781.P8729054652908294484

`A387778(n)+2*A387779(n)`
-/

namespace A387781.P8729054652908294484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387778 n + 2 * A387779 n

end

end A387781.P8729054652908294484

namespace A387781

/-- `A387778(n)+2*A387779(n)` -/
def P8729054652908294484.Spec : Prop :=
  ∀ n, P8729054652908294484.a n = A387781 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8729054652908294484.correct : P8729054652908294484.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387781] [A387781.P8729054652908294484.a, A387781.P9312498711878284071.a] [A387778, A387778.P3671002558961841931.a, A387779, A387779.P1712524356062452920.a]

end A387781

/-! ## A387781.P12761865376580219683

`A087953(n+2)-A000045(2*n+1)`
-/

namespace A387781.P12761865376580219683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087953 (n + 2) - A000045 (2 * n + 1)

end

end A387781.P12761865376580219683

namespace A387781

/-- `A087953(n+2)-A000045(2*n+1)` -/
def P12761865376580219683.Spec : Prop :=
  ∀ n, P12761865376580219683.a n = A387781 n

end A387781

/-! ## A387781.P18076750080480886151

`A293633(2*(n+1))+A293632(2*(n+1))`
-/

namespace A387781.P18076750080480886151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293633 (2 * (n + 1)) + A293632 (2 * (n + 1))

end

end A387781.P18076750080480886151

namespace A387781

/-- `A293633(2*(n+1))+A293632(2*(n+1))` -/
def P18076750080480886151.Spec : Prop :=
  ∀ n, P18076750080480886151.a n = A387781 n

end A387781

/-! ## A387781.P2827230917525448768

`A387779(n)-(A387778(n)-A387780(n))`
-/

namespace A387781.P2827230917525448768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387779 n - (A387778 n - A387780 n)

end

end A387781.P2827230917525448768

namespace A387781

/-- `A387779(n)-(A387778(n)-A387780(n))` -/
def P2827230917525448768.Spec : Prop :=
  ∀ n, P2827230917525448768.a n = A387781 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2827230917525448768.correct : P2827230917525448768.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387781] [A387781.P2827230917525448768.a, A387781.P9312498711878284071.a] [A387778, A387778.P3671002558961841931.a, A387779, A387779.P1712524356062452920.a, A387780, A387780.P16098913679345694359.a]

end A387781

/-! ## A387781.P475897686715236478

`A001906(n+1)+A001906(n+1)-A387778(n)`
-/

namespace A387781.P475897686715236478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 1) + (A001906 (n + 1) - A387778 n)

end

end A387781.P475897686715236478

namespace A387781

/-- `A001906(n+1)+A001906(n+1)-A387778(n)` -/
def P475897686715236478.Spec : Prop :=
  ∀ n, P475897686715236478.a n = A387781 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P475897686715236478.correct : P475897686715236478.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387781] [A387781.P475897686715236478.a, A387781.P9312498711878284071.a] [A001906, A001906.P15149022156944616941.a, A387778, A387778.P3671002558961841931.a]

end A387781

/-!
# A387782: Lower (1/3)-midsequence of (F(2n)) and (F(2n+1)), where F=A000045 (Fibonacci numbers); see Comments.

The programs for A387782, the canonical program `A387782.P7316047337897605881` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387782 has offset 1).

The definition of A387782 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387782.P5936881678989092964

`ogf((x-x^2+2x^3-x^4)/(1-3x+x^2-x^4+3x^5-x^6))`
-/

namespace A387782.P5936881678989092964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1, 2, -1] [1, -3, 1, 0, -1, 3, -1] n

end

end A387782.P5936881678989092964

namespace A387782

/-- `ogf((x-x^2+2x^3-x^4)/(1-3x+x^2-x^4+3x^5-x^6))` -/
def P5936881678989092964.Spec : Prop :=
  ∀ n, P5936881678989092964.a n = A387782 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5936881678989092964.correct : P5936881678989092964.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A387782, Nat.add_sub_cancel, A387782.P5936881678989092964.a, A387782.P7316047337897605881.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A387782

/-! ## A387782.P7316047337897605881

`3*a(n-1)-a(n-2)+a(n-4)-3*a(n-5)+a(n-6)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=7, a(4)=18, a(5)=48`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387782

/-- `3*a(n-1)-a(n-2)+a(n-4)-3*a(n-5)+a(n-6)` -/
def P7316047337897605881.Spec : Prop :=
  ∀ n, P7316047337897605881.a n = A387782 (n + 1)

theorem P7316047337897605881.correct : P7316047337897605881.Spec := by
  intro n
  simp only [A387782, Nat.add_sub_cancel]

end A387782

/-! ## A387782.P11315967583135119625

`floor(1/3*A000045(2*(n+1)))`
-/

namespace A387782.P11315967583135119625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 : ℚ) / 3 * (A000045 (2 * (n + 1)) : ℚ)⌋

end

end A387782.P11315967583135119625

namespace A387782

/-- `floor(1/3*A000045(2*(n+1)))` -/
def P11315967583135119625.Spec : Prop :=
  ∀ n, P11315967583135119625.a n = A387782 (n + 1)

end A387782

/-! ## A387782.P8990072736134016331

`A004696(2*(n+1))`
-/

namespace A387782.P8990072736134016331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004696 (2 * (n + 1))

end

end A387782.P8990072736134016331

namespace A387782

/-- `A004696(2*(n+1))` -/
def P8990072736134016331.Spec : Prop :=
  ∀ n, P8990072736134016331.a n = A387782 (n + 1)

end A387782

/-! ## A387782.P15492940500871276962

`A099484(n)-char[4*n]`
-/

namespace A387782.P15492940500871276962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099484 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A387782.P15492940500871276962

namespace A387782

/-- `A099484(n)-char[4*n]` -/
def P15492940500871276962.Spec : Prop :=
  ∀ n, P15492940500871276962.a n = A387782 (n + 1)

end A387782

/-! ## A387782.P15620273525917777794

`record[A004696(lcm(2, n)/2+1)]`
-/

namespace A387782.P15620273525917777794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004696 (SequenceMachineLib.roundAway ((Nat.lcm 2 n : ℚ) / 2 + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A387782.P15620273525917777794

namespace A387782

/-- `record[A004696(lcm(2, n)/2+1)]` -/
def P15620273525917777794.Spec : Prop :=
  ∀ n, P15620273525917777794.a n = A387782 (n + 1)

end A387782

/-! ## A387782.P101787056394496146

`A387783(n)-A059841(n)`
-/

namespace A387782.P101787056394496146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387783 n - A059841 n

end

end A387782.P101787056394496146

namespace A387782

/-- `A387783(n)-A059841(n)` -/
def P101787056394496146.Spec : Prop :=
  ∀ n, P101787056394496146.a n = A387782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P101787056394496146.correct : P101787056394496146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387782] [A387782.P101787056394496146.a, A387782.P7316047337897605881.a] [A059841, A059841.P7264174615531153985.a, A387783, A387783.P8792000688984517469.a]

end A387782

/-! ## A387782.P8655065180129164202

`min(A099483(n), A099484(n))`
-/

namespace A387782.P8655065180129164202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A099483 n) (A099484 n)

end

end A387782.P8655065180129164202

namespace A387782

/-- `min(A099483(n), A099484(n))` -/
def P8655065180129164202.Spec : Prop :=
  ∀ n, P8655065180129164202.a n = A387782 (n + 1)

end A387782

/-! ## A387782.P9290207528685448457

`A387783(n)-A056594(n)*A056594(n)`
-/

namespace A387782.P9290207528685448457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387783 n - A056594 n * A056594 n

end

end A387782.P9290207528685448457

namespace A387782

/-- `A387783(n)-A056594(n)*A056594(n)` -/
def P9290207528685448457.Spec : Prop :=
  ∀ n, P9290207528685448457.a n = A387782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9290207528685448457.correct : P9290207528685448457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387782] [A387782.P9290207528685448457.a, A387782.P7316047337897605881.a] [A056594, A056594.P16236062631889685808.a, A387783, A387783.P8792000688984517469.a]

end A387782

/-! ## A387782.P11474747195544434686

`A387784(n)-A099483(n)`
-/

namespace A387782.P11474747195544434686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387784 n - A099483 n

end

end A387782.P11474747195544434686

namespace A387782

/-- `A387784(n)-A099483(n)` -/
def P11474747195544434686.Spec : Prop :=
  ∀ n, P11474747195544434686.a n = A387782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11474747195544434686.correct : P11474747195544434686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387782] [A387782.P11474747195544434686.a, A387782.P7316047337897605881.a] [A099483, A099483.P11366082103204614783.a, A387784, A387784.P799340563457406706.a]

end A387782

/-! ## A387782.P11862110295884501038

`A099485(n)-A387783(n)`
-/

namespace A387782.P11862110295884501038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099485 n - A387783 n

end

end A387782.P11862110295884501038

namespace A387782

/-- `A099485(n)-A387783(n)` -/
def P11862110295884501038.Spec : Prop :=
  ∀ n, P11862110295884501038.a n = A387782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11862110295884501038.correct : P11862110295884501038.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387782] [A387782.P11862110295884501038.a, A387782.P7316047337897605881.a] [A099485, A099485.P13100285222294234245.a, A387783, A387783.P8792000688984517469.a]

end A387782

/-! ## A387782.P15637114690042007751

`A001906(n+1)-A387785(n)`
-/

namespace A387782.P15637114690042007751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 1) - A387785 n

end

end A387782.P15637114690042007751

namespace A387782

/-- `A001906(n+1)-A387785(n)` -/
def P15637114690042007751.Spec : Prop :=
  ∀ n, P15637114690042007751.a n = A387782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15637114690042007751.correct : P15637114690042007751.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387782] [A387782.P15637114690042007751.a, A387782.P7316047337897605881.a] [A001906, A001906.P15149022156944616941.a, A387785, A387785.P18370146105951954786.a]

end A387782

/-! ## A387782.P7873170331188584722

`A088305(n+1)-A387785(n)`
-/

namespace A387782.P7873170331188584722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088305 (n + 1) - A387785 n

end

end A387782.P7873170331188584722

namespace A387782

/-- `A088305(n+1)-A387785(n)` -/
def P7873170331188584722.Spec : Prop :=
  ∀ n, P7873170331188584722.a n = A387782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7873170331188584722.correct : P7873170331188584722.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387782] [A387782.P7873170331188584722.a, A387782.P7316047337897605881.a] [A088305, A088305.P15158109030213123408.a, A387785, A387785.P18370146105951954786.a]

end A387782

/-! ## A387782.P6877684175266506123

`A192068(n+1)-A387784(n)`
-/

namespace A387782.P6877684175266506123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192068 (n + 1) - A387784 n

end

end A387782.P6877684175266506123

namespace A387782

/-- `A192068(n+1)-A387784(n)` -/
def P6877684175266506123.Spec : Prop :=
  ∀ n, P6877684175266506123.a n = A387782 (n + 1)

end A387782

/-! ## A387782.P3343393240825661712

`A387783(n)+A387784(n)-A387785(n)`
-/

namespace A387782.P3343393240825661712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387783 n + (A387784 n - A387785 n)

end

end A387782.P3343393240825661712

namespace A387782

/-- `A387783(n)+A387784(n)-A387785(n)` -/
def P3343393240825661712.Spec : Prop :=
  ∀ n, P3343393240825661712.a n = A387782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3343393240825661712.correct : P3343393240825661712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387782] [A387782.P3343393240825661712.a, A387782.P7316047337897605881.a] [A387783, A387783.P8792000688984517469.a, A387784, A387784.P799340563457406706.a, A387785, A387785.P18370146105951954786.a]

end A387782

/-! ## A387782.P15161907547785742703

`A001906(n)-(A387785(n)-A122367(n))`
-/

namespace A387782.P15161907547785742703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 n - (A387785 n - A122367 n)

end

end A387782.P15161907547785742703

namespace A387782

/-- `A001906(n)-(A387785(n)-A122367(n))` -/
def P15161907547785742703.Spec : Prop :=
  ∀ n, P15161907547785742703.a n = A387782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15161907547785742703.correct : P15161907547785742703.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387782] [A387782.P15161907547785742703.a, A387782.P7316047337897605881.a] [A001906, A001906.P15149022156944616941.a, A122367, A122367.P7867433205098725434.a, A387785, A387785.P18370146105951954786.a]

end A387782

/-! ## A387782.P622248446923937955

`A000045(n+1)*A000204(n+1)-A387785(n)`
-/

namespace A387782.P622248446923937955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) * A000204 (n + 1) - A387785 n

end

end A387782.P622248446923937955

namespace A387782

/-- `A000045(n+1)*A000204(n+1)-A387785(n)` -/
def P622248446923937955.Spec : Prop :=
  ∀ n, P622248446923937955.a n = A387782 (n + 1)

end A387782

/-! ## A387782.P3070442343146745100

`A001906(n+2)-A387783(n+2)`
-/

namespace A387782.P3070442343146745100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 2) - A387783 (n + 2)

end

end A387782.P3070442343146745100

namespace A387782

/-- `A001906(n+2)-A387783(n+2)` -/
def P3070442343146745100.Spec : Prop :=
  ∀ n, P3070442343146745100.a n = A387782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3070442343146745100.correct : P3070442343146745100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387782] [A387782.P3070442343146745100.a, A387782.P7316047337897605881.a] [A001906, A001906.P15149022156944616941.a, A387783, A387783.P8792000688984517469.a]

end A387782

/-! ## A387782.P6241886315383438737

`A088305(n+2)-A387783(n+2)`
-/

namespace A387782.P6241886315383438737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088305 (n + 2) - A387783 (n + 2)

end

end A387782.P6241886315383438737

namespace A387782

/-- `A088305(n+2)-A387783(n+2)` -/
def P6241886315383438737.Spec : Prop :=
  ∀ n, P6241886315383438737.a n = A387782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6241886315383438737.correct : P6241886315383438737.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387782] [A387782.P6241886315383438737.a, A387782.P7316047337897605881.a] [A088305, A088305.P15158109030213123408.a, A387783, A387783.P8792000688984517469.a]

end A387782

/-! ## A387782.P6983698169791287999

`A048575(n)-(A387785(n)+A122367(n))`
-/

namespace A387782.P6983698169791287999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048575 n - (A387785 n + A122367 n)

end

end A387782.P6983698169791287999

namespace A387782

/-- `A048575(n)-(A387785(n)+A122367(n))` -/
def P6983698169791287999.Spec : Prop :=
  ∀ n, P6983698169791287999.a n = A387782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6983698169791287999.correct : P6983698169791287999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387782] [A387782.P6983698169791287999.a, A387782.P7316047337897605881.a] [A048575, A048575.P12938457523830492032.a, A122367, A122367.P7867433205098725434.a, A387785, A387785.P18370146105951954786.a]

end A387782

/-!
# A387783: Upper (1/3)-midsequence of (F(2n)) and (F(2n+1)), where F=A000045 (Fibonacci numbers); see Comments.

The programs for A387783, the canonical program `A387783.P8792000688984517469` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387783 has offset 0).

The definition of A387783 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387783.P11217264481017808852

`ogf((1-2x+x^2-x^3)/(1-3x+x^2-x^4+3x^5-x^6))`
-/

namespace A387783.P11217264481017808852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1, -1] [1, -3, 1, 0, -1, 3, -1] n

end

end A387783.P11217264481017808852

namespace A387783

/-- `ogf((1-2x+x^2-x^3)/(1-3x+x^2-x^4+3x^5-x^6))` -/
def P11217264481017808852.Spec : Prop :=
  ∀ n, P11217264481017808852.a n = A387783 n

/-- Found by the tactic `generating_function`. -/
theorem P11217264481017808852.correct : P11217264481017808852.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A387783, Nat.add_sub_cancel, A387783.P11217264481017808852.a, A387783.P8792000688984517469.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A387783

/-! ## A387783.P8792000688984517469

`3*a(n-1)-a(n-2)+a(n-4)-3*a(n-5)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=7, a(4)=19, a(5)=48`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387783

/-- `3*a(n-1)-a(n-2)+a(n-4)-3*a(n-5)+a(n-6)` -/
def P8792000688984517469.Spec : Prop :=
  ∀ n, P8792000688984517469.a n = A387783 n

theorem P8792000688984517469.correct : P8792000688984517469.Spec := by
  intro n
  simp only [A387783]

end A387783

/-! ## A387783.P2448540400801547417

`ceil(1/3*A000045(2*n+2))`
-/

namespace A387783.P2448540400801547417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(1 : ℚ) / 3 * (A000045 (2 * n + 2) : ℚ)⌉

end

end A387783.P2448540400801547417

namespace A387783

/-- `ceil(1/3*A000045(2*n+2))` -/
def P2448540400801547417.Spec : Prop :=
  ∀ n, P2448540400801547417.a n = A387783 n

end A387783

/-! ## A387783.P9357825741184504889

`1/4+(-1)^n/4+A001906(n+1)/3+A056594(n)/6`
-/

namespace A387783.P9357825741184504889
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 4 + ((-1) ^ n : ℚ) / 4 + (A001906 (n + 1) : ℚ) / 3 + (A056594 n : ℚ) / 6

end

end A387783.P9357825741184504889

namespace A387783

/-- `1/4+(-1)^n/4+A001906(n+1)/3+A056594(n)/6` -/
def P9357825741184504889.Spec : Prop :=
  ∀ n, P9357825741184504889.a n = (A387783 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9357825741184504889.correct : P9357825741184504889.Spec := by
  sequence_tactic Tactics.window7_closers_references [A387783] [A387783.P9357825741184504889.a, A387783.P8792000688984517469.a] [A001906, A001906.P15149022156944616941.a, A056594, A056594.P16236062631889685808.a]

end A387783

/-! ## A387783.P3740542762932121566

`A293543(2*(n+1))`
-/

namespace A387783.P3740542762932121566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293543 (2 * (n + 1))

end

end A387783.P3740542762932121566

namespace A387783

/-- `A293543(2*(n+1))` -/
def P3740542762932121566.Spec : Prop :=
  ∀ n, P3740542762932121566.a n = A387783 n

end A387783

/-! ## A387783.P1604688727486360833

`A121262(n)+A099483(n)`
-/

namespace A387783.P1604688727486360833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 n + A099483 n

end

end A387783.P1604688727486360833

namespace A387783

/-- `A121262(n)+A099483(n)` -/
def P1604688727486360833.Spec : Prop :=
  ∀ n, P1604688727486360833.a n = A387783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1604688727486360833.correct : P1604688727486360833.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387783] [A387783.P1604688727486360833.a, A387783.P8792000688984517469.a] [A099483, A099483.P11366082103204614783.a, A121262, A121262.P5808261376347758400.a]

end A387783

/-! ## A387783.P6681948199123249159

`max(A099483(n), A099484(n))`
-/

namespace A387783.P6681948199123249159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A099483 n) (A099484 n)

end

end A387783.P6681948199123249159

namespace A387783

/-- `max(A099483(n), A099484(n))` -/
def P6681948199123249159.Spec : Prop :=
  ∀ n, P6681948199123249159.a n = A387783 n

end A387783

/-! ## A387783.P12163917184336974307

`A387782(n+1)+A059841(n)`
-/

namespace A387783.P12163917184336974307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387782 (n + 1) + A059841 n

end

end A387783.P12163917184336974307

namespace A387783

/-- `A387782(n+1)+A059841(n)` -/
def P12163917184336974307.Spec : Prop :=
  ∀ n, P12163917184336974307.a n = A387783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12163917184336974307.correct : P12163917184336974307.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387783] [A387783.P12163917184336974307.a, A387783.P8792000688984517469.a] [A059841, A059841.P7264174615531153985.a, A387782, A387782.P7316047337897605881.a]

end A387783

/-! ## A387783.P16031561410680098228

`A387782(n+1)+A056594(n)*A056594(n)`
-/

namespace A387783.P16031561410680098228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387782 (n + 1) + A056594 n * A056594 n

end

end A387783.P16031561410680098228

namespace A387783

/-- `A387782(n+1)+A056594(n)*A056594(n)` -/
def P16031561410680098228.Spec : Prop :=
  ∀ n, P16031561410680098228.a n = A387783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16031561410680098228.correct : P16031561410680098228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387783] [A387783.P16031561410680098228.a, A387783.P8792000688984517469.a] [A056594, A056594.P16236062631889685808.a, A387782, A387782.P7316047337897605881.a]

end A387783

/-! ## A387783.P1846120465213223544

`A387785(n)-A099483(n)`
-/

namespace A387783.P1846120465213223544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387785 n - A099483 n

end

end A387783.P1846120465213223544

namespace A387783

/-- `A387785(n)-A099483(n)` -/
def P1846120465213223544.Spec : Prop :=
  ∀ n, P1846120465213223544.a n = A387783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1846120465213223544.correct : P1846120465213223544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387783] [A387783.P1846120465213223544.a, A387783.P8792000688984517469.a] [A099483, A099483.P11366082103204614783.a, A387785, A387785.P18370146105951954786.a]

end A387783

/-! ## A387783.P5668074669811878537

`A001906(n+1)-A387784(n)`
-/

namespace A387783.P5668074669811878537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 1) - A387784 n

end

end A387783.P5668074669811878537

namespace A387783

/-- `A001906(n+1)-A387784(n)` -/
def P5668074669811878537.Spec : Prop :=
  ∀ n, P5668074669811878537.a n = A387783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5668074669811878537.correct : P5668074669811878537.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387783] [A387783.P5668074669811878537.a, A387783.P8792000688984517469.a] [A001906, A001906.P15149022156944616941.a, A387784, A387784.P799340563457406706.a]

end A387783

/-! ## A387783.P16104464442995569522

`A088305(n+1)-A387784(n)`
-/

namespace A387783.P16104464442995569522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088305 (n + 1) - A387784 n

end

end A387783.P16104464442995569522

namespace A387783

/-- `A088305(n+1)-A387784(n)` -/
def P16104464442995569522.Spec : Prop :=
  ∀ n, P16104464442995569522.a n = A387783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16104464442995569522.correct : P16104464442995569522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387783] [A387783.P16104464442995569522.a, A387783.P8792000688984517469.a] [A088305, A088305.P15158109030213123408.a, A387784, A387784.P799340563457406706.a]

end A387783

/-! ## A387783.P883447210523191088

`A099485(n)-A387782(n+1)`
-/

namespace A387783.P883447210523191088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099485 n - A387782 (n + 1)

end

end A387783.P883447210523191088

namespace A387783

/-- `A099485(n)-A387782(n+1)` -/
def P883447210523191088.Spec : Prop :=
  ∀ n, P883447210523191088.a n = A387783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P883447210523191088.correct : P883447210523191088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387783] [A387783.P883447210523191088.a, A387783.P8792000688984517469.a] [A099485, A099485.P13100285222294234245.a, A387782, A387782.P7316047337897605881.a]

end A387783

/-! ## A387783.P6775282412536551024

`A387782(n+1)+A387785(n)-A387784(n)`
-/

namespace A387783.P6775282412536551024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387782 (n + 1) + (A387785 n - A387784 n)

end

end A387783.P6775282412536551024

namespace A387783

/-- `A387782(n+1)+A387785(n)-A387784(n)` -/
def P6775282412536551024.Spec : Prop :=
  ∀ n, P6775282412536551024.a n = A387783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6775282412536551024.correct : P6775282412536551024.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387783] [A387783.P6775282412536551024.a, A387783.P8792000688984517469.a] [A387782, A387782.P7316047337897605881.a, A387784, A387784.P799340563457406706.a, A387785, A387785.P18370146105951954786.a]

end A387783

/-! ## A387783.P7878044914848341082

`A001906(n+2)-A387782(n+3)`
-/

namespace A387783.P7878044914848341082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 2) - A387782 (n + 3)

end

end A387783.P7878044914848341082

namespace A387783

/-- `A001906(n+2)-A387782(n+3)` -/
def P7878044914848341082.Spec : Prop :=
  ∀ n, P7878044914848341082.a n = A387783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7878044914848341082.correct : P7878044914848341082.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387783] [A387783.P7878044914848341082.a, A387783.P8792000688984517469.a] [A001906, A001906.P15149022156944616941.a, A387782, A387782.P7316047337897605881.a]

end A387783

/-! ## A387783.P17497826558773511349

`A387785(n+2)-A048575(n+1)`
-/

namespace A387783.P17497826558773511349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387785 (n + 2) - A048575 (n + 1)

end

end A387783.P17497826558773511349

namespace A387783

/-- `A387785(n+2)-A048575(n+1)` -/
def P17497826558773511349.Spec : Prop :=
  ∀ n, P17497826558773511349.a n = A387783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17497826558773511349.correct : P17497826558773511349.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387783] [A387783.P17497826558773511349.a, A387783.P8792000688984517469.a] [A048575, A048575.P12938457523830492032.a, A387785, A387785.P18370146105951954786.a]

end A387783

/-! ## A387783.P2436244746890379735

`A387785(n+2)-A122367(n+2)`
-/

namespace A387783.P2436244746890379735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387785 (n + 2) - A122367 (n + 2)

end

end A387783.P2436244746890379735

namespace A387783

/-- `A387785(n+2)-A122367(n+2)` -/
def P2436244746890379735.Spec : Prop :=
  ∀ n, P2436244746890379735.a n = A387783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2436244746890379735.correct : P2436244746890379735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387783] [A387783.P2436244746890379735.a, A387783.P8792000688984517469.a] [A122367, A122367.P7867433205098725434.a, A387785, A387785.P18370146105951954786.a]

end A387783

/-! ## A387783.P4811673523701315839

`A387782(n+1)+A056594(n²)`
-/

namespace A387783.P4811673523701315839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387782 (n + 1) + A056594 (n ^ 2)

end

end A387783.P4811673523701315839

namespace A387783

/-- `A387782(n+1)+A056594(n²)` -/
def P4811673523701315839.Spec : Prop :=
  ∀ n, P4811673523701315839.a n = A387783 n

end A387783

/-!
# A387784: Lower (2/3)-midsequence of (F(2n)) and (F(2n+1)), where F=A000045 (Fibonacci numbers); see Comments.

The programs for A387784, the canonical program `A387784.P799340563457406706` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387784 has offset 0).

The definition of A387784 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387784.P6095917329688085679

`ogf((2x-x^2+x^3-x^4)/(1-3x+x^2-x^4+3x^5-x^6))`
-/

namespace A387784.P6095917329688085679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -1, 1, -1] [1, -3, 1, 0, -1, 3, -1] n

end

end A387784.P6095917329688085679

namespace A387784

/-- `ogf((2x-x^2+x^3-x^4)/(1-3x+x^2-x^4+3x^5-x^6))` -/
def P6095917329688085679.Spec : Prop :=
  ∀ n, P6095917329688085679.a n = A387784 n

/-- Found by the tactic `generating_function`. -/
theorem P6095917329688085679.correct : P6095917329688085679.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A387784, Nat.add_sub_cancel, A387784.P6095917329688085679.a, A387784.P799340563457406706.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A387784

/-! ## A387784.P799340563457406706

`3*a(n-1)-a(n-2)+a(n-4)-3*a(n-5)+a(n-6)` with `a(0)=0, a(1)=2, a(2)=5, a(3)=14, a(4)=36, a(5)=96`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387784

/-- `3*a(n-1)-a(n-2)+a(n-4)-3*a(n-5)+a(n-6)` -/
def P799340563457406706.Spec : Prop :=
  ∀ n, P799340563457406706.a n = A387784 n

theorem P799340563457406706.correct : P799340563457406706.Spec := by
  intro n
  simp only [A387784]

end A387784

/-! ## A387784.P11787385069291626051

`floor(2/3*A000045(2*n+2))`
-/

namespace A387784.P11787385069291626051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) / 3 * (A000045 (2 * n + 2) : ℚ)⌋

end

end A387784.P11787385069291626051

namespace A387784

/-- `floor(2/3*A000045(2*n+2))` -/
def P11787385069291626051.Spec : Prop :=
  ∀ n, P11787385069291626051.a n = A387784 n

end A387784

/-! ## A387784.P4954297114089368738

`A293545(2*(n+1))`
-/

namespace A387784.P4954297114089368738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293545 (2 * (n + 1))

end

end A387784.P4954297114089368738

namespace A387784

/-- `A293545(2*(n+1))` -/
def P4954297114089368738.Spec : Prop :=
  ∀ n, P4954297114089368738.a n = A387784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4954297114089368738.correct : P4954297114089368738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387784] [A387784.P4954297114089368738.a, A387784.P799340563457406706.a] [A293545, A293545.P17599913452501897933.a]

end A387784

/-! ## A387784.P5211015293146509690

`floor(2/3*A001906(n+1))`
-/

namespace A387784.P5211015293146509690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) / 3 * (A001906 (n + 1) : ℚ)⌋

end

end A387784.P5211015293146509690

namespace A387784

/-- `floor(2/3*A001906(n+1))` -/
def P5211015293146509690.Spec : Prop :=
  ∀ n, P5211015293146509690.a n = A387784 n

end A387784

/-! ## A387784.P6128126946233548935

`A387785(n)+∑[(-1)^(n-1)]`
-/

namespace A387784.P6128126946233548935
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A387785 n : ℚ) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A387784.P6128126946233548935

namespace A387784

/-- `A387785(n)+∑[(-1)^(n-1)]` -/
def P6128126946233548935.Spec : Prop :=
  ∀ n, P6128126946233548935.a n = (A387784 n : ℚ)

end A387784

/-! ## A387784.P1182886019889125975

`A099485(n)-A121262(n)`
-/

namespace A387784.P1182886019889125975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099485 n - A121262 n

end

end A387784.P1182886019889125975

namespace A387784

/-- `A099485(n)-A121262(n)` -/
def P1182886019889125975.Spec : Prop :=
  ∀ n, P1182886019889125975.a n = A387784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1182886019889125975.correct : P1182886019889125975.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387784] [A387784.P1182886019889125975.a, A387784.P799340563457406706.a] [A099485, A099485.P13100285222294234245.a, A121262, A121262.P5808261376347758400.a]

end A387784

/-! ## A387784.P11377481342566932500

`A387782(n+1)+A099483(n)`
-/

namespace A387784.P11377481342566932500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387782 (n + 1) + A099483 n

end

end A387784.P11377481342566932500

namespace A387784

/-- `A387782(n+1)+A099483(n)` -/
def P11377481342566932500.Spec : Prop :=
  ∀ n, P11377481342566932500.a n = A387784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11377481342566932500.correct : P11377481342566932500.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387784] [A387784.P11377481342566932500.a, A387784.P799340563457406706.a] [A099483, A099483.P11366082103204614783.a, A387782, A387782.P7316047337897605881.a]

end A387784

/-! ## A387784.P13928054667883354276

`A001906(n+1)-A387783(n)`
-/

namespace A387784.P13928054667883354276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 1) - A387783 n

end

end A387784.P13928054667883354276

namespace A387784

/-- `A001906(n+1)-A387783(n)` -/
def P13928054667883354276.Spec : Prop :=
  ∀ n, P13928054667883354276.a n = A387784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13928054667883354276.correct : P13928054667883354276.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387784] [A387784.P13928054667883354276.a, A387784.P799340563457406706.a] [A001906, A001906.P15149022156944616941.a, A387783, A387783.P8792000688984517469.a]

end A387784

/-! ## A387784.P16165502042397947080

`A088305(n+1)-A387783(n)`
-/

namespace A387784.P16165502042397947080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088305 (n + 1) - A387783 n

end

end A387784.P16165502042397947080

namespace A387784

/-- `A088305(n+1)-A387783(n)` -/
def P16165502042397947080.Spec : Prop :=
  ∀ n, P16165502042397947080.a n = A387784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16165502042397947080.correct : P16165502042397947080.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387784] [A387784.P16165502042397947080.a, A387784.P799340563457406706.a] [A088305, A088305.P15158109030213123408.a, A387783, A387783.P8792000688984517469.a]

end A387784

/-! ## A387784.P1464194348542798933

`A192068(n+1)-A387782(n+1)`
-/

namespace A387784.P1464194348542798933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192068 (n + 1) - A387782 (n + 1)

end

end A387784.P1464194348542798933

namespace A387784

/-- `A192068(n+1)-A387782(n+1)` -/
def P1464194348542798933.Spec : Prop :=
  ∀ n, P1464194348542798933.a n = A387784 n

end A387784

/-! ## A387784.P3176301951948186274

`A387782(n+1)+A387785(n)-A387783(n)`
-/

namespace A387784.P3176301951948186274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387782 (n + 1) + (A387785 n - A387783 n)

end

end A387784.P3176301951948186274

namespace A387784

/-- `A387782(n+1)+A387785(n)-A387783(n)` -/
def P3176301951948186274.Spec : Prop :=
  ∀ n, P3176301951948186274.a n = A387784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3176301951948186274.correct : P3176301951948186274.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387784] [A387784.P3176301951948186274.a, A387784.P799340563457406706.a] [A387782, A387782.P7316047337897605881.a, A387783, A387783.P8792000688984517469.a, A387785, A387785.P18370146105951954786.a]

end A387784

/-! ## A387784.P2359717750643781777

`A387780(n)-(A387783(n)+A387778(n))`
-/

namespace A387784.P2359717750643781777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387780 n - (A387783 n + A387778 n)

end

end A387784.P2359717750643781777

namespace A387784

/-- `A387780(n)-(A387783(n)+A387778(n))` -/
def P2359717750643781777.Spec : Prop :=
  ∀ n, P2359717750643781777.a n = A387784 n

end A387784

/-! ## A387784.P4810333938971151799

`A387781(n)-(A387783(n)+A387779(n))`
-/

namespace A387784.P4810333938971151799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387781 n - (A387783 n + A387779 n)

end

end A387784.P4810333938971151799

namespace A387784

/-- `A387781(n)-(A387783(n)+A387779(n))` -/
def P4810333938971151799.Spec : Prop :=
  ∀ n, P4810333938971151799.a n = A387784 n

end A387784

/-!
# A387785: Upper (2/3)-midsequence of (F(2n)) and (F(2n+1)), where F=A000045 (Fibonacci numbers); see Comments.

The programs for A387785, the canonical program `A387785.P18370146105951954786` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A387785 has offset 0).

The definition of A387785 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A387785.P390298854794514502

`ogf((1-x+x^2-2x^3)/(1-3x+x^2-x^4+3x^5-x^6))`
-/

namespace A387785.P390298854794514502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1, -2] [1, -3, 1, 0, -1, 3, -1] n

end

end A387785.P390298854794514502

namespace A387785

/-- `ogf((1-x+x^2-2x^3)/(1-3x+x^2-x^4+3x^5-x^6))` -/
def P390298854794514502.Spec : Prop :=
  ∀ n, P390298854794514502.a n = A387785 n

/-- Found by the tactic `generating_function`. -/
theorem P390298854794514502.correct : P390298854794514502.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A387785, Nat.add_sub_cancel, A387785.P390298854794514502.a, A387785.P18370146105951954786.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A387785

/-! ## A387785.P18370146105951954786

`3*a(n-1)-a(n-2)+a(n-4)-3*a(n-5)+a(n-6)` with `a(0)=1, a(1)=2, a(2)=6, a(3)=14, a(4)=37, a(5)=96`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A387785

/-- `3*a(n-1)-a(n-2)+a(n-4)-3*a(n-5)+a(n-6)` -/
def P18370146105951954786.Spec : Prop :=
  ∀ n, P18370146105951954786.a n = A387785 n

theorem P18370146105951954786.correct : P18370146105951954786.Spec := by
  intro n
  simp only [A387785]

end A387785

/-! ## A387785.P3320135961690570471

`1/4+(-1)^n/4+2*A001906(n+1)/3-A056594(n)/6`
-/

namespace A387785.P3320135961690570471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 4 + ((-1) ^ n : ℚ) / 4 + (2 * A001906 (n + 1) : ℚ) / 3 - (A056594 n : ℚ) / 6

end

end A387785.P3320135961690570471

namespace A387785

/-- `1/4+(-1)^n/4+2*A001906(n+1)/3-A056594(n)/6` -/
def P3320135961690570471.Spec : Prop :=
  ∀ n, P3320135961690570471.a n = (A387785 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3320135961690570471.correct : P3320135961690570471.Spec := by
  sequence_tactic Tactics.window7_closers_references [A387785] [A387785.P3320135961690570471.a, A387785.P18370146105951954786.a] [A001906, A001906.P15149022156944616941.a, A056594, A056594.P16236062631889685808.a]

end A387785

/-! ## A387785.P2662068242995342751

`A293546(2*(n+1))`
-/

namespace A387785.P2662068242995342751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293546 (2 * (n + 1))

end

end A387785.P2662068242995342751

namespace A387785

/-- `A293546(2*(n+1))` -/
def P2662068242995342751.Spec : Prop :=
  ∀ n, P2662068242995342751.a n = A387785 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2662068242995342751.correct : P2662068242995342751.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387785] [A387785.P2662068242995342751.a, A387785.P18370146105951954786.a] [A293546, A293546.P1088660025506963075.a]

end A387785

/-! ## A387785.P3976384051011498863

`A387784(n)+log2(gcd(2, n))`
-/

namespace A387785.P3976384051011498863
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A387784 n : ℝ) + Real.logb 2 (Nat.gcd 2 n : ℝ)

end

end A387785.P3976384051011498863

namespace A387785

/-- `A387784(n)+log2(gcd(2, n))` -/
def P3976384051011498863.Spec : Prop :=
  ∀ n, P3976384051011498863.a n = (A387785 n : ℝ)

end A387785

/-! ## A387785.P9818894448627664830

`A387784(n)+A059841(n)`
-/

namespace A387785.P9818894448627664830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387784 n + A059841 n

end

end A387785.P9818894448627664830

namespace A387785

/-- `A387784(n)+A059841(n)` -/
def P9818894448627664830.Spec : Prop :=
  ∀ n, P9818894448627664830.a n = A387785 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9818894448627664830.correct : P9818894448627664830.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387785] [A387785.P9818894448627664830.a, A387785.P18370146105951954786.a] [A059841, A059841.P7264174615531153985.a, A387784, A387784.P799340563457406706.a]

end A387785

/-! ## A387785.P12256533459254724902

`A387783(n)+A099483(n)`
-/

namespace A387785.P12256533459254724902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387783 n + A099483 n

end

end A387785.P12256533459254724902

namespace A387785

/-- `A387783(n)+A099483(n)` -/
def P12256533459254724902.Spec : Prop :=
  ∀ n, P12256533459254724902.a n = A387785 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12256533459254724902.correct : P12256533459254724902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387785] [A387785.P12256533459254724902.a, A387785.P18370146105951954786.a] [A099483, A099483.P11366082103204614783.a, A387783, A387783.P8792000688984517469.a]

end A387785

/-! ## A387785.P14801568381305903504

`A001906(n+1)-A387782(n+1)`
-/

namespace A387785.P14801568381305903504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 1) - A387782 (n + 1)

end

end A387785.P14801568381305903504

namespace A387785

/-- `A001906(n+1)-A387782(n+1)` -/
def P14801568381305903504.Spec : Prop :=
  ∀ n, P14801568381305903504.a n = A387785 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14801568381305903504.correct : P14801568381305903504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387785] [A387785.P14801568381305903504.a, A387785.P18370146105951954786.a] [A001906, A001906.P15149022156944616941.a, A387782, A387782.P7316047337897605881.a]

end A387785

/-! ## A387785.P17539345355960979007

`A387784(n)+A056594(n)*A056594(n)`
-/

namespace A387785.P17539345355960979007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387784 n + A056594 n * A056594 n

end

end A387785.P17539345355960979007

namespace A387785

/-- `A387784(n)+A056594(n)*A056594(n)` -/
def P17539345355960979007.Spec : Prop :=
  ∀ n, P17539345355960979007.a n = A387785 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17539345355960979007.correct : P17539345355960979007.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387785] [A387785.P17539345355960979007.a, A387785.P18370146105951954786.a] [A056594, A056594.P16236062631889685808.a, A387784, A387784.P799340563457406706.a]

end A387785

/-! ## A387785.P17865515725744366050

`A387778(n)+A387779(n)-A387782(n+1)`
-/

namespace A387785.P17865515725744366050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387778 n + (A387779 n - A387782 (n + 1))

end

end A387785.P17865515725744366050

namespace A387785

/-- `A387778(n)+A387779(n)-A387782(n+1)` -/
def P17865515725744366050.Spec : Prop :=
  ∀ n, P17865515725744366050.a n = A387785 n

end A387785

/-! ## A387785.P768851958378319585

`A387783(n)+A387784(n)-A387782(n+1)`
-/

namespace A387785.P768851958378319585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387783 n + (A387784 n - A387782 (n + 1))

end

end A387785.P768851958378319585

namespace A387785

/-- `A387783(n)+A387784(n)-A387782(n+1)` -/
def P768851958378319585.Spec : Prop :=
  ∀ n, P768851958378319585.a n = A387785 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P768851958378319585.correct : P768851958378319585.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387785] [A387785.P768851958378319585.a, A387785.P18370146105951954786.a] [A387782, A387782.P7316047337897605881.a, A387783, A387783.P8792000688984517469.a, A387784, A387784.P799340563457406706.a]

end A387785

/-! ## A387785.P12670809496760211462

`A387783(n+2)-A001519(n+2)`
-/

namespace A387785.P12670809496760211462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387783 (n + 2) - A001519 (n + 2)

end

end A387785.P12670809496760211462

namespace A387785

/-- `A387783(n+2)-A001519(n+2)` -/
def P12670809496760211462.Spec : Prop :=
  ∀ n, P12670809496760211462.a n = A387785 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12670809496760211462.correct : P12670809496760211462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A387785] [A387785.P12670809496760211462.a, A387785.P18370146105951954786.a] [A001519, A001519.P3024448327137573148.a, A387783, A387783.P8792000688984517469.a]

end A387785

/-! ## A387785.P3549840583161993420

`A387783(n+2)-A087123(2*n+1)`
-/

namespace A387785.P3549840583161993420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387783 (n + 2) - A087123 (2 * n + 1)

end

end A387785.P3549840583161993420

namespace A387785

/-- `A387783(n+2)-A087123(2*n+1)` -/
def P3549840583161993420.Spec : Prop :=
  ∀ n, P3549840583161993420.a n = A387785 n

end A387785

/-! ## A387785.P7500713795315970202

`A387780(n)-(A387782(n+1)+A387778(n))`
-/

namespace A387785.P7500713795315970202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387780 n - (A387782 (n + 1) + A387778 n)

end

end A387785.P7500713795315970202

namespace A387785

/-- `A387780(n)-(A387782(n+1)+A387778(n))` -/
def P7500713795315970202.Spec : Prop :=
  ∀ n, P7500713795315970202.a n = A387785 n

end A387785

/-! ## A387785.P6626154974855006288

`A387781(n)-(A387782(n+1)+A387779(n))`
-/

namespace A387785.P6626154974855006288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387781 n - (A387782 (n + 1) + A387779 n)

end

end A387785.P6626154974855006288

namespace A387785

/-- `A387781(n)-(A387782(n+1)+A387779(n))` -/
def P6626154974855006288.Spec : Prop :=
  ∀ n, P6626154974855006288.a n = A387785 n

end A387785

/-! ## A387785.P3327891685254282250

`A387784(n)+A056594(n²)`
-/

namespace A387785.P3327891685254282250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387784 n + A056594 (n ^ 2)

end

end A387785.P3327891685254282250

namespace A387785

/-- `A387784(n)+A056594(n²)` -/
def P3327891685254282250.Spec : Prop :=
  ∀ n, P3327891685254282250.a n = A387785 n

end A387785

/-!
# A387786: a(0)=2, a(1)=1, and thereafter a(n) = R(a(n-1) + a(n-2)) where R(x) = A004086(x) is the decimal digit reversal of x.

The programs for A387786, there is no canonical definition to state claims against.
-/

/-! ## A387786.P16309122940276343025

`A004086(a(n-1)+a(n-2))` with `a(0)=2, a(1)=1`
-/

namespace A387786.P16309122940276343025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  A004086 (a (n - 1) + a (n - 2)).toNat

end

end A387786.P16309122940276343025

/-!
# A387788: Maximum value of row n of table A387615.

The programs for A387788, there is no canonical definition to state claims against.
-/

/-! ## A387788.P14350039073390571888

`(n+1)*A079277(n+2)`
-/

namespace A387788.P14350039073390571888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A079277 (n + 2)

end

end A387788.P14350039073390571888

/-! ## A387788.P17493886611788308965

`lcm(A000027(n+1), A079277(n+2))`
-/

namespace A387788.P17493886611788308965
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000027 (n + 1)) (A079277 (n + 2))

end

end A387788.P17493886611788308965

/-! ## A387788.P17473921719861545211

`(2-A285699(n+2)+n)*(n+1)`
-/

namespace A387788.P17473921719861545211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A285699 (n + 2) + (n : ℤ)) * (n + 1 : ℤ)

end

end A387788.P17473921719861545211

/-! ## A387788.P11240514077544805504

`A206242(n+2)-A010051(n+2)`
-/

namespace A387788.P11240514077544805504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206242 (n + 2) - A010051 (n + 2)

end

end A387788.P11240514077544805504

/-! ## A387788.P16921907481938004343

`lcm(A075245(A004767(n)), A079277(n+2))`
-/

namespace A387788.P16921907481938004343
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A075245 (A004767 n).toNat) (A079277 (n + 2))

end

end A387788.P16921907481938004343

/-! ## A387788.P10250959484205115048

`A014684(A206242(n+2))`
-/

namespace A387788.P10250959484205115048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014684 (A206242 (n + 2)).toNat

end

end A387788.P10250959484205115048

/-!
# A387789: a(1) = 0, a(2*n) = a(n)+1, a(2*n+1) = floor((a(n)+a(n+1))/2) for n >= 1.

The programs for A387789, there is no canonical definition to state claims against.
-/

/-! ## A387789.P14766577625684704026

`A198044(A298204(n+1))%A000120(3*n+2)`
-/

namespace A387789.P14766577625684704026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A198044 (A298204 (n + 1)).toNat) (A000120 (3 * n + 2))

end

end A387789.P14766577625684704026

/-! ## A387789.P3908803366284421492

`A109129(2*(n+1))-A378283(A355927(n+2))`
-/

namespace A387789.P3908803366284421492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109129 (2 * (n + 1)) - A378283 (A355927 (n + 2)).toNat

end

end A387789.P3908803366284421492

/-! ## A387789.P4993420772723210907

`A330944(A333219(n+1)%A327447(3*n+2))`
-/

namespace A387789.P4993420772723210907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330944 (Int.tmod (A333219 (n + 1)) (A327447 (3 * n + 2))).toNat

end

end A387789.P4993420772723210907

/-! ## A387789.P1433120666774855354

`A124765(A178470(n)+A032022(2*(n+1)))-A087116(n)`
-/

namespace A387789.P1433120666774855354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124765 (A178470 n + A032022 (2 * (n + 1))).toNat - A087116 n

end

end A387789.P1433120666774855354

/-! ## A387789.P2203245272368875827

`A124769((n^gcd(2, ∑{e}[n, #]!))%A205478(n+1))`
-/

namespace A387789.P2203245272368875827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124769 (Int.tmod (n ^ Nat.gcd 2 (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) : ℤ) (A205478 (n + 1))).toNat

end

end A387789.P2203245272368875827

/-!
# A387790: Number of ways to write n as S(i) + S(j) + 2*S(k), where i,j,k are positive integers with i >= j, and S(k) is the sum of the first k primes.

The programs for A387790, there is no canonical definition to state claims against.
-/

/-! ## A387790.P8731521626839224504

`A373125(A042948(n)*A263415(n+1))`
-/

namespace A387790.P8731521626839224504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373125 (A042948 n * A263415 (n + 1)).toNat

end

end A387790.P8731521626839224504

/-! ## A387790.P9359119540172997683

`A258139(A389646(n+1)+A337454(n+1))`
-/

namespace A387790.P9359119540172997683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258139 (A389646 (n + 1) + A337454 (n + 1)).toNat

end

end A387790.P9359119540172997683

/-! ## A387790.P9715827853542087090

`A025431(n)*A194446(A369520(n))`
-/

namespace A387790.P9715827853542087090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025431 n * A194446 (A369520 n).toNat

end

end A387790.P9715827853542087090

/-! ## A387790.P8347280458533793201

`A046080(A193731(n)*A280069(n+3))`
-/

namespace A387790.P8347280458533793201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046080 (A193731 n * A280069 (n + 3)).toNat

end

end A387790.P8347280458533793201

/-! ## A387790.P10575417275199463151

`A037823(3*(n+1))*A373403(A311787(n))`
-/

namespace A387790.P10575417275199463151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037823 (3 * (n + 1)) * A373403 (A311787 n).toNat

end

end A387790.P10575417275199463151

/-!
# A387793: a(n) = Sum_{k=1..floor(n/2)} A389524(n, n - 2*k + 1).

The programs for A387793, there is no canonical definition to state claims against.
-/

/-! ## A387793.P17010767811311542303

`∑{#}[floor((n+1)/2)-1, A389524(C(n+1, 2)+n+1-2*(#+1)+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A387793.P17010767811311542303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A389524 ((Nat.choose (n + 1) 2 : ℤ) + ((n + 1 : ℤ) - (2 * (k + 1) : ℤ) + 1)).toNat

end

end A387793.P17010767811311542303

/-! ## A387793.P11754083498870515040

`A000005(1+n)-A389573(n+1)`
-/

namespace A387793.P11754083498870515040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (1 + n) - A389573 (n + 1)

end

end A387793.P11754083498870515040

/-! ## A387793.P1391868801602843757

`A048691(n+1)-A055205(n+1)-A389573(n+1)`
-/

namespace A387793.P1391868801602843757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048691 (n + 1) - A055205 (n + 1) - A389573 (n + 1)

end

end A387793.P1391868801602843757

/-! ## A387793.P17159272068993608855

`Δ[∑{#}[n-1, floor(n/(#+1))]]-A389573(n+1)`
-/

namespace A387793.P17159272068993608855
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1).toNat, ⌊(n : ℚ) / (k + 1 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A389573 (n + 1)

end

end A387793.P17159272068993608855

/-! ## A387793.P8035178626603950290

`A001227(A003961(n+1))-A389573(n+1)`
-/

namespace A387793.P8035178626603950290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (A003961 (n + 1)).toNat - A389573 (n + 1)

end

end A387793.P8035178626603950290

/-! ## A387793.P8268672420215781556

`A109974(A000217(n))-A389573(n+1)`
-/

namespace A387793.P8268672420215781556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109974 (A000217 n).toNat - A389573 (n + 1)

end

end A387793.P8268672420215781556

/-! ## A387793.P13408102402884661966

`A001227(A357852(n+1))-A389573(n+1)`
-/

namespace A387793.P13408102402884661966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (A357852 (n + 1)).toNat - A389573 (n + 1)

end

end A387793.P13408102402884661966

/-!
# A387794: Number of fundamentally different graceful labelings of the n-centipede graph.

The programs for A387794, there is no canonical definition to state claims against.
-/

/-! ## A387794.P12294839156264988983

`ceil(A334351(n+1)/4)`
-/

namespace A387794.P12294839156264988983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A334351 (n + 1) : ℚ) / 4⌉

end

end A387794.P12294839156264988983

/-! ## A387794.P3198462425169232536

`A286389(A236913(∑[n]))`
-/

namespace A387794.P3198462425169232536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286389 (A236913 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A387794.P3198462425169232536

/-!
# A387796: Number of fundamentally different graceful labelings of the n-cycle graph.

The programs for A387796, there is no canonical definition to state claims against.
-/

/-! ## A387796.P7884203095375613457

`A333720(n+3)/(4*(n+3))`
-/

namespace A387796.P7884203095375613457
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A333720 (n + 3) : ℚ) / (4 * (n + 3) : ℚ)

end

end A387796.P7884203095375613457

/-! ## A387796.P9150176223330306205

`A035457((∑[n+1]+1)%A128684(2*n+5))`
-/

namespace A387796.P9150176223330306205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 (Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ) (A128684 (2 * n + 5))).toNat

end

end A387796.P9150176223330306205

/-!
# A387798: Number of fundamentally different graceful labelings of the n-gear graph.

The programs for A387798, there is no canonical definition to state claims against.
-/

/-! ## A387798.P773636107602103966

`A337795(n+3)/(4*(n+3))`
-/

namespace A387798.P773636107602103966
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A337795 (n + 3) : ℚ) / (4 * (n + 3) : ℚ)

end

end A387798.P773636107602103966

