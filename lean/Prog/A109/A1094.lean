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
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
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
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A109400: For all k: the first k numbers followed by the first k primes.

The programs for A109400, the canonical program `A109400.P7663417666236851484` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109400 has offset 1).

The definition of A109400 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109400.P7663417666236851484

`A082500(A001650(1+n)-A082375(n))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A109400

/-- `A082500(A001650(1+n)-A082375(n))` -/
def P7663417666236851484.Spec : Prop :=
  ∀ n, P7663417666236851484.a n = A109400 (n + 1)

theorem P7663417666236851484.correct : P7663417666236851484.Spec := by
  intro n
  simp only [A109400, Nat.add_sub_cancel]

end A109400

/-! ## A109400.P12167100215749399184

`A082500(A008619(A053186(4*n+2)))`
-/

namespace A109400.P12167100215749399184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082500 (A008619 (A053186 (4 * n + 2)).toNat).toNat

end

end A109400.P12167100215749399184

namespace A109400

/-- `A082500(A008619(A053186(4*n+2)))` -/
def P12167100215749399184.Spec : Prop :=
  ∀ n, P12167100215749399184.a n = A109400 (n + 1)

end A109400

/-! ## A109400.P9615931987330316610

`Δ[A109402(n)+a(val(n, n+1))]` with `a(0)=0`
-/

namespace A109400.P9615931987330316610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A109402 n + f1 (SequenceMachineLib.valuation n (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109400.P9615931987330316610

namespace A109400

/-- `Δ[A109402(n)+a(val(n, n+1))]` -/
def P9615931987330316610.Spec : Prop :=
  ∀ n, P9615931987330316610.a n = A109400 (n + 1)

end A109400

/-! ## A109400.P11736237184815143016

`Δ[A109402(A028310(n))]+C(2, n+2)`
-/

namespace A109400.P11736237184815143016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109402 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (Nat.choose 2 (n + 2) : ℤ)

end

end A109400.P11736237184815143016

namespace A109400

/-- `Δ[A109402(A028310(n))]+C(2, n+2)` -/
def P11736237184815143016.Spec : Prop :=
  ∀ n, P11736237184815143016.a n = A109400 (n + 1)

end A109400

/-! ## A109400.P15265178621812836823

`A028310(Δ[A109402(A028310(n))])`
-/

namespace A109400.P15265178621812836823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109402 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (f1 (n + 1) - f1 n).toNat

end

end A109400.P15265178621812836823

namespace A109400

/-- `A028310(Δ[A109402(A028310(n))])` -/
def P15265178621812836823.Spec : Prop :=
  ∀ n, P15265178621812836823.a n = A109400 (n + 1)

end A109400

/-! ## A109400.P6740403997871239035

`runs[fp[A109402(n+1)]]`
-/

namespace A109400.P6740403997871239035
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109402 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A109400.P6740403997871239035

namespace A109400

/-- `runs[fp[A109402(n+1)]]` -/
def P6740403997871239035.Spec : Prop :=
  ∀ n, (P6740403997871239035.a n : ℤ) = A109400 (n + 1)

end A109400

/-! ## A109400.P1689334971416466216

`A082500(A167430(n+1))`
-/

namespace A109400.P1689334971416466216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082500 (A167430 (n + 1)).toNat

end

end A109400.P1689334971416466216

namespace A109400

/-- `A082500(A167430(n+1))` -/
def P1689334971416466216.Spec : Prop :=
  ∀ n, P1689334971416466216.a n = A109400 (n + 1)

end A109400

/-!
# A109401: Number of primes in the first n terms of A109400.

The programs for A109401, there is no canonical definition to state claims against.
-/

/-! ## A109401.P12581822684802772245

`∑[A010051(A109400(1+n))]`
-/

namespace A109401.P12581822684802772245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A109400 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109401.P12581822684802772245

/-! ## A109401.P9300349560023417719

`∑[A185206(A004741(1+n))]`
-/

namespace A109401.P9300349560023417719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185206 (A004741 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109401.P9300349560023417719

/-! ## A109401.P7822052926876652055

`∑[A185206(A167430(n+1))]`
-/

namespace A109401.P7822052926876652055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185206 (A167430 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109401.P7822052926876652055

/-! ## A109401.P9952009047175671368

`∑[A185206(A253580(n)+1)]`
-/

namespace A109401.P9952009047175671368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185206 (A253580 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109401.P9952009047175671368

/-! ## A109401.P10130907471386521194

`∑[A267349(xor(2, A253580(n)))]`
-/

namespace A109401.P10130907471386521194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267349 (Int.xor 2 (A253580 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109401.P10130907471386521194

/-! ## A109401.P16738656440367956835

`∑[A064911(A109400(n+1)²)]`
-/

namespace A109401.P16738656440367956835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064911 (A109400 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109401.P16738656440367956835

/-! ## A109401.P9813112249913083787

`∑[A101040(A109400(n+1)²)]`
-/

namespace A109401.P9813112249913083787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101040 (A109400 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109401.P9813112249913083787

/-! ## A109401.P13058369912421105366

`∑[A211487(A109400(n+1)²)]`
-/

namespace A109401.P13058369912421105366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211487 (A109400 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109401.P13058369912421105366

/-! ## A109401.P5064129384473219761

`∑[A302048(A109400(n+1)²)]`
-/

namespace A109401.P5064129384473219761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302048 (A109400 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109401.P5064129384473219761

/-! ## A109401.P2154673946734899165

`∑[A064911(2*A109400(n+1))]`
-/

namespace A109401.P2154673946734899165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064911 (2 * A109400 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109401.P2154673946734899165

/-!
# A109402: Partial sums of A109400.

The programs for A109402, the canonical program `A109402.P13054280916018362708` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109402 has offset 1).

The definition of A109402 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109402.P13054280916018362708

`∑[A109400(1+n)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A109402

/-- `∑[A109400(1+n)]` -/
def P13054280916018362708.Spec : Prop :=
  ∀ n, P13054280916018362708.a n = A109402 (n + 1)

theorem P13054280916018362708.correct : P13054280916018362708.Spec := by
  intro n
  simp only [A109402, Nat.add_sub_cancel]

end A109402

/-! ## A109402.P3481939362148399771

`A109400(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A109402.P3481939362148399771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A109400 (n + 1) + a (n - 1)

end

end A109402.P3481939362148399771

namespace A109402

/-- `A109400(n+1)+a(n-1)` -/
def P3481939362148399771.Spec : Prop :=
  ∀ n, P3481939362148399771.a n = A109402 (n + 1)

end A109402

/-! ## A109402.P7656127154124833271

`∑[A082500(A001650(1+n)-A082375(n))]`
-/

namespace A109402.P7656127154124833271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082500 (A001650 (1 + n) - A082375 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109402.P7656127154124833271

namespace A109402

/-- `∑[A082500(A001650(1+n)-A082375(n))]` -/
def P7656127154124833271.Spec : Prop :=
  ∀ n, P7656127154124833271.a n = A109402 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7656127154124833271.correct : P7656127154124833271.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109402] [A109402.P7656127154124833271.f1, A109402.P7656127154124833271.a, A109402.P13054280916018362708.f1, A109402.P13054280916018362708.a] [A001650, A001650.P4146515097473183330.a, A082375, A082375.P11690082017939293058.a, A082500, A082500.P772488791767380489.a, A109400, A109400.P7663417666236851484.a, A122197, A122197.P4223396972267691169.a, A199474, A199474.P17289938978720021697.a, A230850, A230850.P10627389898103224064.f1, A230850.P10627389898103224064.a, A054541, A054541.P347795157194570387.a, A046930, A046930.P12832360869812236294.f1, A046930.P12832360869812236294.a]

end A109402

/-! ## A109402.P5313046056665663545

`∑[A082500(A167430(n+1))]`
-/

namespace A109402.P5313046056665663545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082500 (A167430 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109402.P5313046056665663545

namespace A109402

/-- `∑[A082500(A167430(n+1))]` -/
def P5313046056665663545.Spec : Prop :=
  ∀ n, P5313046056665663545.a n = A109402 (n + 1)

end A109402

/-!
# A109403: Examine the sequence of all (even or odd) semiprimes, A001358, and record the averages of any pair of successive terms of the same parity.

The programs for A109403, there is no canonical definition to state claims against.
-/

/-! ## A109403.P11549712558309703942

`record[A273943(A118717(A328399(n)))]`
-/

namespace A109403.P11549712558309703942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A118717 (A328399 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109403.P11549712558309703942

/-! ## A109403.P13196717405103798421

`record[A273943(A118717(A006165(n+1)))]`
-/

namespace A109403.P13196717405103798421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A118717 (A006165 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109403.P13196717405103798421

/-! ## A109403.P10331219371842638841

`record[A273943(A118717(A266977(n)))]`
-/

namespace A109403.P10331219371842638841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A118717 (A266977 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109403.P10331219371842638841

/-! ## A109403.P5187754184173793099

`record[A273943(A118717(A032742(n+1)))]`
-/

namespace A109403.P5187754184173793099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A118717 (A032742 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109403.P5187754184173793099

/-! ## A109403.P11871127436738127024

`record[A273943(A118717(A203814(n)))]`
-/

namespace A109403.P11871127436738127024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A118717 (A203814 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109403.P11871127436738127024

/-! ## A109403.P6428713992216635324

`record[A273943(A118717(A100922(n)))]`
-/

namespace A109403.P6428713992216635324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A118717 (A100922 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109403.P6428713992216635324

/-! ## A109403.P2303372887748095714

`record[A078898(A118717(n+1))]`
-/

namespace A109403.P2303372887748095714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A118717 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109403.P2303372887748095714

/-! ## A109403.P3512632203450558863

`record[A260437(A118717(A008619(n)))]`
-/

namespace A109403.P3512632203450558863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260437 (A118717 (A008619 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109403.P3512632203450558863

/-! ## A109403.P17364405125578309274

`A004526(record[A038608(A118717(n+1))])`
-/

namespace A109403.P17364405125578309274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038608 (A118717 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A109403.P17364405125578309274

/-! ## A109403.P11908751750278408388

`A110654(record[A038608(A118717(n+1))])`
-/

namespace A109403.P11908751750278408388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038608 (A118717 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A109403.P11908751750278408388

/-!
# A109404: Numbers n such that sum of n-th and (n+1)-st semiprimes is a prime.

The programs for A109404, there is no canonical definition to state claims against.
-/

/-! ## A109404.P769407193793616393

`A058933(A272308(1+n))`
-/

namespace A109404.P769407193793616393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A272308 (1 + n)).toNat

end

end A109404.P769407193793616393

/-! ## A109404.P1429421451773155603

`A072000(A272308(n+1))`
-/

namespace A109404.P1429421451773155603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072000 (A272308 (n + 1)).toNat

end

end A109404.P1429421451773155603

/-! ## A109404.P6202081281599172985

`∑{d}[A272308(n+1), A174956(#)]`
-/

namespace A109404.P6202081281599172985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272308 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A174956 d

end

end A109404.P6202081281599172985

/-! ## A109404.P14029569488435179763

`eq[1, A001222(A118717(n+1))]+1`
-/

namespace A109404.P14029569488435179763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A118717 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A109404.P14029569488435179763

/-! ## A109404.P9771071305293842167

`record[(n+3)%A014963(A118717(n+3))]`
-/

namespace A109404.P9771071305293842167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 3 : ℤ) (A014963 (A118717 (n + 3)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109404.P9771071305293842167

/-!
# A109405: a(2) = 36; for n >= 3, a(n) = 2^a(n-1) mod 10^n.

The programs for A109405, there is no canonical definition to state claims against.
-/

/-! ## A109405.P6117640503649604867

`A113627(2+n)`
-/

namespace A109405.P6117640503649604867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113627 (2 + n)

end

end A109405.P6117640503649604867

/-! ## A109405.P8878799372110874644

`A206636(2+n)`
-/

namespace A109405.P8878799372110874644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206636 (2 + n)

end

end A109405.P8878799372110874644

/-! ## A109405.P1895338377297312041

`A064541(n+1)%A011557(n+2)`
-/

namespace A109405.P1895338377297312041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A064541 (n + 1)) (A011557 (n + 2))

end

end A109405.P1895338377297312041

/-! ## A109405.P14891088078191550216

`∏{e}[A020707(n), A113627(#)]`
-/

namespace A109405.P14891088078191550216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020707 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A113627 (Nat.factorization (f1 n).natAbs p)

end

end A109405.P14891088078191550216

/-! ## A109405.P13151040438255533811

`A064541(∑[A070092(n+1)^A120043(n)])`
-/

namespace A109405.P13151040438255533811
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070092 (n + 1) : ℚ) ^ (A120043 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064541 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A109405.P13151040438255533811

/-!
# A109407: In decimal expansion of Pi, positions of ends of minimal sublists each containing all decimal digits at least once.

The programs for A109407, there is no canonical definition to state claims against.
-/

/-! ## A109407.P6487690206774816102

`∑[A104781(1+n)]`
-/

namespace A109407.P6487690206774816102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104781 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109407.P6487690206774816102

/-!
# A109408: Cubes whose digits sum to a prime.

The programs for A109408, there is no canonical definition to state claims against.
-/

/-! ## A109408.P12833896024941102759

`A076204(n+1)^3`
-/

namespace A109408.P12833896024941102759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076204 (n + 1) ^ 3

end

end A109408.P12833896024941102759

/-! ## A109408.P14733420857846153262

`A000578(A076204(1+n))`
-/

namespace A109408.P14733420857846153262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A076204 (1 + n)).toNat

end

end A109408.P14733420857846153262

/-! ## A109408.P8927891039515846582

`eq[0, A007920(A004164(n))]^3`
-/

namespace A109408.P8927891039515846582
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (A004164 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 3

end

end A109408.P8927891039515846582

/-! ## A109408.P17847139953779858617

`eq[2, A074206(A004164(n)²)]^3`
-/

namespace A109408.P17847139953779858617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 (A004164 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 3

end

end A109408.P17847139953779858617

/-! ## A109408.P3607910285223612541

`eq[A000007(n), A072480(A004164(n))]^3`
-/

namespace A109408.P3607910285223612541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072480 (A004164 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n ^ 3

end

end A109408.P3607910285223612541

/-!
# A109409: Coefficients of polynomials triangular sequence produced by removing primes from the odd numbers in A028338.

The programs for A109409, there is no canonical definition to state claims against.
-/

/-! ## A109409.P5270128640566471132

`A153152(and(A147491(n+1), A167666(n)))`
-/

namespace A109409.P5270128640566471132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (Int.land (A147491 (n + 1)) (A167666 n)).toNat

end

end A109409.P5270128640566471132

/-!
# A109410: Prime numbers p such that p = digit sum of cubes in A109408.

The programs for A109410, there is no canonical definition to state claims against.
-/

/-! ## A109410.P5618239256509168144

`p?[A004164(n)]`
-/

namespace A109410.P5618239256509168144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004164 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109410.P5618239256509168144

/-! ## A109410.P339729362136707217

`∑{digits}[A109408(n+1), #]`
-/

namespace A109410.P339729362136707217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109408 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A109410.P339729362136707217

/-! ## A109410.P597563957524500130

`p?[∑{digits}[A118719(n+1), #]]`
-/

namespace A109410.P597563957524500130
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118719 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A109410.P597563957524500130

/-! ## A109410.P16394483711265694763

`∑{digits}[A076204(n+1)^3, #]`
-/

namespace A109410.P16394483711265694763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076204 (n + 1) ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A109410.P16394483711265694763

/-! ## A109410.P16483069116288429509

`p?[A123135(n+1)%(n+1)²]`
-/

namespace A109410.P16483069116288429509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A123135 (n + 1)) ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109410.P16483069116288429509

/-! ## A109410.P12323264954910841427

`A004164(A076204(n+1))`
-/

namespace A109410.P12323264954910841427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004164 (A076204 (n + 1)).toNat

end

end A109410.P12323264954910841427

/-! ## A109410.P14697021517465986911

`filter[A004164(n), A257000(#)]`
-/

namespace A109410.P14697021517465986911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004164 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A257000 (f1 j).toNat = 1) n)

end

end A109410.P14697021517465986911

/-! ## A109410.P8396498648902650938

`filter[A004164(n+1), A010051(#)]`
-/

namespace A109410.P8396498648902650938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004164 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A109410.P8396498648902650938

/-! ## A109410.P13642966483648098997

`filter[A004164(n+1), A122257(#)]`
-/

namespace A109410.P13642966483648098997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004164 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A122257 (f1 j).toNat = 1) n)

end

end A109410.P13642966483648098997

/-! ## A109410.P6974991846820057920

`filter[A004164(n+1), A171387(#)]`
-/

namespace A109410.P6974991846820057920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004164 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A171387 (f1 j).toNat = 1) n)

end

end A109410.P6974991846820057920

/-!
# A109411: Partition the sequence of positive integers into minimal groups so that sum of terms in each group is a semiprime; sequence gives sizes of the groups.

The programs for A109411, there is no canonical definition to state claims against.
-/

/-! ## A109411.P5069823914400183715

`Δ[A109824(a(n-1))+a(n-1)]` with `a(0)=1`
-/

namespace A109411.P5069823914400183715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A109824 (f1 (n - 1)).toNat + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109411.P5069823914400183715

/-! ## A109411.P15350769601409978302

`A109824(A109825(1+n))`
-/

namespace A109411.P15350769601409978302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109824 (A109825 (1 + n)).toNat

end

end A109411.P15350769601409978302

/-! ## A109411.P8904097718141360719

`Δ[A109825(1+n)]`
-/

namespace A109411.P8904097718141360719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109825 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109411.P8904097718141360719

/-! ## A109411.P9048127411009503064

`A109825(n+2)-A109825(n+1)`
-/

namespace A109411.P9048127411009503064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109825 (n + 2) - A109825 (n + 1)

end

end A109411.P9048127411009503064

/-! ## A109411.P12546429767363056386

`runs[fp[A109826(n+1)]]`
-/

namespace A109411.P12546429767363056386
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109826 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A109411.P12546429767363056386

/-!
# A109412: Semiprimes = one-term groups in the partition of the sequence of natural numbers A109411.

The programs for A109412, there is no canonical definition to state claims against.
-/

/-! ## A109412.P4331540464650913004

`A133837(eq[1, A109411(1+n)]+1)`
-/

namespace A109412.P4331540464650913004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109411 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133837 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A109412.P4331540464650913004

/-! ## A109412.P5307405228763404313

`record[root(A133837(n+2), A109411(n+2))]`
-/

namespace A109412.P5307405228763404313
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A133837 (n + 2) : ℝ) ^ (1 / (A109411 (n + 2) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109412.P5307405228763404313

/-! ## A109412.P6443702191511823677

`∩[A001358(n+1), A109411(n)+a(n-1)]` with `a(0)=1`
-/

namespace A109412.P6443702191511823677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A109411 n + f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109412.P6443702191511823677

/-! ## A109412.P3099286115748635922

`filter[A109825(n+1), A064911(#)]`
-/

namespace A109412.P3099286115748635922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109825 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A109412.P3099286115748635922

/-! ## A109412.P10268633057029027751

`∩[A001358(n+1), A109825(n+1)]`
-/

namespace A109412.P10268633057029027751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109412.P10268633057029027751

/-!
# A109413: a(n) equals the (n*(n+1)/2)-th partial sum of the self-convolution of A010054, which has the g.f.: Sum_{n>=0} x^(n*(n+1)/2).

The programs for A109413, there is no canonical definition to state claims against.
-/

/-! ## A109413.P11375299106387682456

`A199015(∑[n])`
-/

namespace A109413.P11375299106387682456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199015 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A109413.P11375299106387682456

/-! ## A109413.P10618737116376313589

`A057656(∑[n])/2`
-/

namespace A109413.P10618737116376313589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057656 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 2

end

end A109413.P10618737116376313589

/-! ## A109413.P13810823471336357372

`A052115(comp[2*(n+1)]-n)+Δ[n²]`
-/

namespace A109413.P13810823471336357372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052115 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n - n) + ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A109413.P13810823471336357372

/-! ## A109413.P12857320684771398797

`A014682(A057656(∑[n]))`
-/

namespace A109413.P12857320684771398797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A057656 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A109413.P12857320684771398797

/-! ## A109413.P17768900463613451410

`n+1+A052115(A259361(n²))+n`
-/

namespace A109413.P17768900463613451410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + (A052115 (A259361 (n ^ 2)).toNat + (n : ℤ))

end

end A109413.P17768900463613451410

/-! ## A109413.P5528583780143605682

`2*n+A052115(A004273(n)-n)+1`
-/

namespace A109413.P5528583780143605682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) + (A052115 (A004273 n - (n : ℤ)).toNat + 1)

end

end A109413.P5528583780143605682

/-! ## A109413.P119325247474886425

`A052115(A259361(n²))+A005843(n)+1`
-/

namespace A109413.P119325247474886425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052115 (A259361 (n ^ 2)).toNat + A005843 n + 1

end

end A109413.P119325247474886425

/-! ## A109413.P16883875576664023430

`A317439(n+1)+A052115(A259361(n²))`
-/

namespace A109413.P16883875576664023430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317439 (n + 1) + A052115 (A259361 (n ^ 2)).toNat

end

end A109413.P16883875576664023430

/-! ## A109413.P7511206058771372938

`A133310(3*n)+A052115(A004273(n)-n)`
-/

namespace A109413.P7511206058771372938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133310 (3 * n) + A052115 (A004273 n - (n : ℤ)).toNat

end

end A109413.P7511206058771372938

/-! ## A109413.P1776453009993442732

`A000005(A001844(n))+A053415(A317107(n+1))/4`
-/

namespace A109413.P1776453009993442732
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (A001844 n).toNat : ℚ) + (A053415 (A317107 (n + 1)).toNat : ℚ) / 4

end

end A109413.P1776453009993442732

/-!
# A109414: a(n) equals the (n*(n+1)/2)-th partial sum of the self-convolution cube of A010054, which has the g.f.: Sum_{k>=0} x^(k*(k+1)/2).

The programs for A109414, there is no canonical definition to state claims against.
-/

/-! ## A109414.P18058695076278002396

`A038835(∑[n])`
-/

namespace A109414.P18058695076278002396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038835 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A109414.P18058695076278002396

/-! ## A109414.P16878736398701461020

`A121055(∑[n])/2`
-/

namespace A109414.P16878736398701461020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A121055 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 2

end

end A109414.P16878736398701461020

/-! ## A109414.P7231227029529070366

`A121054(∑[n])/4`
-/

namespace A109414.P7231227029529070366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A121054 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 4

end

end A109414.P7231227029529070366

/-! ## A109414.P16143280793640888544

`∑{#}[C(n+1, 2), A008443(#)]`
-/

namespace A109414.P16143280793640888544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A008443 k

end

end A109414.P16143280793640888544

/-! ## A109414.P10329667696527766197

`A014682(A121055(∑[n]))`
-/

namespace A109414.P10329667696527766197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A121055 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A109414.P10329667696527766197

/-!
# A109415: a(n) equals the (n*(n+1)/2)-th partial sum of the self-convolution 4th power of A010054, which has the g.f.: Sum_{k>=0} x^(k*(k+1)/2).

The programs for A109415, there is no canonical definition to state claims against.
-/

/-! ## A109415.P15696068366041156724

`A326123(1+∑[n])`
-/

namespace A109415.P15696068366041156724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326123 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A109415.P15696068366041156724

/-! ## A109415.P10500840763925435542

`∑{#}[∑[n], A008438(#)]`
-/

namespace A109415.P10500840763925435542
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A008438 k

end

end A109415.P10500840763925435542

/-! ## A109415.P4012375570375190869

`record[A326123(A056536(n+1))]`
-/

namespace A109415.P4012375570375190869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326123 (A056536 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109415.P4012375570375190869

/-! ## A109415.P1445440809529943900

`record[A010054(n)*A326123(n+1)]`
-/

namespace A109415.P1445440809529943900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A326123 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109415.P1445440809529943900

/-! ## A109415.P8348691190714945651

`A372613(A078370(n))`
-/

namespace A109415.P8348691190714945651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372613 (A078370 n).toNat

end

end A109415.P8348691190714945651

/-!
# A109416: Triangle read by row where n-th row contains the least n primes of form 4k+1 if n is odd and of form 4k+3 if n is even such that sequence is always increasing.

The programs for A109416, there is no canonical definition to state claims against.
-/

/-! ## A109416.P16606687450362339742

`p?[comp[A109418(n+1)]]`
-/

namespace A109416.P16606687450362339742
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109418 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A109416.P16606687450362339742

/-! ## A109416.P16643976372212047185

`p?[A097218(A007494(n+1))]`
-/

namespace A109416.P16643976372212047185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097218 (A007494 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109416.P16643976372212047185

/-! ## A109416.P4238044935427238065

`p?[A097218(A267528(n+2))]`
-/

namespace A109416.P4238044935427238065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097218 (A267528 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109416.P4238044935427238065

/-! ## A109416.P1703282139440441865

`p?[A010176(n)*A097218(n+1)]`
-/

namespace A109416.P1703282139440441865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010176 n * A097218 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109416.P1703282139440441865

/-! ## A109416.P8075399163718881921

`p?[A011655(n)*A097218(n+1)]`
-/

namespace A109416.P8075399163718881921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 n * A097218 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109416.P8075399163718881921

/-!
# A109417: Primes not in A108702.

The programs for A109417, there is no canonical definition to state claims against.
-/

/-! ## A109417.P11881087401991791258

`p?[A004276(n)-A196776(n+1)]`
-/

namespace A109417.P11881087401991791258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004276 n - A196776 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109417.P11881087401991791258

/-! ## A109417.P12354565180394080835

`p?[A000037(n+1)^C(3, n%4)]`
-/

namespace A109417.P12354565180394080835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (n + 1) ^ Nat.choose 3 (n % 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109417.P12354565180394080835

/-! ## A109417.P701060257792196037

`p?[∑[A028310(A277581(3*n+2))]]`
-/

namespace A109417.P701060257792196037
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A277581 (3 * n + 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109417.P701060257792196037

/-! ## A109417.P621833084361610022

`p?[∑[A138033(A098180(3*n+4))]]`
-/

namespace A109417.P621833084361610022
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138033 (A098180 (3 * n + 4)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109417.P621833084361610022

/-!
# A109418: Primes not in A109416.

The programs for A109418, there is no canonical definition to state claims against.
-/

/-! ## A109418.P5311752183868488279

`A087572(∪[A215388(n+1), A215391(n+1)])`
-/

namespace A109418.P5311752183868488279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215388 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215391 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087572 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n)

end

end A109418.P5311752183868488279

/-!
# A109419: Primes in both A108702 and A109416.

The programs for A109419, there is no canonical definition to state claims against.
-/

/-! ## A109419.P62386040478364424

`∩[A108702(n+1), A109416(n+1)]`
-/

namespace A109419.P62386040478364424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108702 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109416 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109419.P62386040478364424

/-! ## A109419.P4708377710941834232

`∩[A177078(n+1), A363513(n+1)]`
-/

namespace A109419.P4708377710941834232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177078 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109419.P4708377710941834232

/-! ## A109419.P5653509757615758539

`∩[A302568(n+1), A363513(n+1)]`
-/

namespace A109419.P5653509757615758539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302568 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109419.P5653509757615758539

/-!
# A109420: Primes in neither A108702 nor A109416.

The programs for A109420, there is no canonical definition to state claims against.
-/

/-! ## A109420.P12521113705673295217

`∩[A109417(n+1), A109418(n+1)]`
-/

namespace A109420.P12521113705673295217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109417 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109418 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109420.P12521113705673295217

/-!
# A109421: Numbers n such that tau(n)/bigomega(n) is an integer [tau(n)=number of divisors of n; bigomega(n)=number of prime divisors of n, counted with multiplicities].

The programs for A109421, there is no canonical definition to state claims against.
-/

/-! ## A109421.P15489363776985448646

`eq[0, A068432(A294018(n+1)+2)]+1`
-/

namespace A109421.P15489363776985448646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068432 (A294018 (n + 1) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A109421.P15489363776985448646

/-! ## A109421.P17056946011569181358

`eq[A008480(n+1), A061395(A122111(n+1))]+1`
-/

namespace A109421.P17056946011569181358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A122111 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A109421.P17056946011569181358

/-! ## A109421.P5492861381424503068

`or(A160351(A022167(n)), A341646(n+1))`
-/

namespace A109421.P5492861381424503068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A160351 (A022167 n).toNat) (A341646 (n + 1))

end

end A109421.P5492861381424503068

/-! ## A109421.P5000421109217562764

`eq[A002448(n), A014147(A178953(n+1)²)]`
-/

namespace A109421.P5000421109217562764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002448 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014147 (A178953 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A109421.P5000421109217562764

/-!
# A109422: Numbers n such that tau(n)/bigomega(n) is not an integer [tau(n) =number of divisors of n; bigomega(n)=number of prime divisors of n, counted with multiplicities].

The programs for A109422, there is no canonical definition to state claims against.
-/

/-! ## A109422.P9864073049404496919

`comp[A109421(1+n)-2]+2`
-/

namespace A109422.P9864073049404496919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109421 (1 + n) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A109422.P9864073049404496919

/-! ## A109422.P14060467832804557192

`filter[A328957(n+1), A066247(#)]`
-/

namespace A109422.P14060467832804557192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328957 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A109422.P14060467832804557192

/-! ## A109422.P3276810139373293554

`filter[A328957(2+n), A005171(#)]`
-/

namespace A109422.P3276810139373293554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328957 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A109422.P3276810139373293554

/-! ## A109422.P12170543179995955948

`∩[A002808(n+1), A328957(n+1)]`
-/

namespace A109422.P12170543179995955948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328957 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109422.P12170543179995955948

/-! ## A109422.P12913503603049476029

`∩[A259241(n+1), A328957(n+1)]`
-/

namespace A109422.P12913503603049476029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259241 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328957 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109422.P12913503603049476029

/-! ## A109422.P8433501978213683334

`∩[A328957(n+1), A379271(n+1)]`
-/

namespace A109422.P8433501978213683334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328957 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379271 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109422.P8433501978213683334

/-! ## A109422.P15825630682064370076

`∪[A109426(n+1), A348121(n+1)]`
-/

namespace A109422.P15825630682064370076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109426 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348121 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A109422.P15825630682064370076

/-!
# A109423: Numbers n such that sigma(n)/bigomega(n) is an integer [sigma(n) = sum of divisors of n; bigomega(n) = number of prime divisors of n, counted with multiplicity].

The programs for A109423, there is no canonical definition to state claims against.
-/

/-! ## A109423.P4905470108785568959

`eq[char[A109424(n+1)], A000122(n)]`
-/

namespace A109423.P4905470108785568959
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109424 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A109423.P4905470108785568959

/-! ## A109423.P11690923832337931285

`lt[A285384(n+1), A228531(A293204(n))]`
-/

namespace A109423.P11690923832337931285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285384 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228531 (A293204 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A109423.P11690923832337931285

/-!
# A109424: Numbers n such that sigma(n)/bigomega(n) is not an integer [sigma(n) = sum of divisors of n; bigomega(n) = number of prime divisors of n, counted with multiplicity].

The programs for A109424, there is no canonical definition to state claims against.
-/

/-! ## A109424.P8897959647380914880

`A013929(lt[A089457(n+1), A354823(2*(n+2))])`
-/

namespace A109424.P8897959647380914880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089457 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354823 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A109424.P8897959647380914880

/-! ## A109424.P7475019678559304601

`A013929(lt[A001399(n), A004488(n)])`
-/

namespace A109424.P7475019678559304601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004488 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A109424.P7475019678559304601

/-! ## A109424.P1687552069543507947

`A013929(lt[1, A338149(2*(n+1))])`
-/

namespace A109424.P1687552069543507947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338149 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A109424.P1687552069543507947

/-!
# A109425: Numbers k such that tau(k)/omega(k) is an integer, where tau(k) = number of divisors of k and omega(k) = number of distinct prime factors of k.

The programs for A109425, there is no canonical definition to state claims against.
-/

/-! ## A109425.P9887453131853716596

`lt[A199238(A295557(1+n)+4), 1]+1`
-/

namespace A109425.P9887453131853716596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199238 (A295557 (1 + n) + 4).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A109425.P9887453131853716596

/-! ## A109425.P3260930572855939731

`lt[A001122(A001359(2*(n+1)))^(A351944(n+1)-2), n]+1`
-/

namespace A109425.P3260930572855939731
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001122 (A001359 (2 * (n + 1))).toNat : ℚ) ^ (A351944 (n + 1) - 2 : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n + 1

end

end A109425.P3260930572855939731

/-! ## A109425.P15507663988230647514

`lt[A093599(n²+1)^(A351944(n+1)-2), n]+1`
-/

namespace A109425.P15507663988230647514
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093599 (n ^ 2 + 1) : ℚ) ^ (A351944 (n + 1) - 2 : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n + 1

end

end A109425.P15507663988230647514

/-! ## A109425.P2271626952151532219

`lt[A135739(n²+1)^(A351944(n+1)-2), n]+1`
-/

namespace A109425.P2271626952151532219
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135739 (n ^ 2 + 1) : ℚ) ^ (A351944 (n + 1) - 2 : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n + 1

end

end A109425.P2271626952151532219

/-! ## A109425.P13704401939863592985

`lt[A294650((n+1)²)^(A351944(n+1)-2), n]+1`
-/

namespace A109425.P13704401939863592985
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A294650 ((n + 1) ^ 2) : ℚ) ^ (A351944 (n + 1) - 2 : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n + 1

end

end A109425.P13704401939863592985

/-! ## A109425.P16474501003482455405

`lt[A330575(n²+1)^(A351944(n+1)-2), n]+1`
-/

namespace A109425.P16474501003482455405
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330575 (n ^ 2 + 1) : ℚ) ^ (A351944 (n + 1) - 2 : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n + 1

end

end A109425.P16474501003482455405

/-! ## A109425.P2306904246152211189

`lt[A266188((n+3)²+1)^(A351944(n+1)-2), n]+1`
-/

namespace A109425.P2306904246152211189
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266188 ((n + 3) ^ 2 + 1) : ℚ) ^ (A351944 (n + 1) - 2 : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n + 1

end

end A109425.P2306904246152211189

/-! ## A109425.P10690180130744978674

`eq[1, and(1, A304118(n+1))]+1`
-/

namespace A109425.P10690180130744978674
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A304118 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A109425.P10690180130744978674

/-!
# A109426: Numbers n such that tau(n)/omega(n) is not an integer [tau(n) =number of divisors of n; omega(n)=number of distinct prime factors of n].

The programs for A109426, there is no canonical definition to state claims against.
-/

/-! ## A109426.P14411654879417094763

`∩[A109422(n+1), comp[A109425(n+1)]]`
-/

namespace A109426.P14411654879417094763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109422 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109425 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A109426.P14411654879417094763

/-! ## A109426.P1128876650727976251

`∩[A240938(n+1), A325261(n+1)]`
-/

namespace A109426.P1128876650727976251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240938 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325261 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109426.P1128876650727976251

/-! ## A109426.P7909473370480186397

`∩[A325261(n+1), A351295(n+5)]`
-/

namespace A109426.P7909473370480186397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325261 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351295 (n + 5)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109426.P7909473370480186397

/-! ## A109426.P17201404103262636120

`∩[A120497(n+1), A350353(n+1)]`
-/

namespace A109426.P17201404103262636120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120497 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350353 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109426.P17201404103262636120

/-! ## A109426.P12813456609683653634

`∩[A120497(n+1), A357874(n+1)]`
-/

namespace A109426.P12813456609683653634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120497 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357874 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109426.P12813456609683653634

/-!
# A109427: Numbers n such that sigma(n)/omega(n) is an integer [sigma(n) = sum of divisors of n; omega(n) = number of distinct prime factors of n].

The programs for A109427, there is no canonical definition to state claims against.
-/

/-! ## A109427.P9980912887266257645

`comp[A109428(n+1)-2]+2`
-/

namespace A109427.P9980912887266257645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109428 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A109427.P9980912887266257645

/-! ## A109427.P13861615162856672232

`comp[eq[A226607(n+1), A346094(n+1)]]`
-/

namespace A109427.P13861615162856672232
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226607 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346094 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A109427.P13861615162856672232

/-! ## A109427.P654764902711714877

`comp[A143536(1+n)*A304223(n)]`
-/

namespace A109427.P654764902711714877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143536 (1 + n) * A304223 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A109427.P654764902711714877

/-! ## A109427.P3238152943042437268

`lt[round(n/(n%2+1/2)), A256263(A151723(n))]`
-/

namespace A109427.P3238152943042437268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / (((n % 2 : ℕ) : ℚ) + (1 : ℚ) / 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256263 (A151723 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A109427.P3238152943042437268

/-!
# A109429: Rearrange terms of A050376 so that a(2^j)=2^(2^j) for j>=0.

The programs for A109429, there is no canonical definition to state claims against.
-/

/-! ## A109429.P5178155663427707319

`A319935(A228539(n))+A228540(n)`
-/

namespace A109429.P5178155663427707319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319935 (A228539 n).toNat + A228540 n

end

end A109429.P5178155663427707319

/-! ## A109429.P17793893962082938412

`A207800(A067576(A209268(A207790(n+2))))`
-/

namespace A109429.P17793893962082938412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207800 (A067576 (A209268 (A207790 (n + 2)).toNat).toNat).toNat

end

end A109429.P17793893962082938412

/-!
# A109431: Binary strings that have 1's where 'evil numbers' occur, 0's elsewhere and every term ends with the n-th evil number index (counting with 0 = first).

The programs for A109431, there is no canonical definition to state claims against.
-/

/-! ## A109431.P13064592060690797135

`A102397(record[A102391(n)])`
-/

namespace A109431.P13064592060690797135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102391 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102397 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A109431.P13064592060690797135

/-!
# A109432: Numbers k that divide A109431(k); or k such that A109431(k) is a Niven number.

The programs for A109432, there is no canonical definition to state claims against.
-/

/-! ## A109432.P6633177406932858445

`A180632(n)+lcm(n+1, A111284(n+1))`
-/

namespace A109432.P6633177406932858445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180632 n + (Int.lcm (n + 1 : ℤ) (A111284 (n + 1)) : ℤ)

end

end A109432.P6633177406932858445

/-! ## A109432.P1491976871737440203

`A360189(A346668(n))+A036289(n)`
-/

namespace A109432.P1491976871737440203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360189 (A346668 n).toNat + A036289 n

end

end A109432.P1491976871737440203

/-!
# A109433: Triangle read by rows: T(n,m) = number of binary numbers n+1 digits long which have m 1's as a substring.

The programs for A109433, there is no canonical definition to state claims against.
-/

/-! ## A109433.P12371569421463244018

`A131996(A050300(n+1))`
-/

namespace A109433.P12371569421463244018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131996 (A050300 (n + 1)).toNat

end

end A109433.P12371569421463244018

/-! ## A109433.P7071088790964427950

`A186743(A110180(n))+A130321(n)`
-/

namespace A109433.P7071088790964427950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186743 (A110180 n).toNat + A130321 n

end

end A109433.P7071088790964427950

/-! ## A109433.P13280283928758048172

`A321728(A008550(n))+A130321(n)`
-/

namespace A109433.P13280283928758048172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321728 (A008550 n).toNat + A130321 n

end

end A109433.P13280283928758048172

/-! ## A109433.P11909107715077743304

`A204330(A047848(n))`
-/

namespace A109433.P11909107715077743304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204330 (A047848 n).toNat

end

end A109433.P11909107715077743304

/-! ## A109433.P10388150705884122513

`A336112(A275431(n+1))`
-/

namespace A109433.P10388150705884122513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336112 (A275431 (n + 1)).toNat

end

end A109433.P10388150705884122513

/-!
# A109435: Triangle read by rows: T(n,m) = number of binary strings of length n, which have m 0's as a substring.

The programs for A109435, there is no canonical definition to state claims against.
-/

/-! ## A109435.P6558521699017279854

`A055248(n)-A056170(A006138(n))`
-/

namespace A109435.P6558521699017279854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055248 n - A056170 (A006138 n).toNat

end

end A109435.P6558521699017279854

/-!
# A109437: a(-1) = a(0) = 0, a(1) = 1; a(n) = 5a(n-1) - 5a(n-2) + a(n-3) + 2*(-1)^(n+1), alternatively a(n) = 3a(n-1) + 3a(n-2) - a(n-3).

The programs for A109437, the canonical program `A109437.P15797397824752011786` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109437 has offset 0).

The definition of A109437 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)+3*a(n-2)-a(n-3)` (program `A109437.P15797397824752011786`, by `A109437.P15797397824752011786.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109437.P4117060960399967538

`ogf(x/(1-3x-3x^2+x^3))`
-/

namespace A109437.P4117060960399967538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -3, -3, 1] n

end

end A109437.P4117060960399967538

namespace A109437

/-- `ogf(x/(1-3x-3x^2+x^3))` -/
def P4117060960399967538.Spec : Prop :=
  ∀ n, P4117060960399967538.a n = A109437 n

/-- Found by the tactic `generating_function`. -/
theorem P4117060960399967538.correct : P4117060960399967538.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A109437, Nat.add_sub_cancel, A109437.P4117060960399967538.a, A109437.P15797397824752011786.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A109437

/-! ## A109437.P15797397824752011786

`3*a(n-1)+3*a(n-2)-a(n-3)` with `a(0)=0, a(1)=1, a(2)=3`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109437

/-- `3*a(n-1)+3*a(n-2)-a(n-3)` -/
def P15797397824752011786.Spec : Prop :=
  ∀ n, P15797397824752011786.a n = A109437 n

theorem P15797397824752011786.correct : P15797397824752011786.Spec := by
  intro n
  simp only [A109437]

end A109437

/-! ## A109437.P5108557473717994817

`5*a(n-1)-5*a(n-2)+a(n-3)+2*(-1)^(n+1)` with `a(0)=0, a(1)=1, a(2)=3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A109437.P5108557473717994817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  5 * a (n - 1) - 5 * a (n - 2) + a (n - 3) + 2 * (-1) ^ (n + 1)

end

end A109437.P5108557473717994817

namespace A109437

/-- `5*a(n-1)-5*a(n-2)+a(n-3)+2*(-1)^(n+1)` -/
def P5108557473717994817.Spec : Prop :=
  ∀ n, P5108557473717994817.a n = A109437 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5108557473717994817.correct : P5108557473717994817.Spec := by
  sequence_tactic Tactics.keepers_merged [A109437] [A109437.P5108557473717994817.a, A109437.P15797397824752011786.a] []

end A109437

/-! ## A109437.P1635913092094417529

`A002530(n)*A002530(n+1)`
-/

namespace A109437.P1635913092094417529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002530 n * A002530 (n + 1)

end

end A109437.P1635913092094417529

namespace A109437

/-- `A002530(n)*A002530(n+1)` -/
def P1635913092094417529.Spec : Prop :=
  ∀ n, P1635913092094417529.a n = A109437 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1635913092094417529.correct : P1635913092094417529.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109437] [A109437.P1635913092094417529.a, A109437.P15797397824752011786.a] [A002530, A002530.P2191391178083288675.a]

end A109437

/-! ## A109437.P13500898528988627962

`((1+sqrt(3))*(2+sqrt(3))^n+(1-sqrt(3))*(2-sqrt(3))^n-2*(-1)^n)/12`
-/

namespace A109437.P13500898528988627962
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 + Real.sqrt (3 : ℝ)) * (2 + Real.sqrt (3 : ℝ)) ^ n + (1 - Real.sqrt (3 : ℝ)) * (2 - Real.sqrt (3 : ℝ)) ^ n - (2 * (-1) ^ n : ℝ)) / 12

end

end A109437.P13500898528988627962

namespace A109437

/-- `((1+sqrt(3))*(2+sqrt(3))^n+(1-sqrt(3))*(2-sqrt(3))^n-2*(-1)^n)/12` -/
def P13500898528988627962.Spec : Prop :=
  ∀ n, P13500898528988627962.a n = (A109437 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P13500898528988627962.correct : P13500898528988627962.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A109437, Nat.add_sub_cancel, A109437.P13500898528988627962.a, A109437.P15797397824752011786.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A109437, Nat.add_sub_cancel, A109437.P13500898528988627962.a, A109437.P15797397824752011786.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A109437

/-! ## A109437.P83598090049468187

`floor((sqrt(3)+2)*a(n-1))+n%2` with `a(0)=0`
-/

namespace A109437.P83598090049468187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(Real.sqrt (3 : ℝ) + 2) * (a (n - 1) : ℝ)⌋ + ((n % 2 : ℕ) : ℤ)

end

end A109437.P83598090049468187

namespace A109437

/-- `floor((sqrt(3)+2)*a(n-1))+n%2` -/
def P83598090049468187.Spec : Prop :=
  ∀ n, P83598090049468187.a n = A109437 n

end A109437

/-! ## A109437.P7311554330783637528

`3*(a(n-1)+a(n-2))-a(n-3)` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A109437.P7311554330783637528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  3 * (a (n - 1) + a (n - 2)) - a (n - 3)

end

end A109437.P7311554330783637528

namespace A109437

/-- `3*(a(n-1)+a(n-2))-a(n-3)` -/
def P7311554330783637528.Spec : Prop :=
  ∀ n, P7311554330783637528.a n = A109437 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7311554330783637528.correct : P7311554330783637528.Spec := by
  intro n
  simp only [A109437, Nat.add_sub_cancel, A109437.P7311554330783637528.a, A109437.P15797397824752011786.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A109437

/-! ## A109437.P16281140179486223278

`(4-a(n-3)/a(n-2))*a(n-1)` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A109437.P16281140179486223278
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  (4 - a (n - 3) / a (n - 2)) * a (n - 1)

end

end A109437.P16281140179486223278

namespace A109437

/-- `(4-a(n-3)/a(n-2))*a(n-1)` -/
def P16281140179486223278.Spec : Prop :=
  ∀ n, P16281140179486223278.a n = (A109437 n : ℚ)

end A109437

/-! ## A109437.P8511554813722031022

`floor(A102871(n)/3)`
-/

namespace A109437.P8511554813722031022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A102871 n : ℚ) / 3⌋

end

end A109437.P8511554813722031022

namespace A109437

/-- `floor(A102871(n)/3)` -/
def P8511554813722031022.Spec : Prop :=
  ∀ n, P8511554813722031022.a n = A109437 n

end A109437

/-! ## A109437.P7921518994614905362

`ceil(A001571(n)/3)`
-/

namespace A109437.P7921518994614905362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A001571 n : ℚ) / 3⌉

end

end A109437.P7921518994614905362

namespace A109437

/-- `ceil(A001571(n)/3)` -/
def P7921518994614905362.Spec : Prop :=
  ∀ n, P7921518994614905362.a n = A109437 n

end A109437

/-! ## A109437.P4569202144743052244

`ceil(A082840(n)/3)`
-/

namespace A109437.P4569202144743052244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A082840 n : ℚ) / 3⌉

end

end A109437.P4569202144743052244

namespace A109437

/-- `ceil(A082840(n)/3)` -/
def P4569202144743052244.Spec : Prop :=
  ∀ n, P4569202144743052244.a n = A109437 n

end A109437

/-! ## A109437.P10998980960975538196

`round(A146983(n)/3)`
-/

namespace A109437.P10998980960975538196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A146983 n : ℚ) / 3)

end

end A109437.P10998980960975538196

namespace A109437

/-- `round(A146983(n)/3)` -/
def P10998980960975538196.Spec : Prop :=
  ∀ n, P10998980960975538196.a n = A109437 n

end A109437

/-! ## A109437.P3744647529483530074

`∑[xor(1, A120892(n))]`
-/

namespace A109437.P3744647529483530074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A120892 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109437.P3744647529483530074

namespace A109437

/-- `∑[xor(1, A120892(n))]` -/
def P3744647529483530074.Spec : Prop :=
  ∀ n, P3744647529483530074.a n = A109437 n

end A109437

/-! ## A109437.P18370521448526016963

`floor(∑[A001075(n)/3])`
-/

namespace A109437.P18370521448526016963
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001075 n : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A109437.P18370521448526016963

namespace A109437

/-- `floor(∑[A001075(n)/3])` -/
def P18370521448526016963.Spec : Prop :=
  ∀ n, P18370521448526016963.a n = A109437 n

end A109437

/-! ## A109437.P13782214788779756430

`A001353(n)-a(n-1)` with `a(0)=0`
-/

namespace A109437.P13782214788779756430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A001353 n - a (n - 1)

end

end A109437.P13782214788779756430

namespace A109437

/-- `A001353(n)-a(n-1)` -/
def P13782214788779756430.Spec : Prop :=
  ∀ n, P13782214788779756430.a n = A109437 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13782214788779756430.correct : P13782214788779756430.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109437] [A109437.P13782214788779756430.a, A109437.P15797397824752011786.a] [A001353, A001353.P13512861713370832559.a]

end A109437

/-! ## A109437.P8405905917366068220

`A002530(2*n)-a(n-1)` with `a(0)=0`
-/

namespace A109437.P8405905917366068220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A002530 (2 * n) - a (n - 1)

end

end A109437.P8405905917366068220

namespace A109437

/-- `A002530(2*n)-a(n-1)` -/
def P8405905917366068220.Spec : Prop :=
  ∀ n, P8405905917366068220.a n = A109437 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8405905917366068220.correct : P8405905917366068220.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109437] [A109437.P8405905917366068220.a, A109437.P15797397824752011786.a] [A002530, A002530.P2191391178083288675.a]

end A109437

/-! ## A109437.P9691233981407041359

`A146983(n)-A217233(n)`
-/

namespace A109437.P9691233981407041359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146983 n - A217233 n

end

end A109437.P9691233981407041359

namespace A109437

/-- `A146983(n)-A217233(n)` -/
def P9691233981407041359.Spec : Prop :=
  ∀ n, P9691233981407041359.a n = A109437 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9691233981407041359.correct : P9691233981407041359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109437] [A109437.P9691233981407041359.a, A109437.P15797397824752011786.a] [A146983, A146983.P12807230258099002896.a, A217233, A217233.P16953981567978296025.a, A002531, A002531.P4762918667796212619.a]

end A109437

/-! ## A109437.P1295567816144213750

`∑[A120893(n)-A120892(n)]`
-/

namespace A109437.P1295567816144213750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120893 n - A120892 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109437.P1295567816144213750

namespace A109437

/-- `∑[A120893(n)-A120892(n)]` -/
def P1295567816144213750.Spec : Prop :=
  ∀ n, P1295567816144213750.a n = A109437 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1295567816144213750.correct : P1295567816144213750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109437] [A109437.P1295567816144213750.f1, A109437.P1295567816144213750.a, A109437.P15797397824752011786.a] [A120892, A120892.P1798597429372691248.a, A120893, A120893.P8515502401461281750.a]

end A109437

/-! ## A109437.P15214905429040808823

`∑[A002530(n)*A048788(n)]`
-/

namespace A109437.P15214905429040808823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002530 n * A048788 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109437.P15214905429040808823

namespace A109437

/-- `∑[A002530(n)*A048788(n)]` -/
def P15214905429040808823.Spec : Prop :=
  ∀ n, P15214905429040808823.a n = A109437 n

end A109437

/-! ## A109437.P5766292350320906337

`A242725(n+1)-A242728(n)`
-/

namespace A109437.P5766292350320906337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242725 (n + 1) - A242728 n

end

end A109437.P5766292350320906337

namespace A109437

/-- `A242725(n+1)-A242728(n)` -/
def P5766292350320906337.Spec : Prop :=
  ∀ n, P5766292350320906337.a n = A109437 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5766292350320906337.correct : P5766292350320906337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109437] [A109437.P5766292350320906337.a, A109437.P15797397824752011786.a] [A242725, A242725.P18321730813122203618.a, A242728, A242728.P12767161275133194092.a]

end A109437

/-!
# A109438: a(n) = 5a(n-1) - 5a(n-2) + a(n-3) + 2*(-1)^(n+1), alternatively a(n) = 3a(n-1) + 3a(n-2) - a(n-3).

The programs for A109438, the canonical program `A109438.P14928782557973526387` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109438 has offset 0).

The definition of A109438 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)+3*a(n-2)-a(n-3)` (program `A109438.P14928782557973526387`, by `A109438.P14928782557973526387.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109438.P14475920557479094896

`ogf((1+2x)/(1-3x-3x^2+x^3))`
-/

namespace A109438.P14475920557479094896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -3, -3, 1] n

end

end A109438.P14475920557479094896

namespace A109438

/-- `ogf((1+2x)/(1-3x-3x^2+x^3))` -/
def P14475920557479094896.Spec : Prop :=
  ∀ n, P14475920557479094896.a n = A109438 n

/-- Found by the tactic `generating_function`. -/
theorem P14475920557479094896.correct : P14475920557479094896.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A109438, Nat.add_sub_cancel, A109438.P14475920557479094896.a, A109438.P14928782557973526387.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A109438

/-! ## A109438.P14928782557973526387

`3*a(n-1)+3*a(n-2)-a(n-3)` with `a(0)=1, a(1)=5, a(2)=18`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109438

/-- `3*a(n-1)+3*a(n-2)-a(n-3)` -/
def P14928782557973526387.Spec : Prop :=
  ∀ n, P14928782557973526387.a n = A109438 n

theorem P14928782557973526387.correct : P14928782557973526387.Spec := by
  intro n
  simp only [A109438]

end A109438

/-! ## A109438.P822724534410848204

`5*a(n-1)-5*a(n-2)+a(n-3)+2*(-1)^(n+1)` with `a(0)=1, a(1)=5, a(2)=18`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A109438.P822724534410848204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 18] fun n a =>
  5 * a (n - 1) - 5 * a (n - 2) + a (n - 3) + 2 * (-1) ^ (n + 1)

end

end A109438.P822724534410848204

namespace A109438

/-- `5*a(n-1)-5*a(n-2)+a(n-3)+2*(-1)^(n+1)` -/
def P822724534410848204.Spec : Prop :=
  ∀ n, P822724534410848204.a n = A109438 n

/-- Found by the tactic `keepers_merged`. -/
theorem P822724534410848204.correct : P822724534410848204.Spec := by
  sequence_tactic Tactics.keepers_merged [A109438] [A109438.P822724534410848204.a, A109438.P14928782557973526387.a] []

end A109438

/-! ## A109438.P10023992083728809404

`Δ[4*a(n-1)-(a(n-2)+n%2)]` with `a(0)=1, a(1)=2`
-/

namespace A109438.P10023992083728809404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  4 * f1 (n - 1) - (f1 (n - 2) + ((n % 2 : ℕ) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109438.P10023992083728809404

namespace A109438

/-- `Δ[4*a(n-1)-(a(n-2)+n%2)]` -/
def P10023992083728809404.Spec : Prop :=
  ∀ n, P10023992083728809404.a n = A109438 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10023992083728809404.correct : P10023992083728809404.Spec := by
  sequence_tactic Tactics.keepers_merged [A109438] [A109438.P10023992083728809404.f1, A109438.P10023992083728809404.a, A109438.P14928782557973526387.a] []

end A109438

/-! ## A109438.P7476062349200909356

`∑[A105968(n)]`
-/

namespace A109438.P7476062349200909356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105968 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109438.P7476062349200909356

namespace A109438

/-- `∑[A105968(n)]` -/
def P7476062349200909356.Spec : Prop :=
  ∀ n, P7476062349200909356.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7476062349200909356.correct : P7476062349200909356.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P7476062349200909356.f1, A109438.P7476062349200909356.a, A109438.P14928782557973526387.a] [A105968, A105968.P8795690534092293502.a]

end A109438

/-! ## A109438.P3330291796557720809

`Δ[A242728(n)]`
-/

namespace A109438.P3330291796557720809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109438.P3330291796557720809

namespace A109438

/-- `Δ[A242728(n)]` -/
def P3330291796557720809.Spec : Prop :=
  ∀ n, P3330291796557720809.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3330291796557720809.correct : P3330291796557720809.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P3330291796557720809.f1, A109438.P3330291796557720809.a, A109438.P14928782557973526387.a] [A242728, A242728.P12767161275133194092.a]

end A109438

/-! ## A109438.P18384568612282440730

`A054491(n)-a(n-1)` with `a(0)=1`
-/

namespace A109438.P18384568612282440730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A054491 n - a (n - 1)

end

end A109438.P18384568612282440730

namespace A109438

/-- `A054491(n)-a(n-1)` -/
def P18384568612282440730.Spec : Prop :=
  ∀ n, P18384568612282440730.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18384568612282440730.correct : P18384568612282440730.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P18384568612282440730.a, A109438.P14928782557973526387.a] [A054491, A054491.P5284808898361570194.a]

end A109438

/-! ## A109438.P7778885283485171784

`A077237(2*n)-a(n-1)` with `a(0)=1`
-/

namespace A109438.P7778885283485171784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A077237 (2 * n) - a (n - 1)

end

end A109438.P7778885283485171784

namespace A109438

/-- `A077237(2*n)-a(n-1)` -/
def P7778885283485171784.Spec : Prop :=
  ∀ n, P7778885283485171784.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7778885283485171784.correct : P7778885283485171784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P7778885283485171784.a, A109438.P14928782557973526387.a] [A077237, A077237.P4194021742550917797.a]

end A109438

/-! ## A109438.P7411374840477309645

`A109437(n)+Δ[A061278(n)]`
-/

namespace A109438.P7411374840477309645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061278 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109437 n + (f1 (n + 1) - f1 n)

end

end A109438.P7411374840477309645

namespace A109438

/-- `A109437(n)+Δ[A061278(n)]` -/
def P7411374840477309645.Spec : Prop :=
  ∀ n, P7411374840477309645.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7411374840477309645.correct : P7411374840477309645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P7411374840477309645.f1, A109438.P7411374840477309645.a, A109438.P14928782557973526387.a] [A061278, A061278.P11758963265108169364.a, A109437, A109437.P15797397824752011786.a]

end A109438

/-! ## A109438.P16934731842938248856

`A109437(n)+A001353(n+1)`
-/

namespace A109438.P16934731842938248856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109437 n + A001353 (n + 1)

end

end A109438.P16934731842938248856

namespace A109438

/-- `A109437(n)+A001353(n+1)` -/
def P16934731842938248856.Spec : Prop :=
  ∀ n, P16934731842938248856.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16934731842938248856.correct : P16934731842938248856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P16934731842938248856.a, A109438.P14928782557973526387.a] [A001353, A001353.P13512861713370832559.a, A109437, A109437.P15797397824752011786.a]

end A109438

/-! ## A109438.P10319733010801412314

`A109437(n)-A106707(n+1)`
-/

namespace A109438.P10319733010801412314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109437 n - A106707 (n + 1)

end

end A109438.P10319733010801412314

namespace A109438

/-- `A109437(n)-A106707(n+1)` -/
def P10319733010801412314.Spec : Prop :=
  ∀ n, P10319733010801412314.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10319733010801412314.correct : P10319733010801412314.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P10319733010801412314.a, A109438.P14928782557973526387.a] [A106707, A106707.P467990136795639028.a, A109437, A109437.P15797397824752011786.a, A001353, A001353.P13512861713370832559.a]

end A109438

/-! ## A109438.P7219461026801037080

`A242728(n+1)-A242728(n)`
-/

namespace A109438.P7219461026801037080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242728 (n + 1) - A242728 n

end

end A109438.P7219461026801037080

namespace A109438

/-- `A242728(n+1)-A242728(n)` -/
def P7219461026801037080.Spec : Prop :=
  ∀ n, P7219461026801037080.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7219461026801037080.correct : P7219461026801037080.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P7219461026801037080.a, A109438.P14928782557973526387.a] [A242728, A242728.P12767161275133194092.a]

end A109438

/-! ## A109438.P4470732268447607162

`A259592(2*n)+A109437(n)`
-/

namespace A109438.P4470732268447607162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259592 (2 * n) + A109437 n

end

end A109438.P4470732268447607162

namespace A109438

/-- `A259592(2*n)+A109437(n)` -/
def P4470732268447607162.Spec : Prop :=
  ∀ n, P4470732268447607162.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4470732268447607162.correct : P4470732268447607162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P4470732268447607162.a, A109438.P14928782557973526387.a] [A109437, A109437.P15797397824752011786.a, A259592, A259592.P966930489864251433.a]

end A109438

/-! ## A109438.P9675382336422767040

`∑[Δ[A052530(n)]-A006253(n)]`
-/

namespace A109438.P9675382336422767040
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052530 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A006253 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109438.P9675382336422767040

namespace A109438

/-- `∑[Δ[A052530(n)]-A006253(n)]` -/
def P9675382336422767040.Spec : Prop :=
  ∀ n, P9675382336422767040.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9675382336422767040.correct : P9675382336422767040.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P9675382336422767040.f2, A109438.P9675382336422767040.f1, A109438.P9675382336422767040.a, A109438.P14928782557973526387.a] [A006253, A006253.P17136310962896981150.a, A052530, A052530.P4486985900610601816.a]

end A109438

/-! ## A109438.P11355671809770213021

`A109437(n)+∑[A001835(n+1)]`
-/

namespace A109438.P11355671809770213021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001835 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109437 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109438.P11355671809770213021

namespace A109438

/-- `A109437(n)+∑[A001835(n+1)]` -/
def P11355671809770213021.Spec : Prop :=
  ∀ n, P11355671809770213021.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11355671809770213021.correct : P11355671809770213021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P11355671809770213021.f1, A109438.P11355671809770213021.a, A109438.P14928782557973526387.a] [A001835, A001835.P17952656133348368422.a, A109437, A109437.P15797397824752011786.a]

end A109438

/-! ## A109438.P17477417930493107304

`∑[A120893(n)+A120892(n+1)]`
-/

namespace A109438.P17477417930493107304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120893 n + A120892 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109438.P17477417930493107304

namespace A109438

/-- `∑[A120893(n)+A120892(n+1)]` -/
def P17477417930493107304.Spec : Prop :=
  ∀ n, P17477417930493107304.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17477417930493107304.correct : P17477417930493107304.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P17477417930493107304.f1, A109438.P17477417930493107304.a, A109438.P14928782557973526387.a] [A120892, A120892.P1798597429372691248.a, A120893, A120893.P8515502401461281750.a]

end A109438

/-! ## A109438.P14544159130784032648

`A052530(n+1)-∑[A006253(n)]`
-/

namespace A109438.P14544159130784032648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006253 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052530 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109438.P14544159130784032648

namespace A109438

/-- `A052530(n+1)-∑[A006253(n)]` -/
def P14544159130784032648.Spec : Prop :=
  ∀ n, P14544159130784032648.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14544159130784032648.correct : P14544159130784032648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P14544159130784032648.f1, A109438.P14544159130784032648.a, A109438.P14928782557973526387.a] [A006253, A006253.P17136310962896981150.a, A052530, A052530.P4486985900610601816.a]

end A109438

/-! ## A109438.P226549501893680596

`∑[A120893(n+1)-A001353(n)]`
-/

namespace A109438.P226549501893680596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120893 (n + 1) - A001353 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109438.P226549501893680596

namespace A109438

/-- `∑[A120893(n+1)-A001353(n)]` -/
def P226549501893680596.Spec : Prop :=
  ∀ n, P226549501893680596.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P226549501893680596.correct : P226549501893680596.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P226549501893680596.f1, A109438.P226549501893680596.a, A109438.P14928782557973526387.a] [A001353, A001353.P13512861713370832559.a, A120893, A120893.P8515502401461281750.a]

end A109438

/-! ## A109438.P9470400905780240149

`A109437(n)+Δ[A101265(n+1)]`
-/

namespace A109438.P9470400905780240149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101265 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109437 n + (f1 (n + 1) - f1 n)

end

end A109438.P9470400905780240149

namespace A109438

/-- `A109437(n)+Δ[A101265(n+1)]` -/
def P9470400905780240149.Spec : Prop :=
  ∀ n, P9470400905780240149.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9470400905780240149.correct : P9470400905780240149.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P9470400905780240149.f1, A109438.P9470400905780240149.a, A109438.P14928782557973526387.a] [A101265, A101265.P10630159839354914086.a, A109437, A109437.P15797397824752011786.a]

end A109438

/-! ## A109438.P5913531431539016871

`∑[A001075(n)+2*A109437(n)]`
-/

namespace A109438.P5913531431539016871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001075 n + 2 * A109437 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109438.P5913531431539016871

namespace A109438

/-- `∑[A001075(n)+2*A109437(n)]` -/
def P5913531431539016871.Spec : Prop :=
  ∀ n, P5913531431539016871.a n = A109438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5913531431539016871.correct : P5913531431539016871.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109438] [A109438.P5913531431539016871.f1, A109438.P5913531431539016871.a, A109438.P14928782557973526387.a] [A001075, A001075.P11337327749206570882.a, A109437, A109437.P15797397824752011786.a]

end A109438

/-!
# A109439: Triangle read by rows, in which row n gives coefficients in expansion of ((1 - x^n)/(1 - x))^3.

The programs for A109439, there is no canonical definition to state claims against.
-/

/-! ## A109439.P9917369018469669976

`∑{e}[A000254(A192095(n+3)), #]`
-/

namespace A109439.P9917369018469669976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000254 (A192095 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A109439.P9917369018469669976

/-! ## A109439.P11889536205294787003

`A385646(2*A174266(n+1))`
-/

namespace A109439.P11889536205294787003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385646 (2 * A174266 (n + 1)).toNat

end

end A109439.P11889536205294787003

/-!
# A109440: Even numbers k such that exactly half of the primes p with p <= k/2 give k-p also a prime.

The programs for A109440, there is no canonical definition to state claims against.
-/

/-! ## A109440.P628438393124012780

`A317440(eq[A094897(n), A352128(n+4)])`
-/

namespace A109440.P628438393124012780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094897 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352128 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317440 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A109440.P628438393124012780

/-! ## A109440.P9633374644505328800

`lt[A289626(A062401(2*n+1)), A290089(3*n+2)]`
-/

namespace A109440.P9633374644505328800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289626 (A062401 (2 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290089 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A109440.P9633374644505328800

/-!
# A109441: Sorted union of the numbers (k + 1)^2 - 1, (2*k + 1)*(2*k + 1 - 1)/2, (2*k)^2, (2*k)*(2*k - 1)/2 for k >= 0, with duplicates removed.

The programs for A109441, there is no canonical definition to state claims against.
-/

/-! ## A109441.P258012255917351020

`eq[A263243(n+2)*A303084(n+1), A263243(n+2)]`
-/

namespace A109441.P258012255917351020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263243 (n + 2) * A303084 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263243 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A109441.P258012255917351020

/-! ## A109441.P10659581450991548188

`lt[A329512(n+1)^A067280(n+1), 10]`
-/

namespace A109441.P10659581450991548188
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329512 (n + 1) : ℚ) ^ (A067280 (n + 1) : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A109441.P10659581450991548188

/-! ## A109441.P6802077335651563321

`eq[A003188(A337632(n+1)), A330885(n)]`
-/

namespace A109441.P6802077335651563321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 (A337632 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330885 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A109441.P6802077335651563321

/-!
# A109442: Cumulative sum of smallest prime power >= n.

The programs for A109442, the canonical program `A109442.P14114175381241493679` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109442 has offset 1).

The definition of A109442 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109442.P5252964818675236549

`∑[A000015(1+n)]`
-/

namespace A109442.P5252964818675236549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109442.P5252964818675236549

namespace A109442

/-- `∑[A000015(1+n)]` -/
def P5252964818675236549.Spec : Prop :=
  ∀ n, P5252964818675236549.a n = A109442 (n + 1)

end A109442

/-! ## A109442.P2023926601577474407

`∑[A378370(1+n)+1+n]`
-/

namespace A109442.P2023926601577474407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378370 (1 + n) + 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109442.P2023926601577474407

namespace A109442

/-- `∑[A378370(1+n)+1+n]` -/
def P2023926601577474407.Spec : Prop :=
  ∀ n, P2023926601577474407.a n = A109442 (n + 1)

end A109442

/-! ## A109442.P3897520982673183890

`∑[A377282(C(2, n)+n)+n]`
-/

namespace A109442.P3897520982673183890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377282 (Nat.choose 2 n + n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109442.P3897520982673183890

namespace A109442

/-- `∑[A377282(C(2, n)+n)+n]` -/
def P3897520982673183890.Spec : Prop :=
  ∀ n, P3897520982673183890.a n = A109442 (n + 1)

end A109442

/-! ## A109442.P13533891187892169536

`A000015(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A109442.P13533891187892169536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000015 (n + 1) + a (n - 1)

end

end A109442.P13533891187892169536

namespace A109442

/-- `A000015(n+1)+a(n-1)` -/
def P13533891187892169536.Spec : Prop :=
  ∀ n, P13533891187892169536.a n = A109442 (n + 1)

end A109442

/-! ## A109442.P281045299556511398

`∑[A377780(n)+a(n-1)]` with `a(0)=1, a(1)=2`
-/

namespace A109442.P281045299556511398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  A377780 n + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109442.P281045299556511398

namespace A109442

/-- `∑[A377780(n)+a(n-1)]` -/
def P281045299556511398.Spec : Prop :=
  ∀ n, P281045299556511398.a n = A109442 (n + 1)

end A109442

/-! ## A109442.P3693632861597682321

`∑[A377282(A028310(n))+n]`
-/

namespace A109442.P3693632861597682321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377282 (A028310 n).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109442.P3693632861597682321

namespace A109442

/-- `∑[A377282(A028310(n))+n]` -/
def P3693632861597682321.Spec : Prop :=
  ∀ n, P3693632861597682321.a n = A109442 (n + 1)

end A109442

/-! ## A109442.P14114175381241493679

`∑[A097106(n+1)+A031218(n+1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A109442

/-- `∑[A097106(n+1)+A031218(n+1)]` -/
def P14114175381241493679.Spec : Prop :=
  ∀ n, P14114175381241493679.a n = A109442 (n + 1)

theorem P14114175381241493679.correct : P14114175381241493679.Spec := by
  intro n
  simp only [A109442, Nat.add_sub_cancel]

end A109442

/-! ## A109442.P4494059638031242259

`∑[A000961(comp[A000961(n+1)+n]-n+1)]`
-/

namespace A109442.P4494059638031242259
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 ((SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109442.P4494059638031242259

namespace A109442

/-- `∑[A000961(comp[A000961(n+1)+n]-n+1)]` -/
def P4494059638031242259.Spec : Prop :=
  ∀ n, P4494059638031242259.a n = A109442 (n + 1)

end A109442

/-! ## A109442.P3069947069251496523

`∑[A028310(A000015(ϕ²-(ϕ-n)))]`
-/

namespace A109442.P3069947069251496523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A000015 (SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 - (Real.goldenRatio - (n : ℝ)))).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109442.P3069947069251496523

namespace A109442

/-- `∑[A028310(A000015(ϕ²-(ϕ-n)))]` -/
def P3069947069251496523.Spec : Prop :=
  ∀ n, P3069947069251496523.a n = A109442 (n + 1)

end A109442

/-! ## A109442.P1618372927295131484

`∑[A304180(A000015(1-(n-2*n)))]`
-/

namespace A109442.P1618372927295131484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304180 (A000015 (1 - ((n : ℤ) - (2 * n : ℤ))).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109442.P1618372927295131484

namespace A109442

/-- `∑[A304180(A000015(1-(n-2*n)))]` -/
def P1618372927295131484.Spec : Prop :=
  ∀ n, P1618372927295131484.a n = A109442 (n + 1)

end A109442

/-! ## A109442.P13750122251466067149

`∑[A188666(A031218(n+1)+n)%∑[n+2]]`
-/

namespace A109442.P13750122251466067149
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A188666 (A031218 (n + 1) + (n : ℤ)).toNat) ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109442.P13750122251466067149

namespace A109442

/-- `∑[A188666(A031218(n+1)+n)%∑[n+2]]` -/
def P13750122251466067149.Spec : Prop :=
  ∀ n, P13750122251466067149.a n = A109442 (n + 1)

end A109442

/-! ## A109442.P8653524170364298319

`A188666(2*n)+a(n-1)` with `a(0)=1`
-/

namespace A109442.P8653524170364298319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A188666 (2 * n) + a (n - 1)

end

end A109442.P8653524170364298319

namespace A109442

/-- `A188666(2*n)+a(n-1)` -/
def P8653524170364298319.Spec : Prop :=
  ∀ n, P8653524170364298319.a n = A109442 (n + 1)

end A109442

/-! ## A109442.P712601735760315268

`∑[A188666(Δ[n²])]`
-/

namespace A109442.P712601735760315268
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188666 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109442.P712601735760315268

namespace A109442

/-- `∑[A188666(Δ[n²])]` -/
def P712601735760315268.Spec : Prop :=
  ∀ n, P712601735760315268.a n = A109442 (n + 1)

end A109442

/-!
# A109443: Cumulative sum of largest prime power <= n.

The programs for A109443, the canonical program `A109443.P93540663197235608` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109443 has offset 1).

The definition of A109443 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109443.P93540663197235608

`∑[A031218(1+n)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A109443

/-- `∑[A031218(1+n)]` -/
def P93540663197235608.Spec : Prop :=
  ∀ n, P93540663197235608.a n = A109443 (n + 1)

theorem P93540663197235608.correct : P93540663197235608.Spec := by
  intro n
  simp only [A109443, Nat.add_sub_cancel]

end A109443

/-! ## A109443.P17850047696241553926

`∑[n+1-A378457(n+1)]`
-/

namespace A109443.P17850047696241553926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A378457 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109443.P17850047696241553926

namespace A109443

/-- `∑[n+1-A378457(n+1)]` -/
def P17850047696241553926.Spec : Prop :=
  ∀ n, P17850047696241553926.a n = A109443 (n + 1)

end A109443

/-! ## A109443.P8857548375381442557

`∑[2-A276781(1+n)+n]`
-/

namespace A109443.P8857548375381442557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A276781 (1 + n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109443.P8857548375381442557

namespace A109443

/-- `∑[2-A276781(1+n)+n]` -/
def P8857548375381442557.Spec : Prop :=
  ∀ n, P8857548375381442557.a n = A109443 (n + 1)

end A109443

/-! ## A109443.P8041059905763304708

`A031218(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A109443.P8041059905763304708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A031218 (n + 1) + a (n - 1)

end

end A109443.P8041059905763304708

namespace A109443

/-- `A031218(n+1)+a(n-1)` -/
def P8041059905763304708.Spec : Prop :=
  ∀ n, P8041059905763304708.a n = A109443 (n + 1)

end A109443

/-! ## A109443.P10819711813064367492

`∑[A000961(A065515(n+1))]`
-/

namespace A109443.P10819711813064367492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (A065515 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109443.P10819711813064367492

namespace A109443

/-- `∑[A000961(A065515(n+1))]` -/
def P10819711813064367492.Spec : Prop :=
  ∀ n, P10819711813064367492.a n = A109443 (n + 1)

end A109443

/-! ## A109443.P8728838167663076928

`∑[A000961(∑[A010055(n+1)])]`
-/

namespace A109443.P8728838167663076928
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010055 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109443.P8728838167663076928

namespace A109443

/-- `∑[A000961(∑[A010055(n+1)])]` -/
def P8728838167663076928.Spec : Prop :=
  ∀ n, P8728838167663076928.a n = A109443 (n + 1)

end A109443

/-! ## A109443.P15760936690361199549

`∑[A000961(∑[A069513(n+1)]+1)]`
-/

namespace A109443.P15760936690361199549
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069513 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (∑ j ∈ Finset.range (n + 1), f2 j + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109443.P15760936690361199549

namespace A109443

/-- `∑[A000961(∑[A069513(n+1)]+1)]` -/
def P15760936690361199549.Spec : Prop :=
  ∀ n, P15760936690361199549.a n = A109443 (n + 1)

end A109443

/-! ## A109443.P14783637925802545570

`∑[A138929(∑[A010055(n+1)])/2]`
-/

namespace A109443.P14783637925802545570
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010055 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A138929 (∑ j ∈ Finset.range (n + 1), f2 j).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109443.P14783637925802545570

namespace A109443

/-- `∑[A138929(∑[A010055(n+1)])/2]` -/
def P14783637925802545570.Spec : Prop :=
  ∀ n, P14783637925802545570.a n = (A109443 (n + 1) : ℚ)

end A109443

/-! ## A109443.P2895832747461119408

`∑[A000015(n+1)-A097106(n+1)]`
-/

namespace A109443.P2895832747461119408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (n + 1) - A097106 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109443.P2895832747461119408

namespace A109443

/-- `∑[A000015(n+1)-A097106(n+1)]` -/
def P2895832747461119408.Spec : Prop :=
  ∀ n, P2895832747461119408.a n = A109443 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2895832747461119408.correct : P2895832747461119408.Spec := by
  sequence_tactic Tactics.window7_closers_references [A109443] [A109443.P2895832747461119408.f1, A109443.P2895832747461119408.a, A109443.P93540663197235608.f1, A109443.P93540663197235608.a] [A000015, A000015.P2530082583010810879.a, A031218, A031218.P11079871404618641815.a, A097106, A097106.P14132093488680178125.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A057820, A057820.P915405789854175386.a, A065515, A065515.P15129427044826637405.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a]

end A109443

/-! ## A109443.P10736436676320156545

`A109442(n+1)-∑[A097106(n+1)]`
-/

namespace A109443.P10736436676320156545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097106 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109442 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109443.P10736436676320156545

namespace A109443

/-- `A109442(n+1)-∑[A097106(n+1)]` -/
def P10736436676320156545.Spec : Prop :=
  ∀ n, P10736436676320156545.a n = A109443 (n + 1)

end A109443

/-! ## A109443.P13060195544346462024

`∑[A000961(∑[A001221(n+1)!%2])]`
-/

namespace A109443.P13060195544346462024
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A001221 (n + 1)).toNat % 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109443.P13060195544346462024

namespace A109443

/-- `∑[A000961(∑[A001221(n+1)!%2])]` -/
def P13060195544346462024.Spec : Prop :=
  ∀ n, P13060195544346462024.a n = A109443 (n + 1)

end A109443

/-! ## A109443.P11384563310072180340

`∑[A238898(n+2)/2]`
-/

namespace A109443.P11384563310072180340
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A238898 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109443.P11384563310072180340

namespace A109443

/-- `∑[A238898(n+2)/2]` -/
def P11384563310072180340.Spec : Prop :=
  ∀ n, P11384563310072180340.a n = (A109443 (n + 1) : ℚ)

end A109443

/-! ## A109443.P10123866441191819983

`∑[A136623(A000015(n+2))]`
-/

namespace A109443.P10123866441191819983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136623 (A000015 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109443.P10123866441191819983

namespace A109443

/-- `∑[A136623(A000015(n+2))]` -/
def P10123866441191819983.Spec : Prop :=
  ∀ n, P10123866441191819983.a n = A109443 (n + 1)

end A109443

/-!
# A109444: Cumulative sum of mosaic numbers (A000026).

The programs for A109444, the canonical program `A109444.P12515294526361965338` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109444 has offset 1).

The definition of A109444 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109444.P12515294526361965338

`∑[∏{p}[n+1, #*val(n+1, #)]]`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109444

/-- `∑[∏{p}[n+1, #*val(n+1, #)]]` -/
def P12515294526361965338.Spec : Prop :=
  ∀ n, (P12515294526361965338.a n : ℤ) = A109444 (n + 1)

theorem P12515294526361965338.correct : P12515294526361965338.Spec := by
  intro n
  simp only [A109444, Nat.add_sub_cancel]

end A109444

/-! ## A109444.P18323187363980499970

`∑[∏{p}[n+1, #]*∏{e}[1+n, #]]`
-/

namespace A109444.P18323187363980499970
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f2 n), p) * (∏ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109444.P18323187363980499970

namespace A109444

/-- `∑[∏{p}[n+1, #]*∏{e}[1+n, #]]` -/
def P18323187363980499970.Spec : Prop :=
  ∀ n, (P18323187363980499970.a n : ℤ) = A109444 (n + 1)

end A109444

/-! ## A109444.P9991674297987393732

`∏{p}[n+1, #*val(n+1, #)]+a(n-1)` with `a(0)=1`
-/

namespace A109444.P9991674297987393732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∏ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p + a (n - 1)

end

end A109444.P9991674297987393732

namespace A109444

/-- `∏{p}[n+1, #*val(n+1, #)]+a(n-1)` -/
def P9991674297987393732.Spec : Prop :=
  ∀ n, (P9991674297987393732.a n : ℤ) = A109444 (n + 1)

end A109444

/-! ## A109444.P15918555603724713155

`a(n-1)+∏{p}[n+1, #]*∏{e}[n+1, #]` with `a(0)=1`
-/

namespace A109444.P15918555603724713155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (∏ p ∈ Nat.primeFactors (f1 n), p) * (∏ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

end

end A109444.P15918555603724713155

namespace A109444

/-- `a(n-1)+∏{p}[n+1, #]*∏{e}[n+1, #]` -/
def P15918555603724713155.Spec : Prop :=
  ∀ n, (P15918555603724713155.a n : ℤ) = A109444 (n + 1)

end A109444

/-! ## A109444.P13041202329752562883

`∑[A000026(1+n)]`
-/

namespace A109444.P13041202329752562883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000026 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109444.P13041202329752562883

namespace A109444

/-- `∑[A000026(1+n)]` -/
def P13041202329752562883.Spec : Prop :=
  ∀ n, P13041202329752562883.a n = A109444 (n + 1)

end A109444

/-! ## A109444.P9912578371313097010

`∑[A361265(n+1)/(n+1)]`
-/

namespace A109444.P9912578371313097010
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A361265 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109444.P9912578371313097010

namespace A109444

/-- `∑[A361265(n+1)/(n+1)]` -/
def P9912578371313097010.Spec : Prop :=
  ∀ n, P9912578371313097010.a n = (A109444 (n + 1) : ℚ)

end A109444

/-! ## A109444.P11379742661904449385

`∑[∏{e}[n+1, #]*A007947(n+1)]`
-/

namespace A109444.P11379742661904449385
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℤ) * A007947 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109444.P11379742661904449385

namespace A109444

/-- `∑[∏{e}[n+1, #]*A007947(n+1)]` -/
def P11379742661904449385.Spec : Prop :=
  ∀ n, P11379742661904449385.a n = A109444 (n + 1)

end A109444

/-! ## A109444.P2940243347333305465

`∑[A005361(n+1)*A007947(n+1)]`
-/

namespace A109444.P2940243347333305465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (n + 1) * A007947 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109444.P2940243347333305465

namespace A109444

/-- `∑[A005361(n+1)*A007947(n+1)]` -/
def P2940243347333305465.Spec : Prop :=
  ∀ n, P2940243347333305465.a n = A109444 (n + 1)

end A109444

/-! ## A109444.P14040269862442618828

`A000026(A069799(n+1))+a(n-1)` with `a(0)=1`
-/

namespace A109444.P14040269862442618828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000026 (A069799 (n + 1)).toNat + a (n - 1)

end

end A109444.P14040269862442618828

namespace A109444

/-- `A000026(A069799(n+1))+a(n-1)` -/
def P14040269862442618828.Spec : Prop :=
  ∀ n, P14040269862442618828.a n = A109444 (n + 1)

end A109444

/-! ## A109444.P7079933458685872427

`∑[∏{p}[n+1, val((n+1)^#, #)]]`
-/

namespace A109444.P7079933458685872427
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation ((n + 1) ^ p) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109444.P7079933458685872427

namespace A109444

/-- `∑[∏{p}[n+1, val((n+1)^#, #)]]` -/
def P7079933458685872427.Spec : Prop :=
  ∀ n, (P7079933458685872427.a n : ℤ) = A109444 (n + 1)

end A109444

/-!
# A109445: Numbers k such that (concatenation of even integers through k) - 1 is a prime.

The programs for A109445, there is no canonical definition to state claims against.
-/

/-! ## A109445.P9838077730483570899

`A222595(A317405(n+1))`
-/

namespace A109445.P9838077730483570899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222595 (A317405 (n + 1)).toNat

end

end A109445.P9838077730483570899

/-!
# A109446: Binomial coefficients C(n,k) with n-k even, read by rows.

The programs for A109446, the canonical program `A109446.P11418076784968241971` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109446 has offset 0).

The definition of A109446 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5112 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109446.P11418076784968241971

`A007318(eq[1, 1-T(n-1,k)])` with `a(0)=1`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A109446

/-- `A007318(eq[1, 1-T(n-1,k)])` -/
def P11418076784968241971.Spec : Prop :=
  ∀ n, P11418076784968241971.a n = A109446 n

theorem P11418076784968241971.correct : P11418076784968241971.Spec := by
  intro n
  simp only [A109446]

end A109446

/-! ## A109446.P12431738045982451069

`A085478(A091995(n+1)-1)`
-/

namespace A109446.P12431738045982451069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085478 (A091995 (n + 1) - 1).toNat

end

end A109446.P12431738045982451069

namespace A109446

/-- `A085478(A091995(n+1)-1)` -/
def P12431738045982451069.Spec : Prop :=
  ∀ n, P12431738045982451069.a n = A109446 n

end A109446

/-! ## A109446.P12479301457829873916

`A130595(lt[1, T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)])` with `a(0)=2, a(1)=1`
-/

namespace A109446.P12479301457829873916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f2 =>
  SequenceMachineLib.triUpLeft f2 n + SequenceMachineLib.triUp2 f2 n - SequenceMachineLib.triUp2Left f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A109446.P12479301457829873916

namespace A109446

/-- `A130595(lt[1, T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)])` -/
def P12479301457829873916.Spec : Prop :=
  ∀ n, P12479301457829873916.a n = A109446 n

end A109446

/-! ## A109446.P17820449842222247505

`A119467(lt[0, A119467(n)])`
-/

namespace A109446.P17820449842222247505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119467 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119467 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A109446.P17820449842222247505

namespace A109446

/-- `A119467(lt[0, A119467(n)])` -/
def P17820449842222247505.Spec : Prop :=
  ∀ n, P17820449842222247505.a n = A109446 n

end A109446

/-! ## A109446.P3975719499070671854

`A122960(lt[0, A122960(n)])`
-/

namespace A109446.P3975719499070671854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122960 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122960 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A109446.P3975719499070671854

namespace A109446

/-- `A122960(lt[0, A122960(n)])` -/
def P3975719499070671854.Spec : Prop :=
  ∀ n, P3975719499070671854.a n = A109446 n

end A109446

/-! ## A109446.P3371291562395684021

`A098158(lt[row(n), 1+2*col(n)])`
-/

namespace A109446.P3371291562395684021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 * SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098158 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A109446.P3371291562395684021

namespace A109446

/-- `A098158(lt[row(n), 1+2*col(n)])` -/
def P3371291562395684021.Spec : Prop :=
  ∀ n, P3371291562395684021.a n = A109446 n

end A109446

/-! ## A109446.P16261682863660562062

`A097805(eq[1, 1-T(n-1,k)])` with `a(0)=2`
-/

namespace A109446.P16261682863660562062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  1 - SequenceMachineLib.triUp f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A109446.P16261682863660562062

namespace A109446

/-- `A097805(eq[1, 1-T(n-1,k)])` -/
def P16261682863660562062.Spec : Prop :=
  ∀ n, P16261682863660562062.a n = A109446 n

end A109446

/-! ## A109446.P14698074671101610926

`A085478(A090894(n))`
-/

namespace A109446.P14698074671101610926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085478 (A090894 n).toNat

end

end A109446.P14698074671101610926

namespace A109446

/-- `A085478(A090894(n))` -/
def P14698074671101610926.Spec : Prop :=
  ∀ n, P14698074671101610926.a n = A109446 n

end A109446

/-! ## A109446.P6143833935038825408

`A034839(A271647(n+2))`
-/

namespace A109446.P6143833935038825408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034839 (A271647 (n + 2)).toNat

end

end A109446.P6143833935038825408

namespace A109446

/-- `A034839(A271647(n+2))` -/
def P6143833935038825408.Spec : Prop :=
  ∀ n, P6143833935038825408.a n = A109446 n

end A109446

/-! ## A109446.P10414644053082088685

`A060351(A192112(n+2))`
-/

namespace A109446.P10414644053082088685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060351 (A192112 (n + 2)).toNat

end

end A109446.P10414644053082088685

namespace A109446

/-- `A060351(A192112(n+2))` -/
def P10414644053082088685.Spec : Prop :=
  ∀ n, P10414644053082088685.a n = A109446 n

end A109446

/-!
# A109447: Binomial coefficients C(n,k) with n-k odd, read by rows.

The programs for A109447, the canonical program `A109447.P904525505183481324` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109447 has offset 1).

The definition of A109447 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5776 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109447.P904525505183481324

`A074909(2*n-A259361(n))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A109447

/-- `A074909(2*n-A259361(n))` -/
def P904525505183481324.Spec : Prop :=
  ∀ n, P904525505183481324.a n = A109447 (n + 1)

theorem P904525505183481324.correct : P904525505183481324.Spec := by
  intro n
  simp only [A109447, Nat.add_sub_cancel]

end A109447

/-! ## A109447.P14505889775699662961

`A198321(comp[∑[2*n]]+n+1)`
-/

namespace A109447.P14505889775699662961
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198321 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n + 1)

end

end A109447.P14505889775699662961

namespace A109447

/-- `A198321(comp[∑[2*n]]+n+1)` -/
def P14505889775699662961.Spec : Prop :=
  ∀ n, P14505889775699662961.a n = A109447 (n + 1)

end A109447

/-! ## A109447.P10313901787900633868

`A007318(lt[0, T(n-1,k-1)-T(n-1,k)])` with `a(0)=-1`
-/

namespace A109447.P10313901787900633868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f2 =>
  SequenceMachineLib.triUpLeft f2 n - SequenceMachineLib.triUp f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A109447.P10313901787900633868

namespace A109447

/-- `A007318(lt[0, T(n-1,k-1)-T(n-1,k)])` -/
def P10313901787900633868.Spec : Prop :=
  ∀ n, P10313901787900633868.a n = A109447 (n + 1)

end A109447

/-! ## A109447.P15444931121610775340

`A074909(lt[0, A130595(n)])`
-/

namespace A109447.P15444931121610775340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A109447.P15444931121610775340

namespace A109447

/-- `A074909(lt[0, A130595(n)])` -/
def P15444931121610775340.Spec : Prop :=
  ∀ n, P15444931121610775340.a n = A109447 (n + 1)

end A109447

/-! ## A109447.P368150029767277618

`A119900(lt[0, A119900(n)])`
-/

namespace A109447.P368150029767277618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119900 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119900 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A109447.P368150029767277618

namespace A109447

/-- `A119900(lt[0, A119900(n)])` -/
def P368150029767277618.Spec : Prop :=
  ∀ n, P368150029767277618.a n = A109447 (n + 1)

end A109447

/-! ## A109447.P6835149871729344687

`A137423(eq[0, A053120(n)])`
-/

namespace A109447.P6835149871729344687
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137423 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A109447.P6835149871729344687

namespace A109447

/-- `A137423(eq[0, A053120(n)])` -/
def P6835149871729344687.Spec : Prop :=
  ∀ n, P6835149871729344687.a n = A109447 (n + 1)

end A109447

/-! ## A109447.P14601394614284124574

`A097805(lt[1, T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)])` with `a(0)=-4, a(1)=1`
-/

namespace A109447.P14601394614284124574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-4, 1] fun n f2 =>
  SequenceMachineLib.triUpLeft f2 n + SequenceMachineLib.triUp2 f2 n - SequenceMachineLib.triUp2Left f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A109447.P14601394614284124574

namespace A109447

/-- `A097805(lt[1, T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)])` -/
def P14601394614284124574.Spec : Prop :=
  ∀ n, P14601394614284124574.a n = A109447 (n + 1)

end A109447

/-! ## A109447.P744215740141030420

`A140751(4*n+2)`
-/

namespace A109447.P744215740141030420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140751 (4 * n + 2)

end

end A109447.P744215740141030420

namespace A109447

/-- `A140751(4*n+2)` -/
def P744215740141030420.Spec : Prop :=
  ∀ n, P744215740141030420.a n = A109447 (n + 1)

end A109447

/-! ## A109447.P4538285184764801609

`A325002(A000196(n)+2*n+1)`
-/

namespace A109447.P4538285184764801609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325002 (A000196 n + (2 * n + 1 : ℤ)).toNat

end

end A109447.P4538285184764801609

namespace A109447

/-- `A325002(A000196(n)+2*n+1)` -/
def P4538285184764801609.Spec : Prop :=
  ∀ n, P4538285184764801609.a n = A109447 (n + 1)

end A109447

/-! ## A109447.P16920990104079584522

`A078812(A090894(n))`
-/

namespace A109447.P16920990104079584522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078812 (A090894 n).toNat

end

end A109447.P16920990104079584522

namespace A109447

/-- `A078812(A090894(n))` -/
def P16920990104079584522.Spec : Prop :=
  ∀ n, P16920990104079584522.a n = A109447 (n + 1)

end A109447

/-!
# A109449: Triangle read by rows, T(n,k) = binomial(n,k)*A000111(n-k), 0 <= k <= n.

The programs for A109449, there is no canonical definition to state claims against.
-/

/-! ## A109449.P2779614768191278376

`abs(A247453(n))`
-/

namespace A109449.P2779614768191278376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A247453 n|

end

end A109449.P2779614768191278376

/-! ## A109449.P2225177592184963956

`C(row(n), col(n))*A000111(row(n)-col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A109449.P2225177592184963956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * A000111 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n)

end

end A109449.P2225177592184963956

/-! ## A109449.P9597108891863809544

`A097807(n)*A247453(n)`
-/

namespace A109449.P9597108891863809544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A247453 n

end

end A109449.P9597108891863809544

/-! ## A109449.P14388689072379171145

`gcd(A081733(n), A119879(n))`
-/

namespace A109449.P14388689072379171145
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A081733 n) (A119879 n)

end

end A109449.P14388689072379171145

/-! ## A109449.P4830020254606202700

`gcd(A000038(n), A247453(n))`
-/

namespace A109449.P4830020254606202700
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A247453 n)

end

end A109449.P4830020254606202700

/-! ## A109449.P10942336272309279828

`lcm(A007318(n), A247453(n))`
-/

namespace A109449.P10942336272309279828
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A007318 n) (A247453 n)

end

end A109449.P10942336272309279828

/-! ## A109449.P13423328843779635642

`lcm(-A247453(n), A020985(n))`
-/

namespace A109449.P13423328843779635642
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (-A247453 n) (A020985 n)

end

end A109449.P13423328843779635642

/-! ## A109449.P7018044697513791546

`A007318(n)*A000111(A025581(n))`
-/

namespace A109449.P7018044697513791546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A000111 (A025581 n).toNat

end

end A109449.P7018044697513791546

/-! ## A109449.P17183434364317349656

`A056594(2*A025581(n))*A247453(n)`
-/

namespace A109449.P17183434364317349656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (2 * A025581 n).toNat * A247453 n

end

end A109449.P17183434364317349656

/-! ## A109449.P5997196435876786531

`A056594(2*A051933(n))*A247453(n)`
-/

namespace A109449.P5997196435876786531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (2 * A051933 n).toNat * A247453 n

end

end A109449.P5997196435876786531

/-!
# A109450: Triangle T(n,k), 0<=k<=n, read by rows, given by [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, ...] DELTA [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, ...] where DELTA is the operator defined in A084938.

The programs for A109450, there is no canonical definition to state claims against.
-/

/-! ## A109450.P1401706896186896653

`A086810(n)-A100910(A038227(n))`
-/

namespace A109450.P1401706896186896653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086810 n - A100910 (A038227 n).toNat

end

end A109450.P1401706896186896653

/-! ## A109450.P3981959933228130703

`A086810(n)-A124764(A326474(n))`
-/

namespace A109450.P3981959933228130703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086810 n - A124764 (A326474 n).toNat

end

end A109450.P3981959933228130703

/-! ## A109450.P10516563264507029122

`A086810(n)-A166698(A259180(n+1))`
-/

namespace A109450.P10516563264507029122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086810 n - A166698 (A259180 (n + 1)).toNat

end

end A109450.P10516563264507029122

/-! ## A109450.P1441856352126637814

`A086810(n)-A340998(A112509(n+1))`
-/

namespace A109450.P1441856352126637814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086810 n - A340998 ((A112509 (n + 1)).toNat + 140)

end

end A109450.P1441856352126637814

/-! ## A109450.P2581805850790382105

`A086810(n)-A354031(A143573(n))`
-/

namespace A109450.P2581805850790382105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086810 n - A354031 (A143573 n).toNat

end

end A109450.P2581805850790382105

/-!
# A109451: a(1)=1; a(n) = smallest positive integer not already present such that a(n-1) and a(n) have a different number of 1's in their binary expansions.

The programs for A109451, the canonical program `A109451.P1595858342796187550` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109451 has offset 1).

The definition of A109451 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109451.P1595858342796187550

`ogf((1+2x-2x^2+x^3+x^4+x^5)/(1-x-x^2+x^3+x^4-x^5-x^6+x^7))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109451

/-- `ogf((1+2x-2x^2+x^3+x^4+x^5)/(1-x-x^2+x^3+x^4-x^5-x^6+x^7))` -/
def P1595858342796187550.Spec : Prop :=
  ∀ n, P1595858342796187550.a n = A109451 (n + 1)

theorem P1595858342796187550.correct : P1595858342796187550.Spec := by
  intro n
  simp only [A109451, Nat.add_sub_cancel]

end A109451

/-! ## A109451.P45556533170029596

`xor(n+1, and(4, -n)/4)`
-/

namespace A109451.P45556533170029596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (SequenceMachineLib.roundAway ((Int.land 4 (-(n : ℤ)) : ℚ) / 4))

end

end A109451.P45556533170029596

namespace A109451

/-- `xor(n+1, and(4, -n)/4)` -/
def P45556533170029596.Spec : Prop :=
  ∀ n, P45556533170029596.a n = A109451 (n + 1)

end A109451

/-! ## A109451.P3716144099336155774

`xor(n+1, ∑[∑[∑[n]]]%2)`
-/

namespace A109451.P3716144099336155774
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) ((∑ j ∈ Finset.range (n + 1), f1 j) % 2)

end

end A109451.P3716144099336155774

namespace A109451

/-- `xor(n+1, ∑[∑[∑[n]]]%2)` -/
def P3716144099336155774.Spec : Prop :=
  ∀ n, (P3716144099336155774.a n : ℤ) = A109451 (n + 1)

end A109451

/-! ## A109451.P13726415210812550928

`xor(n+1, and(1, ∑[∑[∑[n]]]))`
-/

namespace A109451.P13726415210812550928
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) (Nat.land 1 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A109451.P13726415210812550928

namespace A109451

/-- `xor(n+1, and(1, ∑[∑[∑[n]]]))` -/
def P13726415210812550928.Spec : Prop :=
  ∀ n, (P13726415210812550928.a n : ℤ) = A109451 (n + 1)

end A109451

/-! ## A109451.P15562605525731834550

`xor(n+1, (and(4, n+3)/4)²)`
-/

namespace A109451.P15562605525731834550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (SequenceMachineLib.roundAway (((Nat.land 4 (n + 3) : ℚ) / 4) ^ 2))

end

end A109451.P15562605525731834550

namespace A109451

/-- `xor(n+1, (and(4, n+3)/4)²)` -/
def P15562605525731834550.Spec : Prop :=
  ∀ n, P15562605525731834550.a n = A109451 (n + 1)

end A109451

/-! ## A109451.P8999794818554207057

`xor(n+1, char[or(3, n)-2+n])`
-/

namespace A109451.P8999794818554207057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 3 n : ℤ) - 2 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A109451.P8999794818554207057

namespace A109451

/-- `xor(n+1, char[or(3, n)-2+n])` -/
def P8999794818554207057.Spec : Prop :=
  ∀ n, (P8999794818554207057.a n : ℤ) = A109451 (n + 1)

end A109451

/-! ## A109451.P7846609672384726614

`xor(n+1, char[and(n+1, n-3)+1])`
-/

namespace A109451.P7846609672384726614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) ((n : ℤ) - 3) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A109451.P7846609672384726614

namespace A109451

/-- `xor(n+1, char[and(n+1, n-3)+1])` -/
def P7846609672384726614.Spec : Prop :=
  ∀ n, (P7846609672384726614.a n : ℤ) = A109451 (n + 1)

end A109451

/-! ## A109451.P12429034480447284927

`A116966(a(n-2)+1)` with `a(0)=1, a(1)=3`
-/

namespace A109451.P12429034480447284927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A116966 (a (n - 2) + 1).toNat

end

end A109451.P12429034480447284927

namespace A109451

/-- `A116966(a(n-2)+1)` -/
def P12429034480447284927.Spec : Prop :=
  ∀ n, P12429034480447284927.a n = A109451 (n + 1)

end A109451

/-! ## A109451.P17358993708503002657

`A000035(n)+A000035(A037915(n))+n`
-/

namespace A109451.P17358993708503002657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n + (A000035 (A037915 n).toNat + (n : ℤ))

end

end A109451.P17358993708503002657

namespace A109451

/-- `A000035(n)+A000035(A037915(n))+n` -/
def P17358993708503002657.Spec : Prop :=
  ∀ n, P17358993708503002657.a n = A109451 (n + 1)

end A109451

/-! ## A109451.P10417051739668777844

`A292576(A080413(A292576(A080413(n+1))))`
-/

namespace A109451.P10417051739668777844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292576 (A080413 (A292576 (A080413 (n + 1)).toNat).toNat).toNat

end

end A109451.P10417051739668777844

namespace A109451

/-- `A292576(A080413(A292576(A080413(n+1))))` -/
def P10417051739668777844.Spec : Prop :=
  ∀ n, P10417051739668777844.a n = A109451 (n + 1)

end A109451

/-! ## A109451.P14918886071342346884

`A080414(A298364(A080414(A298364(n+1))))`
-/

namespace A109451.P14918886071342346884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080414 (A298364 (A080414 (A298364 (n + 1)).toNat).toNat).toNat

end

end A109451.P14918886071342346884

namespace A109451

/-- `A080414(A298364(A080414(A298364(n+1))))` -/
def P14918886071342346884.Spec : Prop :=
  ∀ n, P14918886071342346884.a n = A109451 (n + 1)

end A109451

/-! ## A109451.P928191784140665905

`A317613(A080414(A317613(A080413(A317613(n+1)))))`
-/

namespace A109451.P928191784140665905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317613 (A080414 (A317613 (A080413 (A317613 (n + 1)).toNat).toNat).toNat).toNat

end

end A109451.P928191784140665905

namespace A109451

/-- `A317613(A080414(A317613(A080413(A317613(n+1)))))` -/
def P928191784140665905.Spec : Prop :=
  ∀ n, P928191784140665905.a n = A109451 (n + 1)

end A109451

/-! ## A109451.P16981494781172604844

`A132368(A132368(n+3)-1)-1`
-/

namespace A109451.P16981494781172604844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132368 (A132368 (n + 3) - 1).toNat - 1

end

end A109451.P16981494781172604844

namespace A109451

/-- `A132368(A132368(n+3)-1)-1` -/
def P16981494781172604844.Spec : Prop :=
  ∀ n, P16981494781172604844.a n = A109451 (n + 1)

end A109451

/-! ## A109451.P11269150277226855610

`A285869(2*n)+A133872(A285869(n))`
-/

namespace A109451.P11269150277226855610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285869 (2 * n) + A133872 (A285869 n).toNat

end

end A109451.P11269150277226855610

namespace A109451

/-- `A285869(2*n)+A133872(A285869(n))` -/
def P11269150277226855610.Spec : Prop :=
  ∀ n, P11269150277226855610.a n = A109451 (n + 1)

end A109451

/-! ## A109451.P9568794479755443921

`xor(n+1, A165211(3*n))`
-/

namespace A109451.P9568794479755443921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A165211 (3 * n))

end

end A109451.P9568794479755443921

namespace A109451

/-- `xor(n+1, A165211(3*n))` -/
def P9568794479755443921.Spec : Prop :=
  ∀ n, P9568794479755443921.a n = A109451 (n + 1)

end A109451

/-! ## A109451.P10768478633167923225

`A116966(A004524(3*n))-A004524(A004524(2*n))`
-/

namespace A109451.P10768478633167923225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 (A004524 (3 * n)).toNat - A004524 (A004524 (2 * n)).toNat

end

end A109451.P10768478633167923225

namespace A109451

/-- `A116966(A004524(3*n))-A004524(A004524(2*n))` -/
def P10768478633167923225.Spec : Prop :=
  ∀ n, P10768478633167923225.a n = A109451 (n + 1)

end A109451

/-! ## A109451.P12173050475858626416

`Δ[A177704(lt[A086066(n), 16]+1)+n]+n`
-/

namespace A109451.P12173050475858626416
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086066 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177704 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A109451.P12173050475858626416

namespace A109451

/-- `Δ[A177704(lt[A086066(n), 16]+1)+n]+n` -/
def P12173050475858626416.Spec : Prop :=
  ∀ n, P12173050475858626416.a n = A109451 (n + 1)

end A109451

/-!
# A109452: Maximum of min(primeimplicants(f),primeimplicants(NOT f)) over all symmetric Boolean functions of n variables.

The programs for A109452, there is no canonical definition to state claims against.
-/

/-! ## A109452.P13183419524075399521

`A324701(A027306(n))-floor(n/2)`
-/

namespace A109452.P13183419524075399521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324701 (A027306 n).toNat - ⌊(n : ℚ) / 2⌋

end

end A109452.P13183419524075399521

/-! ## A109452.P10592021583009562348

`A347467(A148051(n))-A173924(A108359(2*(n+1)))`
-/

namespace A109452.P10592021583009562348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347467 (A148051 n).toNat - A173924 (A108359 (2 * (n + 1))).toNat

end

end A109452.P10592021583009562348

/-! ## A109452.P10699120751177752851

`A347467(A148052(n))-A173924(A108359(2*(n+1)))`
-/

namespace A109452.P10699120751177752851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347467 (A148052 n).toNat - A173924 (A108359 (2 * (n + 1))).toNat

end

end A109452.P10699120751177752851

/-!
# A109453: Cumulative sum of initial digits of n.

The programs for A109453, the canonical program `A109453.P8138801347875634391` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109453 has offset 1).

The definition of A109453 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109453.P8138801347875634391

`∑[A000030(1+n)]`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A109453

/-- `∑[A000030(1+n)]` -/
def P8138801347875634391.Spec : Prop :=
  ∀ n, P8138801347875634391.a n = A109453 (n + 1)

theorem P8138801347875634391.correct : P8138801347875634391.Spec := by
  intro n
  simp only [A109453, Nat.add_sub_cancel]

end A109453

/-! ## A109453.P15139666065265190603

`∑[A367362(n)%10]`
-/

namespace A109453.P15139666065265190603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A367362 n) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P15139666065265190603

namespace A109453

/-- `∑[A367362(n)%10]` -/
def P15139666065265190603.Spec : Prop :=
  ∀ n, P15139666065265190603.a n = A109453 (n + 1)

end A109453

/-! ## A109453.P8634269225441373892

`∑[val(A061509(1+n), 2)]`
-/

namespace A109453.P8634269225441373892
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A061509 (1 + n)).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P8634269225441373892

namespace A109453

/-- `∑[val(A061509(1+n), 2)]` -/
def P8634269225441373892.Spec : Prop :=
  ∀ n, (P8634269225441373892.a n : ℤ) = A109453 (n + 1)

end A109453

/-! ## A109453.P8788525684454873075

`∑[val(A189398(n+1), 2)]`
-/

namespace A109453.P8788525684454873075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A189398 (n + 1)).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P8788525684454873075

namespace A109453

/-- `∑[val(A189398(n+1), 2)]` -/
def P8788525684454873075.Spec : Prop :=
  ∀ n, (P8788525684454873075.a n : ℤ) = A109453 (n + 1)

end A109453

/-! ## A109453.P189992362827570578

`∑[A004086(n+1)%10]`
-/

namespace A109453.P189992362827570578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004086 (n + 1)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P189992362827570578

namespace A109453

/-- `∑[A004086(n+1)%10]` -/
def P189992362827570578.Spec : Prop :=
  ∀ n, P189992362827570578.a n = A109453 (n + 1)

end A109453

/-! ## A109453.P2867597718608868765

`∑[A032762(n+1)%10]`
-/

namespace A109453.P2867597718608868765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A032762 (n + 1)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P2867597718608868765

namespace A109453

/-- `∑[A032762(n+1)%10]` -/
def P2867597718608868765.Spec : Prop :=
  ∀ n, P2867597718608868765.a n = A109453 (n + 1)

end A109453

/-! ## A109453.P636585586857672620

`∑[A056524(n+1)%10]`
-/

namespace A109453.P636585586857672620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056524 (n + 1)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P636585586857672620

namespace A109453

/-- `∑[A056524(n+1)%10]` -/
def P636585586857672620.Spec : Prop :=
  ∀ n, P636585586857672620.a n = A109453 (n + 1)

end A109453

/-! ## A109453.P15917207114569559275

`∑[A056525(n+1)%10]`
-/

namespace A109453.P15917207114569559275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056525 (n + 1)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P15917207114569559275

namespace A109453

/-- `∑[A056525(n+1)%10]` -/
def P15917207114569559275.Spec : Prop :=
  ∀ n, P15917207114569559275.a n = A109453 (n + 1)

end A109453

/-! ## A109453.P12925719947295174579

`∑[∑[Δ[A000030(n)]%34]]`
-/

namespace A109453.P12925719947295174579
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000030 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f3 (n + 1) - f3 n) 34

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P12925719947295174579

namespace A109453

/-- `∑[∑[Δ[A000030(n)]%34]]` -/
def P12925719947295174579.Spec : Prop :=
  ∀ n, P12925719947295174579.a n = A109453 (n + 1)

end A109453

/-! ## A109453.P13109456461884530468

`∑[A182324(n+1)-(n+1)]`
-/

namespace A109453.P13109456461884530468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182324 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P13109456461884530468

namespace A109453

/-- `∑[A182324(n+1)-(n+1)]` -/
def P13109456461884530468.Spec : Prop :=
  ∀ n, P13109456461884530468.a n = A109453 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13109456461884530468.correct : P13109456461884530468.Spec := by
  intro n
  simp only [A109453, Nat.add_sub_cancel, A109453.P13109456461884530468.f1, A109453.P13109456461884530468.a, A109453.P8138801347875634391.f1, A109453.P8138801347875634391.a, A000030, A000030.P4990867543733972260.a, A182324, A182324.P68523715600839783.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A109453

/-! ## A109453.P3137444901101837591

`∑[A010879(A004086(n+1))]`
-/

namespace A109453.P3137444901101837591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (A004086 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P3137444901101837591

namespace A109453

/-- `∑[A010879(A004086(n+1))]` -/
def P3137444901101837591.Spec : Prop :=
  ∀ n, P3137444901101837591.a n = A109453 (n + 1)

end A109453

/-! ## A109453.P2271993592628872966

`∑[A007376(A031297(n+1))]`
-/

namespace A109453.P2271993592628872966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 (A031297 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P2271993592628872966

namespace A109453

/-- `∑[A007376(A031297(n+1))]` -/
def P2271993592628872966.Spec : Prop :=
  ∀ n, P2271993592628872966.a n = A109453 (n + 1)

end A109453

/-! ## A109453.P1250438379895321802

`∑[A007376(A117804(n+1))]`
-/

namespace A109453.P1250438379895321802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 (A117804 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P1250438379895321802

namespace A109453

/-- `∑[A007376(A117804(n+1))]` -/
def P1250438379895321802.Spec : Prop :=
  ∀ n, P1250438379895321802.a n = A109453 (n + 1)

end A109453

/-! ## A109453.P17024936045054657886

`∑[dr(A087052(n+1))]`
-/

namespace A109453.P17024936045054657886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A087052 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P17024936045054657886

namespace A109453

/-- `∑[dr(A087052(n+1))]` -/
def P17024936045054657886.Spec : Prop :=
  ∀ n, (P17024936045054657886.a n : ℤ) = A109453 (n + 1)

end A109453

/-! ## A109453.P794205044158557875

`∑[A056142(1+n)%10]`
-/

namespace A109453.P794205044158557875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056142 (1 + n)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P794205044158557875

namespace A109453

/-- `∑[A056142(1+n)%10]` -/
def P794205044158557875.Spec : Prop :=
  ∀ n, P794205044158557875.a n = A109453 (n + 1)

end A109453

/-! ## A109453.P16918021112647681210

`∑[A007376(A229186(n+1))]`
-/

namespace A109453.P16918021112647681210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 (A229186 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P16918021112647681210

namespace A109453

/-- `∑[A007376(A229186(n+1))]` -/
def P16918021112647681210.Spec : Prop :=
  ∀ n, P16918021112647681210.a n = A109453 (n + 1)

end A109453

/-! ## A109453.P1037524639262571178

`∑[A052038(A052039(n+1))]`
-/

namespace A109453.P1037524639262571178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052038 (A052039 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P1037524639262571178

namespace A109453

/-- `∑[A052038(A052039(n+1))]` -/
def P1037524639262571178.Spec : Prop :=
  ∀ n, P1037524639262571178.a n = A109453 (n + 1)

end A109453

/-! ## A109453.P2370774368607597457

`∑[A052038(A095156(n+1))]`
-/

namespace A109453.P2370774368607597457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052038 (A095156 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P2370774368607597457

namespace A109453

/-- `∑[A052038(A095156(n+1))]` -/
def P2370774368607597457.Spec : Prop :=
  ∀ n, P2370774368607597457.a n = A109453 (n + 1)

end A109453

/-! ## A109453.P18143809579315861803

`∑[A368360(5*(n+1))]`
-/

namespace A109453.P18143809579315861803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368360 (5 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P18143809579315861803

namespace A109453

/-- `∑[A368360(5*(n+1))]` -/
def P18143809579315861803.Spec : Prop :=
  ∀ n, P18143809579315861803.a n = A109453 (n + 1)

end A109453

/-! ## A109453.P13639915101553855429

`∑[A031298(A031309(n+1))]`
-/

namespace A109453.P13639915101553855429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 (A031309 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109453.P13639915101553855429

namespace A109453

/-- `∑[A031298(A031309(n+1))]` -/
def P13639915101553855429.Spec : Prop :=
  ∀ n, P13639915101553855429.a n = A109453 (n + 1)

end A109453

/-!
# A109454: Sum of non-Fibonacci numbers between successive Fibonacci numbers: a(n) = Sum_{k=F(n)+1..F(n+1)-1} k.

The programs for A109454, the canonical program `A109454.P11280373532587179476` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109454 has offset 0).

The definition of A109454 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[A000045(n+1)-1-(A000045(n)+1), #+A000045(n)+1]` (program `A109454.P11280373532587179476`, by `A109454.P11280373532587179476.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109454.P13439445729726054235

`ogf((4x^4+x^5-x^6)/(1-3x-x^2+5x^3+x^4-x^5))`
-/

namespace A109454.P13439445729726054235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 4, 1, -1] [1, -3, -1, 5, 1, -1] n

end

end A109454.P13439445729726054235

namespace A109454

/-- `ogf((4x^4+x^5-x^6)/(1-3x-x^2+5x^3+x^4-x^5))` -/
def P13439445729726054235.Spec : Prop :=
  ∀ n, P13439445729726054235.a n = A109454 n

end A109454

/-! ## A109454.P2985639318442095391

`3*a(n-1)+a(n-2)-5*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=4, a(5)=13, a(6)=42`
-/

namespace A109454.P2985639318442095391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 4, 13, 42] fun n a =>
  3 * a (n - 1) + a (n - 2) - 5 * a (n - 3) - a (n - 4) + a (n - 5)

end

end A109454.P2985639318442095391

namespace A109454

/-- `3*a(n-1)+a(n-2)-5*a(n-3)-a(n-4)+a(n-5)` -/
def P2985639318442095391.Spec : Prop :=
  ∀ n, P2985639318442095391.a n = A109454 n

end A109454

/-! ## A109454.P11280373532587179476

`∑{#}[A000045(n+1)-1-(A000045(n)+1), #+A000045(n)+1]`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A109454

/-- `∑{#}[A000045(n+1)-1-(A000045(n)+1), #+A000045(n)+1]` -/
def P11280373532587179476.Spec : Prop :=
  ∀ n, P11280373532587179476.a n = A109454 n

theorem P11280373532587179476.correct : P11280373532587179476.Spec := by
  intro n
  simp only [A109454]

end A109454

/-! ## A109454.P10513871866152409278

`A226205(n+1)%A161762(n+1)`
-/

namespace A109454.P10513871866152409278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A226205 (n + 1)) (A161762 (n + 1))

end

end A109454.P10513871866152409278

namespace A109454

/-- `A226205(n+1)%A161762(n+1)` -/
def P10513871866152409278.Spec : Prop :=
  ∀ n, P10513871866152409278.a n = A109454 n

end A109454

/-! ## A109454.P16571880942113373981

`abs(A121646(n+1)%A161762(n+1))`
-/

namespace A109454.P16571880942113373981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (A121646 (n + 1)) (A161762 (n + 1))|

end

end A109454.P16571880942113373981

namespace A109454

/-- `abs(A121646(n+1)%A161762(n+1))` -/
def P16571880942113373981.Spec : Prop :=
  ∀ n, P16571880942113373981.a n = A109454 n

end A109454

/-! ## A109454.P10960339566368519058

`A056014(n+1)%A007598(A233583(n+1))`
-/

namespace A109454.P10960339566368519058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056014 (n + 1)) (A007598 (A233583 (n + 1)).toNat)

end

end A109454.P10960339566368519058

namespace A109454

/-- `A056014(n+1)%A007598(A233583(n+1))` -/
def P10960339566368519058.Spec : Prop :=
  ∀ n, P10960339566368519058.a n = A109454 n

end A109454

/-! ## A109454.P4936829798264495551

`Δ[A007598(n)]%A161762(n+1)`
-/

namespace A109454.P4936829798264495551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007598 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A161762 (n + 1))

end

end A109454.P4936829798264495551

namespace A109454

/-- `Δ[A007598(n)]%A161762(n+1)` -/
def P4936829798264495551.Spec : Prop :=
  ∀ n, P4936829798264495551.a n = A109454 n

end A109454

/-! ## A109454.P7081102498282711990

`Δ[A000045(n)²]%A161762(n+1)`
-/

namespace A109454.P7081102498282711990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A161762 (n + 1))

end

end A109454.P7081102498282711990

namespace A109454

/-- `Δ[A000045(n)²]%A161762(n+1)` -/
def P7081102498282711990.Spec : Prop :=
  ∀ n, P7081102498282711990.a n = A109454 n

end A109454

/-! ## A109454.P9325774743560272996

`Δ[A191797(n)-A193922(A161680(n))]`
-/

namespace A109454.P9325774743560272996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191797 n - A193922 (A161680 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109454.P9325774743560272996

namespace A109454

/-- `Δ[A191797(n)-A193922(A161680(n))]` -/
def P9325774743560272996.Spec : Prop :=
  ∀ n, P9325774743560272996.a n = A109454 n

end A109454

/-!
# A109455: Number of equivalence classes of threshold functions under permutations of the variables.

The programs for A109455, there is no canonical definition to state claims against.
-/

/-! ## A109455.P7893034953661133716

`2*A163466(a(n-1))` with `a(0)=2`
-/

namespace A109455.P7893034953661133716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  2 * A163466 (a (n - 1)).toNat

end

end A109455.P7893034953661133716

/-!
# A109456: Number of Boolean functions of n variables that are self-dual and regular.

The programs for A109456, there is no canonical definition to state claims against.
-/

/-! ## A109456.P2457292645271744054

`∑{e}[A000351(n), A001532(#)]`
-/

namespace A109456.P2457292645271744054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001532 (Nat.factorization (f1 n).natAbs p)

end

end A109456.P2457292645271744054

/-! ## A109456.P14206396978487558364

`A001532(n+1)-A003184(A034710(n+1))`
-/

namespace A109456.P14206396978487558364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001532 (n + 1) - A003184 (A034710 (n + 1)).toNat

end

end A109456.P14206396978487558364

/-! ## A109456.P1446512878990592425

`∑[A003184(n+1)]-A003184(A034710(n+1))`
-/

namespace A109456.P1446512878990592425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003184 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A003184 (A034710 (n + 1)).toNat

end

end A109456.P1446512878990592425

/-! ## A109456.P2104781451988628382

`A141099(A352917(lt[∏{p}[n, n-#], n]))`
-/

namespace A109456.P2104781451988628382
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), ((n : ℤ) - (p : ℤ))

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141099 (A352917 (SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n)).toNat

end

end A109456.P2104781451988628382

/-!
# A109457: Number of Krom functions on n variables (or 2SAT instances): conjunctions of clauses with two literals per clause.

The programs for A109457, there is no canonical definition to state claims against.
-/

/-! ## A109457.P1902670622374167024

`A072774(A000680(n)+A000244(n))`
-/

namespace A109457.P1902670622374167024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072774 (A000680 n + A000244 n).toNat

end

end A109457.P1902670622374167024

/-!
# A109458: Number of inequivalent Krom functions on n variables (or 2SAT instances) under permutations of variables.

The programs for A109458, there is no canonical definition to state claims against.
-/

/-! ## A109458.P4734018077972970545

`A362690(n)+A001462(A165962(n+3))`
-/

namespace A109458.P4734018077972970545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362690 n + A001462 (A165962 (n + 3)).toNat

end

end A109458.P4734018077972970545

/-!
# A109459: Number of inequivalent Krom functions on n variables (or 2SAT instances) under permuting and complementing variables.

The programs for A109459, there is no canonical definition to state claims against.
-/

/-! ## A109459.P7002055266359056215

`A168434(a(n-1))+n` with `a(0)=2`
-/

namespace A109459.P7002055266359056215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A168434 (a (n - 1)).toNat + (n : ℤ)

end

end A109459.P7002055266359056215

/-! ## A109459.P7692252087503921490

`A113238(2^n)+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1`
-/

namespace A109459.P7692252087503921490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A113238 (2 ^ n) : ℚ) + ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) + 1)

end

end A109459.P7692252087503921490

/-!
# A109460: Number of P-equivalence classes of canalizing functions with n variables.

The programs for A109460, there is no canonical definition to state claims against.
-/

/-! ## A109460.P16264884342521279647

`∑[A110760(a(n-1))]` with `a(0)=2, a(1)=2`
-/

namespace A109460.P16264884342521279647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f1 =>
  A110760 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109460.P16264884342521279647

/-!
# A109461: Mersenne's original list of "Mersenne" exponents.

The programs for A109461, there is no canonical definition to state claims against.
-/

/-! ## A109461.P3215196633512159247

`p?[lt[A053641(n+1), A053671(n+1)]]`
-/

namespace A109461.P3215196633512159247
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053641 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053671 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A109461.P3215196633512159247

/-! ## A109461.P11421121464234739091

`record[gcd(A004525(n), A092938(n+1))]`
-/

namespace A109461.P11421121464234739091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004525 n) (A092938 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109461.P11421121464234739091

/-! ## A109461.P14208135076081809236

`A109799(n+1)+Δ[A112437(n+1)]`
-/

namespace A109461.P14208135076081809236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112437 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109799 (n + 1) + (f1 (n + 1) - f1 n)

end

end A109461.P14208135076081809236

/-! ## A109461.P1659118136593488704

`A006530(A095325(n+1)*A109799(n+1))`
-/

namespace A109461.P1659118136593488704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A095325 (n + 1) * A109799 (n + 1)).toNat

end

end A109461.P1659118136593488704

/-! ## A109461.P15906705106531696352

`A174544(n+4)+A000010(A109799(n+1))`
-/

namespace A109461.P15906705106531696352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174544 (n + 4) + A000010 (A109799 (n + 1)).toNat

end

end A109461.P15906705106531696352

/-!
# A109463: Numbers n such that A112131(n) is a Harshad number and sets a new record for number of digits.

The programs for A109463, there is no canonical definition to state claims against.
-/

/-! ## A109463.P10964098831962063354

`∩[A109448(n+1), A115841(n+1)]`
-/

namespace A109463.P10964098831962063354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109448 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115841 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109463.P10964098831962063354

/-! ## A109463.P16766053981584392935

`A178361(n+1)-A355689(A234412(n+1))`
-/

namespace A109463.P16766053981584392935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178361 (n + 1) - A355689 (A234412 (n + 1)).toNat

end

end A109463.P16766053981584392935

/-!
# A109465: a(1)=1; for n>1, a(n) = smallest positive integer not among the earlier terms of the sequence that is divisible by a different number of distinct primes than a(n-1).

The programs for A109465, there is no canonical definition to state claims against.
-/

/-! ## A109465.P15095796006941630013

`fo[A241012(n+1)-1]+1`
-/

namespace A109465.P15095796006941630013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241012 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A109465.P15095796006941630013

/-!
# A109466: Riordan array (1, x(1-x)).

The programs for A109466, the canonical program `A109466.P6036057835173891060` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109466 has offset 0).

The definition of A109466 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109466.P6036057835173891060

`T(n-1,k-1)-T(n-2,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109466

/-- `T(n-1,k-1)-T(n-2,k-1)` -/
def P6036057835173891060.Spec : Prop :=
  ∀ n, P6036057835173891060.a n = A109466 n

theorem P6036057835173891060.correct : P6036057835173891060.Spec := by
  intro n
  simp only [A109466]

end A109466

/-! ## A109466.P9871152197562994995

`(-1)^(row(n)-col(n))*C(col(n), row(n)-col(n))`
-/

namespace A109466.P9871152197562994995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (Nat.choose (SequenceMachineLib.triCol n) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat : ℚ)

end

end A109466.P9871152197562994995

namespace A109466

/-- `(-1)^(row(n)-col(n))*C(col(n), row(n)-col(n))` -/
def P9871152197562994995.Spec : Prop :=
  ∀ n, P9871152197562994995.a n = (A109466 n : ℚ)

end A109466

/-! ## A109466.P5375976197343802943

`T(n-1,k-1)+xor(T(n-2,k-1), -1)+1` with `a(0)=1`
-/

namespace A109466.P5375976197343802943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (Int.xor (SequenceMachineLib.triUp2Left a n) (-1) + 1)

end

end A109466.P5375976197343802943

namespace A109466

/-- `T(n-1,k-1)+xor(T(n-2,k-1), -1)+1` -/
def P5375976197343802943.Spec : Prop :=
  ∀ n, P5375976197343802943.a n = A109466 n

end A109466

/-! ## A109466.P5217871532447139961

`T(n-1,k-1)-T(row(n)-2, col(n)-1)` with `a(0)=1`
-/

namespace A109466.P5217871532447139961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 1)

end

end A109466.P5217871532447139961

namespace A109466

/-- `T(n-1,k-1)-T(row(n)-2, col(n)-1)` -/
def P5217871532447139961.Spec : Prop :=
  ∀ n, P5217871532447139961.a n = A109466 n

end A109466

/-! ## A109466.P16169802665880517553

`T(row(n)-1, col(n)-1)-T(n-2,k-1)` with `a(0)=1`
-/

namespace A109466.P16169802665880517553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) ((SequenceMachineLib.triCol n : ℤ) - 1) - SequenceMachineLib.triUp2Left a n

end

end A109466.P16169802665880517553

namespace A109466

/-- `T(row(n)-1, col(n)-1)-T(n-2,k-1)` -/
def P16169802665880517553.Spec : Prop :=
  ∀ n, P16169802665880517553.a n = A109466 n

end A109466

/-! ## A109466.P15090334000219492218

`C(col(n), row(n)-col(n))*cos(π*(col(n)-row(n)))`
-/

namespace A109466.P15090334000219492218
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triCol n) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat : ℝ) * Real.cos (Real.pi * ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ) : ℝ))

end

end A109466.P15090334000219492218

namespace A109466

/-- `C(col(n), row(n)-col(n))*cos(π*(col(n)-row(n)))` -/
def P15090334000219492218.Spec : Prop :=
  ∀ n, P15090334000219492218.a n = (A109466 n : ℝ)

end A109466

/-! ## A109466.P7730420073407998310

`T(n-1,k-1)+T(n-2,k-1)*A134824(n)` with `a(0)=1`
-/

namespace A109466.P7730420073407998310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2Left a n * A134824 n

end

end A109466.P7730420073407998310

namespace A109466

/-- `T(n-1,k-1)+T(n-2,k-1)*A134824(n)` -/
def P7730420073407998310.Spec : Prop :=
  ∀ n, P7730420073407998310.a n = A109466 n

end A109466

/-! ## A109466.P2507338382801219074

`a(n-1)-A104402(n-1)` with `a(0)=1`
-/

namespace A109466.P2507338382801219074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - A104402 (n - 1)

end

end A109466.P2507338382801219074

namespace A109466

/-- `a(n-1)-A104402(n-1)` -/
def P2507338382801219074.Spec : Prop :=
  ∀ n, P2507338382801219074.a n = A109466 n

end A109466

/-! ## A109466.P7508220210719608303

`A026729(n)*A097807(n)`
-/

namespace A109466.P7508220210719608303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 n * A097807 n

end

end A109466.P7508220210719608303

namespace A109466

/-- `A026729(n)*A097807(n)` -/
def P7508220210719608303.Spec : Prop :=
  ∀ n, P7508220210719608303.a n = A109466 n

end A109466

/-! ## A109466.P13633053698286417329

`A026729(n)*A128257(n)`
-/

namespace A109466.P13633053698286417329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 n * A128257 n

end

end A109466.P13633053698286417329

namespace A109466

/-- `A026729(n)*A128257(n)` -/
def P13633053698286417329.Spec : Prop :=
  ∀ n, P13633053698286417329.a n = A109466 n

end A109466

/-! ## A109466.P9474086844514668010

`A026729(n)*A187034(n)`
-/

namespace A109466.P9474086844514668010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 n * A187034 n

end

end A109466.P9474086844514668010

namespace A109466

/-- `A026729(n)*A187034(n)` -/
def P9474086844514668010.Spec : Prop :=
  ∀ n, P9474086844514668010.a n = A109466 n

end A109466

/-! ## A109466.P15553922547852160712

`A059674(n)*A187034(n)`
-/

namespace A109466.P15553922547852160712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059674 n * A187034 n

end

end A109466.P15553922547852160712

namespace A109466

/-- `A059674(n)*A187034(n)` -/
def P15553922547852160712.Spec : Prop :=
  ∀ n, P15553922547852160712.a n = A109466 n

end A109466

/-! ## A109466.P9858341340249099295

`A110509(n)/A052509(n)`
-/

namespace A109466.P9858341340249099295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110509 n : ℚ) / (A052509 n : ℚ)

end

end A109466.P9858341340249099295

namespace A109466

/-- `A110509(n)/A052509(n)` -/
def P9858341340249099295.Spec : Prop :=
  ∀ n, P9858341340249099295.a n = (A109466 n : ℚ)

end A109466

/-! ## A109466.P5755525899927021750

`A099096(n)/A116588(n)`
-/

namespace A109466.P5755525899927021750
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099096 n : ℚ) / (A116588 n : ℚ)

end

end A109466.P5755525899927021750

namespace A109466

/-- `A099096(n)/A116588(n)` -/
def P5755525899927021750.Spec : Prop :=
  ∀ n, P5755525899927021750.a n = (A109466 n : ℚ)

end A109466

/-! ## A109466.P7234669456326523169

`A110509(n)/A130321(n)`
-/

namespace A109466.P7234669456326523169
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110509 n : ℚ) / (A130321 n : ℚ)

end

end A109466.P7234669456326523169

namespace A109466

/-- `A110509(n)/A130321(n)` -/
def P7234669456326523169.Spec : Prop :=
  ∀ n, P7234669456326523169.a n = (A109466 n : ℚ)

end A109466

/-! ## A109466.P13055088368547464083

`A110517(n)/A140303(n)`
-/

namespace A109466.P13055088368547464083
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110517 n : ℚ) / (A140303 n : ℚ)

end

end A109466.P13055088368547464083

namespace A109466

/-- `A110517(n)/A140303(n)` -/
def P13055088368547464083.Spec : Prop :=
  ∀ n, P13055088368547464083.a n = (A109466 n : ℚ)

end A109466

/-! ## A109466.P1355444682889563816

`A110509(n)/A144464(n)`
-/

namespace A109466.P1355444682889563816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110509 n : ℚ) / (A144464 n : ℚ)

end

end A109466.P1355444682889563816

namespace A109466

/-- `A110509(n)/A144464(n)` -/
def P1355444682889563816.Spec : Prop :=
  ∀ n, P1355444682889563816.a n = (A109466 n : ℚ)

end A109466

/-! ## A109466.P16387859444843685621

`A110517(n)/A152714(n)`
-/

namespace A109466.P16387859444843685621
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110517 n : ℚ) / (A152714 n : ℚ)

end

end A109466.P16387859444843685621

namespace A109466

/-- `A110517(n)/A152714(n)` -/
def P16387859444843685621.Spec : Prop :=
  ∀ n, P16387859444843685621.a n = (A109466 n : ℚ)

end A109466

/-! ## A109466.P10041160518276981986

`A110509(n)/A385674(n)`
-/

namespace A109466.P10041160518276981986
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110509 n : ℚ) / (A385674 n : ℚ)

end

end A109466.P10041160518276981986

namespace A109466

/-- `A110509(n)/A385674(n)` -/
def P10041160518276981986.Spec : Prop :=
  ∀ n, P10041160518276981986.a n = (A109466 n : ℚ)

end A109466

/-! ## A109466.P15749832526252008962

`A110509(n)/A057728(n+1)`
-/

namespace A109466.P15749832526252008962
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110509 n : ℚ) / (A057728 (n + 1) : ℚ)

end

end A109466.P15749832526252008962

namespace A109466

/-- `A110509(n)/A057728(n+1)` -/
def P15749832526252008962.Spec : Prop :=
  ∀ n, P15749832526252008962.a n = (A109466 n : ℚ)

end A109466

/-!
# A109467: 4 X 4 analog of A094943.

The programs for A109467, the canonical program `A109467.P2087975291535828559` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109467 has offset 0).

The definition of A109467 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109467.P2087975291535828559

`ogf((1+22x+108x^2+160x^3)/(1-4x-44x^2-144x^3-160x^4))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109467

/-- `ogf((1+22x+108x^2+160x^3)/(1-4x-44x^2-144x^3-160x^4))` -/
def P2087975291535828559.Spec : Prop :=
  ∀ n, P2087975291535828559.a n = A109467 n

theorem P2087975291535828559.correct : P2087975291535828559.Spec := by
  intro n
  simp only [A109467]

end A109467

/-!
# A109469: Cumulative sum of coefficients of ménage hit polynomials (A000033).

The programs for A109469, there is no canonical definition to state claims against.
-/

/-! ## A109469.P12386267266376735307

`∑[A000033(1+n)]`
-/

namespace A109469.P12386267266376735307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000033 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109469.P12386267266376735307

/-! ## A109469.P347796521908123439

`∑[A156996(∑[1+n]+2)]`
-/

namespace A109469.P347796521908123439
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156996 (∑ j ∈ Finset.range (n + 1), f2 j + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109469.P347796521908123439

/-! ## A109469.P9096183409508354078

`∑[(1+n)*A000426(n+1)]`
-/

namespace A109469.P9096183409508354078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A000426 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109469.P9096183409508354078

/-! ## A109469.P7025470160112293632

`∑[record[A000033(A152271(n))]]`
-/

namespace A109469.P7025470160112293632
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000033 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109469.P7025470160112293632

/-! ## A109469.P15476625585011778640

`∑[A094314(A253145(n+1)-n)]`
-/

namespace A109469.P15476625585011778640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094314 (A253145 (n + 1) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109469.P15476625585011778640

/-! ## A109469.P6987022080489415722

`A000222(n+1)+∑[A000426(n+1)]`
-/

namespace A109469.P6987022080489415722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000426 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000222 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109469.P6987022080489415722

/-! ## A109469.P4900619854943193742

`∑[(n+1)*Δ[A000222(n)]/A028310(n)]`
-/

namespace A109469.P4900619854943193742
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000222 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((f2 (n + 1) - f2 n : ℚ) / (A028310 n : ℚ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109469.P4900619854943193742

/-!
# A109470: Sum of first n noncubes.

The programs for A109470, the canonical program `A109470.P4624820433429419724` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109470 has offset 1).

The definition of A109470 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109470.P4624820433429419724

`A000217(A007412(n+1))-A000217(floor(A007412(n+1)^(1/3)))²`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A109470

/-- `A000217(A007412(n+1))-A000217(floor(A007412(n+1)^(1/3)))²` -/
def P4624820433429419724.Spec : Prop :=
  ∀ n, P4624820433429419724.a n = A109470 (n + 1)

theorem P4624820433429419724.correct : P4624820433429419724.Spec := by
  intro n
  simp only [A109470, Nat.add_sub_cancel]

end A109470

/-! ## A109470.P12414608481090134428

`∑[comp[n^3]]`
-/

namespace A109470.P12414608481090134428
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109470.P12414608481090134428

namespace A109470

/-- `∑[comp[n^3]]` -/
def P12414608481090134428.Spec : Prop :=
  ∀ n, (P12414608481090134428.a n : ℤ) = A109470 (n + 1)

end A109470

/-! ## A109470.P10620614519072853563

`comp[n^3]+a(n-1)` with `a(0)=2`
-/

namespace A109470.P10620614519072853563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + a (n - 1)

end

end A109470.P10620614519072853563

namespace A109470

/-- `comp[n^3]+a(n-1)` -/
def P10620614519072853563.Spec : Prop :=
  ∀ n, (P10620614519072853563.a n : ℤ) = A109470 (n + 1)

end A109470

/-! ## A109470.P12402957406271716563

`lcm(log2(1/2), ∑[comp[n*n²]])`
-/

namespace A109470.P12402957406271716563
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway (Real.logb 2 ((1 : ℚ) / 2 : ℝ))) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A109470.P12402957406271716563

namespace A109470

/-- `lcm(log2(1/2), ∑[comp[n*n²]])` -/
def P12402957406271716563.Spec : Prop :=
  ∀ n, (P12402957406271716563.a n : ℤ) = A109470 (n + 1)

end A109470

/-! ## A109470.P6305294568265977417

`and(∑[comp[n*n²-1]+1], -1)`
-/

namespace A109470.P6305294568265977417
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * n ^ 2 : ℤ) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (-1)

end

end A109470.P6305294568265977417

namespace A109470

/-- `and(∑[comp[n*n²-1]+1], -1)` -/
def P6305294568265977417.Spec : Prop :=
  ∀ n, P6305294568265977417.a n = A109470 (n + 1)

end A109470

/-! ## A109470.P3445257468183070662

`A000027(n+1)+∑[A007412(n+1)-1]`
-/

namespace A109470.P3445257468183070662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007412 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109470.P3445257468183070662

namespace A109470

/-- `A000027(n+1)+∑[A007412(n+1)-1]` -/
def P3445257468183070662.Spec : Prop :=
  ∀ n, P3445257468183070662.a n = A109470 (n + 1)

end A109470

/-! ## A109470.P450936695076172354

`A000027(∑[comp[n*n²]])`
-/

namespace A109470.P450936695076172354
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A109470.P450936695076172354

namespace A109470

/-- `A000027(∑[comp[n*n²]])` -/
def P450936695076172354.Spec : Prop :=
  ∀ n, P450936695076172354.a n = A109470 (n + 1)

end A109470

/-! ## A109470.P16707364107121261381

`A132296(A007412(n+1))`
-/

namespace A109470.P16707364107121261381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132296 (A007412 (n + 1)).toNat

end

end A109470.P16707364107121261381

namespace A109470

/-- `A132296(A007412(n+1))` -/
def P16707364107121261381.Spec : Prop :=
  ∀ n, P16707364107121261381.a n = A109470 (n + 1)

end A109470

/-! ## A109470.P4554372626461060300

`record[A132296(A257573(n+1))]`
-/

namespace A109470.P4554372626461060300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132296 (A257573 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109470.P4554372626461060300

namespace A109470

/-- `record[A132296(A257573(n+1))]` -/
def P4554372626461060300.Spec : Prop :=
  ∀ n, P4554372626461060300.a n = A109470 (n + 1)

end A109470

/-!
# A109471: Cumulative sum of absolute values of coefficients of q^(2n) in the series expansion of Ramanujan's mock theta function f(q).

The programs for A109471, there is no canonical definition to state claims against.
-/

/-! ## A109471.P4426102678644393322

`∑[abs(A000039(n))]`
-/

namespace A109471.P4426102678644393322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000039 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109471.P4426102678644393322

/-! ## A109471.P16314212485874299608

`∑[abs(A000025(2*n))]`
-/

namespace A109471.P16314212485874299608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000025 (2 * n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109471.P16314212485874299608

/-! ## A109471.P4317096393944880957

`∑[abs(record[-A000025(n)])]`
-/

namespace A109471.P4317096393944880957
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A000025 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109471.P4317096393944880957

/-! ## A109471.P189760567747033979

`2-∑[A000025(n+n)]`
-/

namespace A109471.P189760567747033979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000025 (n + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109471.P189760567747033979

/-! ## A109471.P17825869952513988684

`a(n-1)-A000039(A004526(2*n))` with `a(0)=1`
-/

namespace A109471.P17825869952513988684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - A000039 (A004526 (2 * n)).toNat

end

end A109471.P17825869952513988684

/-! ## A109471.P6048074554316409774

`∑[abs(A260460(2*n))]`
-/

namespace A109471.P6048074554316409774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A260460 (2 * n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109471.P6048074554316409774

/-!
# A109472: Cumulative sum of primes p such that 2^p - 1 is a Mersenne prime.

The programs for A109472, there is no canonical definition to state claims against.
-/

/-! ## A109472.P224129132561771094

`∑[A000043(1+n)]`
-/

namespace A109472.P224129132561771094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000043 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109472.P224129132561771094

/-! ## A109472.P8690113919472380023

`∑[sqrt(A395178(1+n))]`
-/

namespace A109472.P8690113919472380023
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A395178 (1 + n) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109472.P8690113919472380023

/-! ## A109472.P9124452705859224183

`∑[1+A090748(n+1)]`
-/

namespace A109472.P9124452705859224183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A090748 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109472.P9124452705859224183

/-! ## A109472.P18189149901914801980

`∑[A153798(1+n)+2]`
-/

namespace A109472.P18189149901914801980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153798 (1 + n) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109472.P18189149901914801980

/-! ## A109472.P1549143338835130072

`∑[A061645(1+n)/2]`
-/

namespace A109472.P1549143338835130072
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061645 (1 + n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109472.P1549143338835130072

/-! ## A109472.P1430877907716006048

`A174265(n)+a(n-1)` with `a(0)=2`
-/

namespace A109472.P1430877907716006048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A174265 n + a (n - 1)

end

end A109472.P1430877907716006048

/-! ## A109472.P6722788851075632947

`∑[A134713(n+1)+n+1]`
-/

namespace A109472.P6722788851075632947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134713 (n + 1) + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109472.P6722788851075632947

/-!
# A109473: Let m = n-th squarefree number = A005117(n), and consider the smallest pair of consecutive squarefree numbers (r,s) with gcd(r,s) = m; sequence gives values of r.

The programs for A109473, there is no canonical definition to state claims against.
-/

/-! ## A109473.P11218791475677818690

`A109505(record[∏{p}[comp[(n+1)²], #]])`
-/

namespace A109473.P11218791475677818690
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109505 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A109473.P11218791475677818690

/-!
# A109474: a(1)=1, a(2)=3; thereafter, a(n) = least positive integer > a(n-1) and not equal to a(i)+a(j)+a(k) for 1<=i<=j<=k<=n-1.

The programs for A109474, the canonical program `A109474.P12010359501026014987` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109474 has offset 1).

The definition of A109474 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109474.P1264998748869487029

`ogf((1+2x+7x^3)/(1-x-x^2+x^3))`
-/

namespace A109474.P1264998748869487029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 0, 7] [1, -1, -1, 1] n

end

end A109474.P1264998748869487029

namespace A109474

/-- `ogf((1+2x+7x^3)/(1-x-x^2+x^3))` -/
def P1264998748869487029.Spec : Prop :=
  ∀ n, P1264998748869487029.a n = A109474 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1264998748869487029.correct : P1264998748869487029.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A109474, Nat.add_sub_cancel, A109474.P1264998748869487029.a, A109474.P12010359501026014987.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A109474

/-! ## A109474.P12010359501026014987

`a(n-1)+a(n-2)-a(n-3)` with `a(0)=1, a(1)=3, a(2)=4, a(3)=13`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109474

/-- `a(n-1)+a(n-2)-a(n-3)` -/
def P12010359501026014987.Spec : Prop :=
  ∀ n, P12010359501026014987.a n = A109474 (n + 1)

theorem P12010359501026014987.correct : P12010359501026014987.Spec := by
  intro n
  simp only [A109474, Nat.add_sub_cancel]

end A109474

/-! ## A109474.P2570566071448411614

`10*(n+1)-a(n-1)-23` with `a(0)=1, a(1)=3`
-/

namespace A109474.P2570566071448411614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (10 * (n + 1) : ℤ) - a (n - 1) - 23

end

end A109474.P2570566071448411614

namespace A109474

/-- `10*(n+1)-a(n-1)-23` -/
def P2570566071448411614.Spec : Prop :=
  ∀ n, P2570566071448411614.a n = A109474 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2570566071448411614.correct : P2570566071448411614.Spec := by
  sequence_tactic Tactics.keepers_merged [A109474] [A109474.P2570566071448411614.a, A109474.P12010359501026014987.a] []

end A109474

/-! ## A109474.P14218180486315532488

`10+a(n-2)` with `a(0)=1, a(1)=3, a(2)=4`
-/

namespace A109474.P14218180486315532488
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 4] fun n a =>
  10 + a (n - 2)

end

end A109474.P14218180486315532488

namespace A109474

/-- `10+a(n-2)` -/
def P14218180486315532488.Spec : Prop :=
  ∀ n, (P14218180486315532488.a n : ℤ) = A109474 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14218180486315532488.correct : P14218180486315532488.Spec := by
  sequence_tactic Tactics.keepers_merged [A109474] [A109474.P14218180486315532488.a, A109474.P12010359501026014987.a] []

end A109474

/-! ## A109474.P2824046088978871703

`∑[dr((2-n)%2+10)]`
-/

namespace A109474.P2824046088978871703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (Int.tmod (2 - (n : ℤ)) 2 + 10)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109474.P2824046088978871703

namespace A109474

/-- `∑[dr((2-n)%2+10)]` -/
def P2824046088978871703.Spec : Prop :=
  ∀ n, (P2824046088978871703.a n : ℤ) = A109474 (n + 1)

end A109474

/-! ## A109474.P167087235461814533

`∑[dr(10-(n-2)%2)]`
-/

namespace A109474.P167087235461814533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (10 - Int.tmod ((n : ℤ) - 2) 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109474.P167087235461814533

namespace A109474

/-- `∑[dr(10-(n-2)%2)]` -/
def P167087235461814533.Spec : Prop :=
  ∀ n, (P167087235461814533.a n : ℤ) = A109474 (n + 1)

end A109474

/-! ## A109474.P16662804819478937134

`∑[10-a(n-1)]` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A109474.P16662804819478937134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n f1 =>
  10 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109474.P16662804819478937134

namespace A109474

/-- `∑[10-a(n-1)]` -/
def P16662804819478937134.Spec : Prop :=
  ∀ n, P16662804819478937134.a n = A109474 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16662804819478937134.correct : P16662804819478937134.Spec := by
  sequence_tactic Tactics.keepers_merged [A109474] [A109474.P16662804819478937134.f1, A109474.P16662804819478937134.a, A109474.P12010359501026014987.a] []

end A109474

/-! ## A109474.P11052341897566493158

`∑[ogf((1+2x+7x^3)/(1-x^2))]`
-/

namespace A109474.P11052341897566493158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 0, 7] [1, 0, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109474.P11052341897566493158

namespace A109474

/-- `∑[ogf((1+2x+7x^3)/(1-x^2))]` -/
def P11052341897566493158.Spec : Prop :=
  ∀ n, P11052341897566493158.a n = A109474 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11052341897566493158.correct : P11052341897566493158.Spec := by
  sequence_tactic Tactics.keepers_merged [A109474] [A109474.P11052341897566493158.f1, A109474.P11052341897566493158.a, A109474.P12010359501026014987.a] []

end A109474

/-! ## A109474.P2429761946906882621

`10-ceil(-a(n-2))` with `a(0)=1, a(1)=3, a(2)=4`

`ceil` is left out, it is the identity on integers.
-/

namespace A109474.P2429761946906882621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 4] fun n a =>
  10 - (-a (n - 2))

end

end A109474.P2429761946906882621

namespace A109474

/-- `10-ceil(-a(n-2))` -/
def P2429761946906882621.Spec : Prop :=
  ∀ n, P2429761946906882621.a n = A109474 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2429761946906882621.correct : P2429761946906882621.Spec := by
  sequence_tactic Tactics.keepers_merged [A109474] [A109474.P2429761946906882621.a, A109474.P12010359501026014987.a] []

end A109474

/-! ## A109474.P5021288042371192039

`∑[(n+1)²²%xor(3, (n+1)²)]`
-/

namespace A109474.P5021288042371192039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2) ^ 2 % Nat.xor 3 ((n + 1) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109474.P5021288042371192039

namespace A109474

/-- `∑[(n+1)²²%xor(3, (n+1)²)]` -/
def P5021288042371192039.Spec : Prop :=
  ∀ n, (P5021288042371192039.a n : ℤ) = A109474 (n + 1)

end A109474

/-! ## A109474.P10132510162199747690

`∑[A113394(a(n-1))]` with `a(0)=1, a(1)=2`
-/

namespace A109474.P10132510162199747690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  A113394 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109474.P10132510162199747690

namespace A109474

/-- `∑[A113394(a(n-1))]` -/
def P10132510162199747690.Spec : Prop :=
  ∀ n, P10132510162199747690.a n = A109474 (n + 1)

end A109474

/-! ## A109474.P14861470418595546011

`∑[A000032(a(n%2))²]` with `a(0)=1, a(1)=2`
-/

namespace A109474.P14861470418595546011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  A000032 (f1 (n % 2)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109474.P14861470418595546011

namespace A109474

/-- `∑[A000032(a(n%2))²]` -/
def P14861470418595546011.Spec : Prop :=
  ∀ n, P14861470418595546011.a n = A109474 (n + 1)

end A109474

/-! ## A109474.P12588433352060837960

`∑[A000032(a(and(1, n)))²]` with `a(0)=1, a(1)=2`
-/

namespace A109474.P12588433352060837960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  A000032 (f1 (Nat.land 1 n)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109474.P12588433352060837960

namespace A109474

/-- `∑[A000032(a(and(1, n)))²]` -/
def P12588433352060837960.Spec : Prop :=
  ∀ n, P12588433352060837960.a n = A109474 (n + 1)

end A109474

/-! ## A109474.P6647818092063120833

`∑[A000203(a(and(1, n)))²]` with `a(0)=1, a(1)=2`
-/

namespace A109474.P6647818092063120833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  A000203 (f1 (Nat.land 1 n)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109474.P6647818092063120833

namespace A109474

/-- `∑[A000203(a(and(1, n)))²]` -/
def P6647818092063120833.Spec : Prop :=
  ∀ n, P6647818092063120833.a n = A109474 (n + 1)

end A109474

/-! ## A109474.P14522153066502208126

`∑[A068452(a(A000034(n)))]` with `a(0)=1, a(1)=2`
-/

namespace A109474.P14522153066502208126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  A068452 (f1 (A000034 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109474.P14522153066502208126

namespace A109474

/-- `∑[A068452(a(A000034(n)))]` -/
def P14522153066502208126.Spec : Prop :=
  ∀ n, P14522153066502208126.a n = A109474 (n + 1)

end A109474

/-! ## A109474.P4425118594697658484

`A298033(n)-A047470(n+1)`
-/

namespace A109474.P4425118594697658484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298033 n - A047470 (n + 1)

end

end A109474.P4425118594697658484

namespace A109474

/-- `A298033(n)-A047470(n+1)` -/
def P4425118594697658484.Spec : Prop :=
  ∀ n, P4425118594697658484.a n = A109474 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4425118594697658484.correct : P4425118594697658484.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109474] [A109474.P4425118594697658484.a, A109474.P12010359501026014987.a] [A047470, A047470.P3498517498516334625.a, A298033, A298033.P4529416337232328328.a]

end A109474

/-! ## A109474.P12024411009789083562

`A053438(A053438(n)-A040001(n))+n`
-/

namespace A109474.P12024411009789083562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053438 (A053438 n - A040001 n).toNat + (n : ℤ)

end

end A109474.P12024411009789083562

namespace A109474

/-- `A053438(A053438(n)-A040001(n))+n` -/
def P12024411009789083562.Spec : Prop :=
  ∀ n, P12024411009789083562.a n = A109474 (n + 1)

end A109474

/-! ## A109474.P8938459608999858130

`A004277(A004277(n)-A153284(n+1))+n`
-/

namespace A109474.P8938459608999858130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A004277 n - A153284 (n + 1)).toNat + (n : ℤ)

end

end A109474.P8938459608999858130

namespace A109474

/-- `A004277(A004277(n)-A153284(n+1))+n` -/
def P8938459608999858130.Spec : Prop :=
  ∀ n, P8938459608999858130.a n = A109474 (n + 1)

end A109474

/-! ## A109474.P9628394667063203728

`∑[9%A266258(3*n+1)]`
-/

namespace A109474.P9628394667063203728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 9 (A266258 (3 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109474.P9628394667063203728

namespace A109474

/-- `∑[9%A266258(3*n+1)]` -/
def P9628394667063203728.Spec : Prop :=
  ∀ n, P9628394667063203728.a n = A109474 (n + 1)

end A109474

/-!
# A109476: G.f.: 4th root of weight enumerator of [32,21,6] DEC extended BCH code (cf. A010463).

The programs for A109476, there is no canonical definition to state claims against.
-/

/-! ## A109476.P12584651690514897968

`A010463(n)/A001227(A179421(n))`
-/

namespace A109476.P12584651690514897968
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010463 n : ℚ) / (A001227 (A179421 n).toNat : ℚ)

end

end A109476.P12584651690514897968

/-! ## A109476.P2809073564924411107

`A010463(n)/A039996(A279358(n))`
-/

namespace A109476.P2809073564924411107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010463 n : ℚ) / (A039996 (A279358 n).toNat : ℚ)

end

end A109476.P2809073564924411107

/-!
# A109478: G.f.: square root of weight enumerator of [32,11,10] extended BCH code (cf. A109477).

The programs for A109478, there is no canonical definition to state claims against.
-/

/-! ## A109478.P861087604280529922

`A109477(n)/A225538(A119171(n+1))`
-/

namespace A109478.P861087604280529922
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109477 n : ℚ) / (A225538 (A119171 (n + 1)).toNat : ℚ)

end

end A109478.P861087604280529922

/-! ## A109478.P6422496303490764843

`A109477(n)/A179931(A179907(n+1))`
-/

namespace A109478.P6422496303490764843
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109477 n : ℚ) / (A179931 (A179907 (n + 1)).toNat : ℚ)

end

end A109478.P6422496303490764843

/-!
# A109479: Weight enumerator of [64,51,6] extended BCH code.

The programs for A109479, there is no canonical definition to state claims against.
-/

/-! ## A109479.P3506344569430226201

`A060594(A000400(n))*A109480(n)`
-/

namespace A109479.P3506344569430226201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060594 (A000400 n).toNat * A109480 n

end

end A109479.P3506344569430226201

/-! ## A109479.P13561894456636907035

`A034444(A181131(n))*A109480(n)`
-/

namespace A109479.P13561894456636907035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (A181131 n).toNat * A109480 n

end

end A109479.P13561894456636907035

/-!
# A109480: G.f.: 8th root of weight enumerator of [64,51,6] extended BCH code (cf. A109479).

The programs for A109480, there is no canonical definition to state claims against.
-/

/-! ## A109480.P9403674620526297418

`A109479(n)/A034444(A181131(n))`
-/

namespace A109480.P9403674620526297418
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109479 n : ℚ) / (A034444 (A181131 n).toNat : ℚ)

end

end A109480.P9403674620526297418

/-!
# A109481: Weight enumerator of [64,45,8] extended BCH code.

The programs for A109481, there is no canonical definition to state claims against.
-/

/-! ## A109481.P16265397357770167923

`A034444(A085362(n))*A109482(n)`
-/

namespace A109481.P16265397357770167923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (A085362 n).toNat * A109482 n

end

end A109481.P16265397357770167923

/-! ## A109481.P2107983154092962738

`A034444(A109491(n+1))*A109482(n)`
-/

namespace A109481.P2107983154092962738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (A109491 (n + 1)).toNat * A109482 n

end

end A109481.P2107983154092962738

/-! ## A109481.P15717437091315862357

`A000005(A139635(2*n+1))*A109482(n)`
-/

namespace A109481.P15717437091315862357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A139635 (2 * n + 1)).toNat * A109482 n

end

end A109481.P15717437091315862357

/-!
# A109482: G.f.: 8th root of weight enumerator of [64,45,8] extended BCH code (cf. A109481).

The programs for A109482, there is no canonical definition to state claims against.
-/

/-! ## A109482.P4654558989911408360

`A109481(n)/A034444(A085362(n))`
-/

namespace A109482.P4654558989911408360
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109481 n : ℚ) / (A034444 (A085362 n).toNat : ℚ)

end

end A109482.P4654558989911408360

/-! ## A109482.P47521814330635142

`A109481(n)/A299689(A284041(2*n))`
-/

namespace A109482.P47521814330635142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109481 n : ℚ) / (A299689 (A284041 (2 * n)).toNat : ℚ)

end

end A109482.P47521814330635142

/-!
# A109483: Weight enumerator of [64,39,10] extended BCH code.

The programs for A109483, there is no canonical definition to state claims against.
-/

/-! ## A109483.P6035061295583014760

`A109484(n)*A216857(A339027(n))`
-/

namespace A109483.P6035061295583014760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109484 n * A216857 (A339027 n).toNat

end

end A109483.P6035061295583014760

/-! ## A109483.P17785065536542817537

`A061142(A084218(n+1))*A109484(n)`
-/

namespace A109483.P17785065536542817537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (A084218 (n + 1)).toNat * A109484 n

end

end A109483.P17785065536542817537

/-! ## A109483.P13919190735773937577

`A088377(A109490(n+1))*A109484(n)`
-/

namespace A109483.P13919190735773937577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088377 (A109490 (n + 1)).toNat * A109484 n

end

end A109483.P13919190735773937577

/-! ## A109483.P13193278396809751251

`A088377(A109489(n+1))*A109484(n)`
-/

namespace A109483.P13193278396809751251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088377 (A109489 (n + 1)).toNat * A109484 n

end

end A109483.P13193278396809751251

/-!
# A109484: G.f.: 4th root of weight enumerator of [64,39,10] extended BCH code (cf. A109483).

The programs for A109484, there is no canonical definition to state claims against.
-/

/-! ## A109484.P9175782256996993599

`A109483(n)/A320663(A339027(n))`
-/

namespace A109484.P9175782256996993599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109483 n : ℚ) / (A320663 (A339027 n).toNat : ℚ)

end

end A109484.P9175782256996993599

/-! ## A109484.P4384805900217104199

`A109483(n)/A061142(A084218(n+1))`
-/

namespace A109484.P4384805900217104199
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109483 n : ℚ) / (A061142 (A084218 (n + 1)).toNat : ℚ)

end

end A109484.P4384805900217104199

/-! ## A109484.P11817327079594291851

`A109483(n)/A088377(A109490(n+1))`
-/

namespace A109484.P11817327079594291851
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109483 n : ℚ) / (A088377 (A109490 (n + 1)).toNat : ℚ)

end

end A109484.P11817327079594291851

/-! ## A109484.P15127224926582115042

`A109483(n)/A088377(A109489(n+1))`
-/

namespace A109484.P15127224926582115042
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109483 n : ℚ) / (A088377 (A109489 (n + 1)).toNat : ℚ)

end

end A109484.P15127224926582115042

/-!
# A109485: Weight enumerator of [64,36,12] extended BCH code.

The programs for A109485, there is no canonical definition to state claims against.
-/

/-! ## A109485.P8150982864838002075

`A031364(∑[∑[4^n]])`
-/

namespace A109485.P8150982864838002075
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031364 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A109485.P8150982864838002075

/-! ## A109485.P11224133970109939714

`∑{d}[C(A020024(n), n), #]`
-/

namespace A109485.P11224133970109939714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A020024 n).toNat n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A109485.P11224133970109939714

/-! ## A109485.P16418376160362724043

`∑{d}[C(A020069(n), n), #]`
-/

namespace A109485.P16418376160362724043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A020069 n).toNat n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A109485.P16418376160362724043

/-!
# A109486: Weight enumerator of [64,30,14] extended BCH code.

The programs for A109486, there is no canonical definition to state claims against.
-/

/-! ## A109486.P13774633790547055619

`2^n*A151713(round(2^(n-2)))`
-/

namespace A109486.P13774633790547055619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A151713 (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ))).toNat

end

end A109486.P13774633790547055619

/-! ## A109486.P11821255600480907741

`A308136(6+a(n-1))` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=0, a(6)=0`
-/

namespace A109486.P11821255600480907741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0, 0, 0, 0] fun n a =>
  A308136 (6 + a (n - 1)).toNat

end

end A109486.P11821255600480907741

/-! ## A109486.P5736718059166432663

`A349446(A188129(n))`
-/

namespace A109486.P5736718059166432663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349446 (A188129 n).toNat

end

end A109486.P5736718059166432663

/-! ## A109486.P6939269259510286909

`A143312(A143336(n)²)`
-/

namespace A109486.P6939269259510286909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143312 (A143336 n ^ 2).toNat

end

end A109486.P6939269259510286909

/-!
# A109487: Weight enumerator of [64,24,16] extended BCH code.

The programs for A109487, there is no canonical definition to state claims against.
-/

/-! ## A109487.P2552636274525346003

`A109485(n)%A250120(A109490(n+1))`
-/

namespace A109487.P2552636274525346003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A109485 n) (A250120 (A109490 (n + 1)).toNat)

end

end A109487.P2552636274525346003

/-! ## A109487.P12153112661786735686

`A224226(A004006(∑[n]))`
-/

namespace A109487.P12153112661786735686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224226 (A004006 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A109487.P12153112661786735686

/-! ## A109487.P10357083022825643688

`A001726(A130363(n)+n)`
-/

namespace A109487.P10357083022825643688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001726 (A130363 n + (n : ℤ)).toNat

end

end A109487.P10357083022825643688

/-! ## A109487.P12604079812853194038

`abs(Δ[A151988(A151771(n))])`
-/

namespace A109487.P12604079812853194038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151988 (A151771 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A109487.P12604079812853194038

/-! ## A109487.P11388952938144157653

`∑{d}[A276708(A212997(n)), #]`
-/

namespace A109487.P11388952938144157653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276708 (A212997 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A109487.P11388952938144157653

/-!
# A109488: Weight distribution of [64,18,22] extended binary primitive BCH (or XBCH) code.

The programs for A109488, there is no canonical definition to state claims against.
-/

/-! ## A109488.P364280963207221232

`A151722(A004273(n))+A151722(A004277(n))`
-/

namespace A109488.P364280963207221232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151722 (A004273 n).toNat + A151722 (A004277 n).toNat

end

end A109488.P364280963207221232

/-! ## A109488.P11255012828601499350

`A151722(A005843(n))+A151722(A004280(n+1))`
-/

namespace A109488.P11255012828601499350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151722 (A005843 n).toNat + A151722 (A004280 (n + 1)).toNat

end

end A109488.P11255012828601499350

/-! ## A109488.P17901237675448650896

`A151722(A005843(n))+A151722(A004281(n+1))`
-/

namespace A109488.P17901237675448650896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151722 (A005843 n).toNat + A151722 (A004281 (n + 1)).toNat

end

end A109488.P17901237675448650896

/-! ## A109488.P14756748924259151412

`A256754(A028384(n))`
-/

namespace A109488.P14756748924259151412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256754 (A028384 n).toNat

end

end A109488.P14756748924259151412

/-! ## A109488.P3468564336461815880

`A121298(A220461(n+1))`
-/

namespace A109488.P3468564336461815880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121298 (A220461 (n + 1)).toNat

end

end A109488.P3468564336461815880

/-!
# A109489: Value of Product[k/sd(k,2),k=1..n], where sd(k,b) is the sum of the digits of k represented in base b.

The programs for A109489, there is no canonical definition to state claims against.
-/

/-! ## A109489.P17703773159913511872

`∏[(n+1)/∑[1-val(n+1, 2)]]`
-/

namespace A109489.P17703773159913511872
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (SequenceMachineLib.valuation (n + 1) 2 : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109489.P17703773159913511872

/-! ## A109489.P3841769066287844106

`∏[(1+n)/Δ[A000788(n)]]`
-/

namespace A109489.P3841769066287844106
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000788 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (f2 (n + 1) - f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109489.P3841769066287844106

/-! ## A109489.P5901377668771771200

`∏[(n+1)/A000120(n+1)]`
-/

namespace A109489.P5901377668771771200
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A000120 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109489.P5901377668771771200

/-! ## A109489.P2882114315273274724

`∏[(n+1)/A000005(A048896(n))]`
-/

namespace A109489.P2882114315273274724
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A000005 (A048896 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109489.P2882114315273274724

/-! ## A109489.P3823125131444526423

`∏[(n+1)/A001222(A071044(n+1))]`
-/

namespace A109489.P3823125131444526423
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A001222 (A071044 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109489.P3823125131444526423

/-! ## A109489.P5624576586638223255

`∏[(n+1)/A001222(Δ[A006046(n+1)])]`
-/

namespace A109489.P5624576586638223255
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006046 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A001222 (f2 (n + 1) - f2 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109489.P5624576586638223255

/-! ## A109489.P4124686403774574611

`∏[(n+1)/A007895(A107227(n+1))]`
-/

namespace A109489.P4124686403774574611
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A007895 (A107227 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109489.P4124686403774574611

/-!
# A109490: Value of Product[k/sd(k,3),k=1..n], where sd[k,b] is the sum of the digits of k represented in base b.

The programs for A109490, there is no canonical definition to state claims against.
-/

/-! ## A109490.P113686749808398911

`∏[(n+1)/A053735(n+1)]`
-/

namespace A109490.P113686749808398911
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A053735 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109490.P113686749808398911

/-! ## A109490.P980716883555104877

`∏[(n+1)/(n+1-A344853(n+1))]`
-/

namespace A109490.P980716883555104877
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((n + 1 : ℤ) - A344853 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109490.P980716883555104877

/-! ## A109490.P7863969067537637892

`A000027(n+1)/A053735(n+1)*a(n-1)` with `a(0)=1`
-/

namespace A109490.P7863969067537637892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A000027 (n + 1) : ℚ) / (A053735 (n + 1) : ℚ) * a (n - 1)

end

end A109490.P7863969067537637892

/-! ## A109490.P17186469695998546276

`A008611(3*n)/A053735(n+1)*a(n-1)` with `a(0)=1`
-/

namespace A109490.P17186469695998546276
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A008611 (3 * n) : ℚ) / (A053735 (n + 1) : ℚ) * a (n - 1)

end

end A109490.P17186469695998546276

/-! ## A109490.P10699273839742982898

`∏[(n+1)/A007953(A007089(n+1))]`
-/

namespace A109490.P10699273839742982898
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A007953 (A007089 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109490.P10699273839742982898

/-!
# A109491: Value of Product_{k=1..n} sigma(k)/sd(k,2), where sd(k,b) is the sum of the digits of k represented in base b.

The programs for A109491, there is no canonical definition to state claims against.
-/

/-! ## A109491.P17530895077715896926

`∏[A000203(n+1)/A000120(n+1)]`
-/

namespace A109491.P17530895077715896926
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A000120 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109491.P17530895077715896926

/-! ## A109491.P14572582316281832515

`∏[A097012(n+1)/A000120(n+1)]`
-/

namespace A109491.P14572582316281832515
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097012 (n + 1) : ℚ) / (A000120 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109491.P14572582316281832515

/-! ## A109491.P5524518267110855001

`a(n-1)/A000120(n+1)*Δ[A160664(n)]` with `a(0)=1`
-/

namespace A109491.P5524518267110855001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / (A000120 (n + 1) : ℚ) * (f1 (n + 1) - f1 n : ℚ)

end

end A109491.P5524518267110855001

/-! ## A109491.P934762649823809126

`∏[A000203(n+1)/A001222(A071044(n+1))]`
-/

namespace A109491.P934762649823809126
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A001222 (A071044 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109491.P934762649823809126

/-! ## A109491.P1995805060560592598

`∏[A000203(n+1)/(A000788(n+1)-A000788(n))]`
-/

namespace A109491.P1995805060560592598
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A000788 (n + 1) - A000788 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109491.P1995805060560592598

/-!
# A109492: Divisors of 111111.

The programs for A109492, there is no canonical definition to state claims against.
-/

/-! ## A109492.P7612432707686084702

`record[∏{p}[A027892(n+1), #]]`
-/

namespace A109492.P7612432707686084702
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027892 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109492.P7612432707686084702

/-! ## A109492.P4223882195621166122

`∩[A027892(n+1), A197318(n+1)]`
-/

namespace A109492.P4223882195621166122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027892 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197318 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109492.P4223882195621166122

/-! ## A109492.P1143681242668841348

`∩[A113522(n+1), A197318(n+1)]`
-/

namespace A109492.P1143681242668841348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113522 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197318 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109492.P1143681242668841348

/-! ## A109492.P1189252845410609028

`record[gcd(A154549(n+1), A197318(n+1))]`
-/

namespace A109492.P1189252845410609028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A154549 (n + 1)) (A197318 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109492.P1189252845410609028

/-! ## A109492.P11769250946458296094

`record[gcd(A027892(n+1), A154549(3*n+4))]`
-/

namespace A109492.P11769250946458296094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A027892 (n + 1)) (A154549 (3 * n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109492.P11769250946458296094

/-!
# A109493: a(n) = 7^((n^2 - n)/2).

The programs for A109493, the canonical program `A109493.P8508393796559323479` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109493 has offset 0).

The definition of A109493 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109493.P8508393796559323479

`7^C(n, 2)`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109493

/-- `7^C(n, 2)` -/
def P8508393796559323479.Spec : Prop :=
  ∀ n, (P8508393796559323479.a n : ℤ) = A109493 n

theorem P8508393796559323479.correct : P8508393796559323479.Spec := by
  intro n
  simp only [A109493]

end A109493

/-! ## A109493.P5393450948521938996

`7^((n²-n)/2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A109493.P5393450948521938996
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (7 : ℝ) ^ (((n ^ 2 : ℤ) - (n : ℤ) : ℚ) / 2 : ℝ)

end

end A109493.P5393450948521938996

namespace A109493

/-- `7^((n²-n)/2)` -/
def P5393450948521938996.Spec : Prop :=
  ∀ n, P5393450948521938996.a n = (A109493 n : ℝ)

end A109493

/-! ## A109493.P4615325599540571784

`and(7^(∑[n]-n), -1)`
-/

namespace A109493.P4615325599540571784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.roundAway ((7 : ℚ) ^ (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ) : ℤ))) (-1)

end

end A109493.P4615325599540571784

namespace A109493

/-- `and(7^(∑[n]-n), -1)` -/
def P4615325599540571784.Spec : Prop :=
  ∀ n, P4615325599540571784.a n = A109493 n

end A109493

/-! ## A109493.P13387528688181077970

`∏[7*a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A109493.P13387528688181077970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  7 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109493.P13387528688181077970

namespace A109493

/-- `∏[7*a(n-1)]` -/
def P13387528688181077970.Spec : Prop :=
  ∀ n, (P13387528688181077970.a n : ℤ) = A109493 n

end A109493

/-! ## A109493.P7045358117330197061

`∏[ceil(7^((n-1)%18))]`
-/

namespace A109493.P7045358117330197061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(7 : ℚ) ^ (Int.tmod ((n : ℤ) - 1) 18 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A109493.P7045358117330197061

namespace A109493

/-- `∏[ceil(7^((n-1)%18))]` -/
def P7045358117330197061.Spec : Prop :=
  ∀ n, P7045358117330197061.a n = A109493 n

end A109493

/-!
# A109494: Entries in 3-dimensional solid related to Prouhet-Tarry problem.

The programs for A109494, there is no canonical definition to state claims against.
-/

/-! ## A109494.P3864450785429402418

`A007814(xor(30, A365063(n+5)))`
-/

namespace A109494.P3864450785429402418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (Int.xor 30 (A365063 (n + 5))).toNat

end

end A109494.P3864450785429402418

/-! ## A109494.P16428332959738692291

`A045778(A051437(n)+A001844(n))`
-/

namespace A109494.P16428332959738692291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045778 (A051437 n + A001844 n).toNat

end

end A109494.P16428332959738692291

/-! ## A109494.P1735864787080733874

`A089086(A089061(n+1)-A089053(n))`
-/

namespace A109494.P1735864787080733874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089086 (A089061 (n + 1) - A089053 n).toNat

end

end A109494.P1735864787080733874

/-! ## A109494.P16240392337107651950

`gcd(A275734(n), A343577(A330953(n+1)))`
-/

namespace A109494.P16240392337107651950
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A275734 n) (A343577 (A330953 (n + 1)).toNat)

end

end A109494.P16240392337107651950

/-! ## A109494.P8224657176889980651

`A066389(A059268(n)*A241752(n+1)+1)`
-/

namespace A109494.P8224657176889980651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066389 (A059268 n * A241752 (n + 1) + 1).toNat

end

end A109494.P8224657176889980651

/-!
# A109495: Entries in 3-dimensional solid related to Prouhet-Tarry problem.

The programs for A109495, there is no canonical definition to state claims against.
-/

/-! ## A109495.P18174946269598416156

`gcd(A135257(A240735(n)), A186888(n+1))`
-/

namespace A109495.P18174946269598416156
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A135257 (A240735 n).toNat) (A186888 (n + 1))

end

end A109495.P18174946269598416156

/-! ## A109495.P7883608256501732583

`gcd(10, A060502(A151754(n+1)))`
-/

namespace A109495.P7883608256501732583
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 10 (A060502 (A151754 (n + 1)).toNat)

end

end A109495.P7883608256501732583

/-! ## A109495.P13571100804170983080

`gcd(200, A354142(A008277(3*n+5)))`
-/

namespace A109495.P13571100804170983080
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 200 (A354142 (A008277 (3 * n + 5)).toNat)

end

end A109495.P13571100804170983080

/-! ## A109495.P11614635605944730285

`gcd(A023634(A049950(n+1)), A114577(n+1))`
-/

namespace A109495.P11614635605944730285
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A023634 (A049950 (n + 1)).toNat) (A114577 (n + 1))

end

end A109495.P11614635605944730285

/-! ## A109495.P13432178177249674740

`A165011(A298630(n+1)%(A056115(n)+11))`
-/

namespace A109495.P13432178177249674740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165011 (Int.tmod (A298630 (n + 1)) (A056115 n + 11)).toNat

end

end A109495.P13432178177249674740

/-!
# A109496: a(n) is the first integer k for which b(b(...b(n)...))=5, where the transformation b(m), the m-th term of A008474, is taken k-1 times.

The programs for A109496, there is no canonical definition to state claims against.
-/

/-! ## A109496.P12961539114340803275

`1+A250030(n+5)`
-/

namespace A109496.P12961539114340803275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A250030 (n + 5)

end

end A109496.P12961539114340803275

/-! ## A109496.P856085720642632395

`A005496(A250030(n+5))`
-/

namespace A109496.P856085720642632395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005496 (A250030 (n + 5)).toNat

end

end A109496.P856085720642632395

/-!
# A109497: Number of lucky numbers <= n.

The programs for A109497, there is no canonical definition to state claims against.
-/

/-! ## A109497.P2943487331824624174

`∑[A145649(1+n)]`
-/

namespace A109497.P2943487331824624174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145649 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109497.P2943487331824624174

/-! ## A109497.P6463347596455350493

`fp[fp[A260438(n+1)]]`
-/

namespace A109497.P6463347596455350493
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260438 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A109497.P6463347596455350493

/-! ## A109497.P1384018362506777462

`∑[A068309(1+n)%2]`
-/

namespace A109497.P1384018362506777462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A068309 (1 + n)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109497.P1384018362506777462

/-! ## A109497.P3265380468261653977

`∑[A257690(1+n)%2]`
-/

namespace A109497.P3265380468261653977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257690 (1 + n)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109497.P3265380468261653977

/-! ## A109497.P7407345097367667077

`∑[A257725(1+n)%2]`
-/

namespace A109497.P7407345097367667077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257725 (1 + n)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109497.P7407345097367667077

/-! ## A109497.P8717092657391773083

`∑[and(1, A068309(n+1))]`
-/

namespace A109497.P8717092657391773083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A068309 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109497.P8717092657391773083

/-! ## A109497.P3237088980027180038

`fp[A000959(n+1)-1]`
-/

namespace A109497.P3237088980027180038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A109497.P3237088980027180038

/-! ## A109497.P9094724909749112610

`∑[floor(acot(A260437(n+1)))]`
-/

namespace A109497.P9094724909749112610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A260437 (n + 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109497.P9094724909749112610

/-! ## A109497.P1266736285970924124

`∑[floor(acot(A264940(n+1)))]`
-/

namespace A109497.P1266736285970924124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A264940 (n + 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109497.P1266736285970924124

/-! ## A109497.P10317282616697951502

`∑[round(acot(A260429(n+1)))]`
-/

namespace A109497.P10317282616697951502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (A260429 (n + 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109497.P10317282616697951502

/-! ## A109497.P16736203866870529018

`∑[C(2, A265859(n+1)+2)]`
-/

namespace A109497.P16736203866870529018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A265859 (n + 1) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109497.P16736203866870529018

/-! ## A109497.P8892562344728241562

`∑[C(A260438(n+1), A264940(n+1))]`
-/

namespace A109497.P8892562344728241562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A260438 (n + 1)).toNat (A264940 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109497.P8892562344728241562

/-!
# A109498: Number of closed walks of length 2n on the Heawood graph from a given node.

The programs for A109498, the canonical program `A109498.P863351859261548879` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109498 has offset 0).

The definition of A109498 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109498.P12421074290089665066

`ogf((1-8x)/(1-11x+18x^2))`
-/

namespace A109498.P12421074290089665066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -8] [1, -11, 18] n

end

end A109498.P12421074290089665066

namespace A109498

/-- `ogf((1-8x)/(1-11x+18x^2))` -/
def P12421074290089665066.Spec : Prop :=
  ∀ n, P12421074290089665066.a n = A109498 n

/-- Found by the tactic `generating_function`. -/
theorem P12421074290089665066.correct : P12421074290089665066.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A109498, Nat.add_sub_cancel, A109498.P12421074290089665066.a, A109498.P863351859261548879.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A109498

/-! ## A109498.P863351859261548879

`11*a(n-1)-18*a(n-2)` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109498

/-- `11*a(n-1)-18*a(n-2)` -/
def P863351859261548879.Spec : Prop :=
  ∀ n, P863351859261548879.a n = A109498 n

theorem P863351859261548879.correct : P863351859261548879.Spec := by
  intro n
  simp only [A109498]

end A109498

/-! ## A109498.P2733790840044730560

`(9^n+6*2^n)/7`
-/

namespace A109498.P2733790840044730560
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 ^ n + 6 * 2 ^ n : ℚ) / 7

end

end A109498.P2733790840044730560

namespace A109498

/-- `(9^n+6*2^n)/7` -/
def P2733790840044730560.Spec : Prop :=
  ∀ n, P2733790840044730560.a n = (A109498 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P2733790840044730560.correct : P2733790840044730560.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A109498, Nat.add_sub_cancel, A109498.P2733790840044730560.a, A109498.P863351859261548879.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A109498, Nat.add_sub_cancel, A109498.P2733790840044730560.a, A109498.P863351859261548879.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A109498

/-! ## A109498.P1040286330833634262

`3*(3*a(n-1)-2^n)` with `a(0)=1`
-/

namespace A109498.P1040286330833634262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * (3 * a (n - 1) - (2 ^ n : ℤ))

end

end A109498.P1040286330833634262

namespace A109498

/-- `3*(3*a(n-1)-2^n)` -/
def P1040286330833634262.Spec : Prop :=
  ∀ n, P1040286330833634262.a n = A109498 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1040286330833634262.correct : P1040286330833634262.Spec := by
  sequence_tactic Tactics.keepers_merged [A109498] [A109498.P1040286330833634262.a, A109498.P863351859261548879.a] []

end A109498

/-! ## A109498.P14961900981058252079

`9^(n-1)+a(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A109498.P14961900981058252079
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (9 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + a (n - 1) + a (n - 1)

end

end A109498.P14961900981058252079

namespace A109498

/-- `9^(n-1)+a(n-1)+a(n-1)` -/
def P14961900981058252079.Spec : Prop :=
  ∀ n, P14961900981058252079.a n = (A109498 n : ℚ)

end A109498

/-! ## A109498.P9884718567853888732

`9*a(n-1)-A007283(n)` with `a(0)=1`
-/

namespace A109498.P9884718567853888732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  9 * a (n - 1) - A007283 n

end

end A109498.P9884718567853888732

namespace A109498

/-- `9*a(n-1)-A007283(n)` -/
def P9884718567853888732.Spec : Prop :=
  ∀ n, P9884718567853888732.a n = A109498 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9884718567853888732.correct : P9884718567853888732.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109498] [A109498.P9884718567853888732.a, A109498.P863351859261548879.a] [A007283, A007283.P7218590649391847614.a]

end A109498

/-! ## A109498.P13906217151286404429

`A138017(A004277(n))`
-/

namespace A109498.P13906217151286404429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138017 (A004277 n).toNat

end

end A109498.P13906217151286404429

namespace A109498

/-- `A138017(A004277(n))` -/
def P13906217151286404429.Spec : Prop :=
  ∀ n, P13906217151286404429.a n = A109498 n

end A109498

/-! ## A109498.P16433004888696595239

`A038754(2*n+1)²-A135247(2*n+1)`
-/

namespace A109498.P16433004888696595239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 (2 * n + 1) ^ 2 - A135247 (2 * n + 1)

end

end A109498.P16433004888696595239

namespace A109498

/-- `A038754(2*n+1)²-A135247(2*n+1)` -/
def P16433004888696595239.Spec : Prop :=
  ∀ n, P16433004888696595239.a n = A109498 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16433004888696595239.correct : P16433004888696595239.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A109498] [A109498.P16433004888696595239.a, A109498.P863351859261548879.a] [A038754, A038754.P7116722868587840909.a, A135247, A135247.P7324931491348887505.a]

end A109498

/-!
# A109499: Number of closed walks of length n on the complete graph on 5 nodes from a given node.

The programs for A109499, the canonical program `A109499.P18045234166101199822` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109499 has offset 0).

The definition of A109499 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109499.P12664636383845902722

`ogf((1-3x)/(1-3x-4x^2))`
-/

namespace A109499.P12664636383845902722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, -3, -4] n

end

end A109499.P12664636383845902722

namespace A109499

/-- `ogf((1-3x)/(1-3x-4x^2))` -/
def P12664636383845902722.Spec : Prop :=
  ∀ n, P12664636383845902722.a n = A109499 n

/-- Found by the tactic `generating_function`. -/
theorem P12664636383845902722.correct : P12664636383845902722.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A109499, Nat.add_sub_cancel, A109499.P12664636383845902722.a, A109499.P18045234166101199822.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A109499

/-! ## A109499.P18045234166101199822

`3*a(n-1)+4*a(n-2)` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109499

/-- `3*a(n-1)+4*a(n-2)` -/
def P18045234166101199822.Spec : Prop :=
  ∀ n, (P18045234166101199822.a n : ℤ) = A109499 n

theorem P18045234166101199822.correct : P18045234166101199822.Spec := by
  intro n
  simp only [A109499]

end A109499

/-! ## A109499.P7438421170743379351

`(4^n+4*(-1)^n)/5`
-/

namespace A109499.P7438421170743379351
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 ^ n : ℤ) + 4 * (-1) ^ n : ℚ) / 5

end

end A109499.P7438421170743379351

namespace A109499

/-- `(4^n+4*(-1)^n)/5` -/
def P7438421170743379351.Spec : Prop :=
  ∀ n, P7438421170743379351.a n = (A109499 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7438421170743379351.correct : P7438421170743379351.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A109499, Nat.add_sub_cancel, A109499.P7438421170743379351.a, A109499.P18045234166101199822.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A109499, Nat.add_sub_cancel, A109499.P7438421170743379351.a, A109499.P18045234166101199822.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A109499

/-! ## A109499.P9527337759437291511

`4^(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A109499.P9527337759437291511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - a (n - 1)

end

end A109499.P9527337759437291511

namespace A109499

/-- `4^(n-1)-a(n-1)` -/
def P9527337759437291511.Spec : Prop :=
  ∀ n, P9527337759437291511.a n = (A109499 n : ℚ)

end A109499

/-! ## A109499.P14413140646997000778

`4*(a(n-1)+xor(1, n)-n)` with `a(0)=1`
-/

namespace A109499.P14413140646997000778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  4 * (a (n - 1) + ((Nat.xor 1 n : ℤ) - (n : ℤ)))

end

end A109499.P14413140646997000778

namespace A109499

/-- `4*(a(n-1)+xor(1, n)-n)` -/
def P14413140646997000778.Spec : Prop :=
  ∀ n, P14413140646997000778.a n = A109499 n

end A109499

/-! ## A109499.P13510352759423693539

`4*(gcd(3, a(n-1))-(2-a(n-1)))` with `a(0)=1`
-/

namespace A109499.P13510352759423693539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  4 * ((Int.gcd 3 (a (n - 1)) : ℤ) - (2 - a (n - 1)))

end

end A109499.P13510352759423693539

namespace A109499

/-- `4*(gcd(3, a(n-1))-(2-a(n-1)))` -/
def P13510352759423693539.Spec : Prop :=
  ∀ n, P13510352759423693539.a n = A109499 n

end A109499

/-! ## A109499.P14864412595866137013

`a(n-2)-4*(a(n-3)-a(n-1))` with `a(0)=1, a(1)=0, a(2)=4`
-/

namespace A109499.P14864412595866137013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 4] fun n a =>
  a (n - 2) - 4 * (a (n - 3) - a (n - 1))

end

end A109499.P14864412595866137013

namespace A109499

/-- `a(n-2)-4*(a(n-3)-a(n-1))` -/
def P14864412595866137013.Spec : Prop :=
  ∀ n, P14864412595866137013.a n = A109499 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14864412595866137013.correct : P14864412595866137013.Spec := by
  sequence_tactic Tactics.keepers_merged [A109499] [A109499.P14864412595866137013.a, A109499.P18045234166101199822.a] []

end A109499

/-! ## A109499.P12344663552529960967

`Δ[A365103(n)]`
-/

namespace A109499.P12344663552529960967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365103 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109499.P12344663552529960967

namespace A109499

/-- `Δ[A365103(n)]` -/
def P12344663552529960967.Spec : Prop :=
  ∀ n, P12344663552529960967.a n = A109499 n

end A109499

/-! ## A109499.P8052335668823145423

`abs(2-A166114(n))`
-/

namespace A109499.P8052335668823145423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A166114 n|

end

end A109499.P8052335668823145423

namespace A109499

/-- `abs(2-A166114(n))` -/
def P8052335668823145423.Spec : Prop :=
  ∀ n, P8052335668823145423.a n = A109499 n

end A109499

/-! ## A109499.P9411900916634089903

`Δ[A115851(2*n)]`
-/

namespace A109499.P9411900916634089903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115851 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109499.P9411900916634089903

namespace A109499

/-- `Δ[A115851(2*n)]` -/
def P9411900916634089903.Spec : Prop :=
  ∀ n, P9411900916634089903.a n = A109499 n

end A109499

/-! ## A109499.P12326948058013537327

`Δ[A180343(2*n)]`
-/

namespace A109499.P12326948058013537327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180343 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109499.P12326948058013537327

namespace A109499

/-- `Δ[A180343(2*n)]` -/
def P12326948058013537327.Spec : Prop :=
  ∀ n, P12326948058013537327.a n = A109499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12326948058013537327.correct : P12326948058013537327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109499] [A109499.P12326948058013537327.f1, A109499.P12326948058013537327.a, A109499.P18045234166101199822.a] [A180343, A180343.P7415557290983709127.a]

end A109499

/-! ## A109499.P14504002858973675872

`Δ[A181586(2*n)]`
-/

namespace A109499.P14504002858973675872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181586 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109499.P14504002858973675872

namespace A109499

/-- `Δ[A181586(2*n)]` -/
def P14504002858973675872.Spec : Prop :=
  ∀ n, P14504002858973675872.a n = A109499 n

end A109499

/-! ## A109499.P226221464812581015

`∑{#}[n, C(n, #)*A232015(#)]`
-/

namespace A109499.P226221464812581015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A232015 k

end

end A109499.P226221464812581015

namespace A109499

/-- `∑{#}[n, C(n, #)*A232015(#)]` -/
def P226221464812581015.Spec : Prop :=
  ∀ n, P226221464812581015.a n = A109499 n

end A109499

/-! ## A109499.P13087389615999297

`floor(A117575(2*n)²-a(n-1))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A109499.P13087389615999297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A117575 (2 * n) ^ 2 - a (n - 1)

end

end A109499.P13087389615999297

namespace A109499

/-- `floor(A117575(2*n)²-a(n-1))` -/
def P13087389615999297.Spec : Prop :=
  ∀ n, P13087389615999297.a n = A109499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13087389615999297.correct : P13087389615999297.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109499] [A109499.P13087389615999297.a, A109499.P18045234166101199822.a] [A117575, A117575.P11814477519358667599.a]

end A109499

/-! ## A109499.P2522634323519297907

`A033999(n)+A015521(n)`
-/

namespace A109499.P2522634323519297907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n + A015521 n

end

end A109499.P2522634323519297907

namespace A109499

/-- `A033999(n)+A015521(n)` -/
def P2522634323519297907.Spec : Prop :=
  ∀ n, P2522634323519297907.a n = A109499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2522634323519297907.correct : P2522634323519297907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109499] [A109499.P2522634323519297907.a, A109499.P18045234166101199822.a] [A015521, A015521.P14492886075719711219.a, A033999, A033999.P17703899380244199787.a]

end A109499

/-! ## A109499.P7979472482169233161

`A095929(n)-A175395(n)`
-/

namespace A109499.P7979472482169233161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095929 n - A175395 n

end

end A109499.P7979472482169233161

namespace A109499

/-- `A095929(n)-A175395(n)` -/
def P7979472482169233161.Spec : Prop :=
  ∀ n, P7979472482169233161.a n = A109499 n

end A109499

/-! ## A109499.P13165410672062402495

`A365103(n+1)-A365103(n)`
-/

namespace A109499.P13165410672062402495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365103 (n + 1) - A365103 n

end

end A109499.P13165410672062402495

namespace A109499

/-- `A365103(n+1)-A365103(n)` -/
def P13165410672062402495.Spec : Prop :=
  ∀ n, P13165410672062402495.a n = A109499 n

end A109499

/-! ## A109499.P11288395062830214712

`A056594(2*n)+A015521(n)`
-/

namespace A109499.P11288395062830214712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (2 * n) + A015521 n

end

end A109499.P11288395062830214712

namespace A109499

/-- `A056594(2*n)+A015521(n)` -/
def P11288395062830214712.Spec : Prop :=
  ∀ n, P11288395062830214712.a n = A109499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11288395062830214712.correct : P11288395062830214712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109499] [A109499.P11288395062830214712.a, A109499.P18045234166101199822.a] [A015521, A015521.P14492886075719711219.a, A056594, A056594.P16236062631889685808.a]

end A109499

/-! ## A109499.P2249484059926642779

`A101455(2*n+1)+A015521(n)`
-/

namespace A109499.P2249484059926642779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101455 (2 * n + 1) + A015521 n

end

end A109499.P2249484059926642779

namespace A109499

/-- `A101455(2*n+1)+A015521(n)` -/
def P2249484059926642779.Spec : Prop :=
  ∀ n, P2249484059926642779.a n = A109499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2249484059926642779.correct : P2249484059926642779.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109499] [A109499.P2249484059926642779.a, A109499.P18045234166101199822.a] [A015521, A015521.P14492886075719711219.a, A101455, A101455.P5149011412417872844.a]

end A109499

/-! ## A109499.P3095598366259263456

`Δ[A161204(2*n)+A131800(2*n)]`
-/

namespace A109499.P3095598366259263456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161204 (2 * n) + A131800 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109499.P3095598366259263456

namespace A109499

/-- `Δ[A161204(2*n)+A131800(2*n)]` -/
def P3095598366259263456.Spec : Prop :=
  ∀ n, P3095598366259263456.a n = A109499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3095598366259263456.correct : P3095598366259263456.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109499] [A109499.P3095598366259263456.f1, A109499.P3095598366259263456.a, A109499.P18045234166101199822.a] [A131800, A131800.P15183140047121067424.a, A161204, A161204.P7572225781243277688.a]

end A109499

