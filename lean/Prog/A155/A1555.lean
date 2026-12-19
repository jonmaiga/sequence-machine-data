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
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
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
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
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
import Seq.B001.C010
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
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
import Seq.B006.C002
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
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A155500: Numbers of form x^2+40y^2 with positive x,y.

The programs for A155500, there is no canonical definition to state claims against.
-/

/-! ## A155500.P3912703393473955046

`eq[and(2, n)+2, A043562(A317641(n)²)]`
-/

namespace A155500.P3912703393473955046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043562 (A317641 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A155500.P3912703393473955046

/-! ## A155500.P4948120275736735337

`eq[xor(n, n+2)+2, A000005(A317641(n)+2)]`
-/

namespace A155500.P4948120275736735337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + 2) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A317641 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A155500.P4948120275736735337

/-! ## A155500.P3983768220506703647

`eq[A133872(n), A225152(A317641(n))]`
-/

namespace A155500.P3983768220506703647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133872 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225152 (A317641 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155500.P3983768220506703647

/-! ## A155500.P8432268298143846406

`lt[A141310(A008619(n)), A317641(n)]`
-/

namespace A155500.P8432268298143846406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (A008619 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317641 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A155500.P8432268298143846406

/-! ## A155500.P182011036900064585

`eq[A053390(n+1), A326852(A317641(n)+2)]`
-/

namespace A155500.P182011036900064585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053390 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326852 (A317641 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155500.P182011036900064585

/-! ## A155500.P17049738448531332742

`eq[A043562(A317641(n)²)+n+1, A256008(n+1)]`
-/

namespace A155500.P17049738448531332742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043562 (A317641 n ^ 2).toNat + (n + 1 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256008 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155500.P17049738448531332742

/-! ## A155500.P12548200498697183505

`filter[A155505(n+1), A014577(#)]`
-/

namespace A155500.P12548200498697183505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A014577 (f1 j).toNat = 1) n)

end

end A155500.P12548200498697183505

/-! ## A155500.P4202799399607072201

`filter[A155505(n+1), A133872(#)]`
-/

namespace A155500.P4202799399607072201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A133872 (f1 j).toNat = 1) n)

end

end A155500.P4202799399607072201

/-! ## A155500.P9135293731559065297

`filter[A155505(n+1), A152822(#)]`
-/

namespace A155500.P9135293731559065297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A152822 (f1 j).toNat = 1) n)

end

end A155500.P9135293731559065297

/-! ## A155500.P8095242251324301791

`filter[A155505(n+1), A164056(#)]`
-/

namespace A155500.P8095242251324301791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A164056 (f1 j).toNat = 1) n)

end

end A155500.P8095242251324301791

/-!
# A155501: Numbers n such that n^2 is of form x^2+40y^2 with positive x,y.

The programs for A155501, there is no canonical definition to state claims against.
-/

/-! ## A155501.P12682924435070535875

`lt[2, A317641(n²)]`
-/

namespace A155501.P12682924435070535875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317641 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A155501.P12682924435070535875

/-! ## A155501.P14681007707104892074

`lt[2, A317641(n*n)-1]`
-/

namespace A155501.P14681007707104892074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317641 (n * n) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A155501.P14681007707104892074

/-! ## A155501.P374649671155510883

`lt[6, A103606(A317641(n*n))]`
-/

namespace A155501.P374649671155510883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103606 (A317641 (n * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A155501.P374649671155510883

/-! ## A155501.P11204897991440607499

`lt[6, A228235(A317641(n*n)+1)]`
-/

namespace A155501.P11204897991440607499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228235 (A317641 (n * n) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A155501.P11204897991440607499

/-! ## A155501.P16996602916449440375

`lt[0, A216579((A000007(n)+1+n)²)]+1`
-/

namespace A155501.P16996602916449440375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216579 ((A000007 n + 1 + (n : ℤ)) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A155501.P16996602916449440375

/-!
# A155504: Numbers of the form (3h+1)*3^(k+1) listed in increasing order.

The programs for A155504, the canonical program `A155504.P17724621203955050664` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155504 has offset 1).

The definition of A155504 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155504.P17724621203955050664

`3*A026225(1+n)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A155504

/-- `3*A026225(1+n)` -/
def P17724621203955050664.Spec : Prop :=
  ∀ n, P17724621203955050664.a n = A155504 (n + 1)

theorem P17724621203955050664.correct : P17724621203955050664.Spec := by
  intro n
  simp only [A155504, Nat.add_sub_cancel]

end A155504

/-! ## A155504.P11355992695650809462

`∑[3*A026141(n+2)]`
-/

namespace A155504.P11355992695650809462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A026141 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155504.P11355992695650809462

namespace A155504

/-- `∑[3*A026141(n+2)]` -/
def P11355992695650809462.Spec : Prop :=
  ∀ n, P11355992695650809462.a n = A155504 (n + 1)

end A155504

/-! ## A155504.P10109080669636322941

`3*(A026141(n+2)+A026140(n+1))`
-/

namespace A155504.P10109080669636322941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A026141 (n + 2) + A026140 (n + 1))

end

end A155504.P10109080669636322941

namespace A155504

/-- `3*(A026141(n+2)+A026140(n+1))` -/
def P10109080669636322941.Spec : Prop :=
  ∀ n, P10109080669636322941.a n = A155504 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10109080669636322941.correct : P10109080669636322941.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155504] [A155504.P10109080669636322941.a, A155504.P17724621203955050664.a] [A026140, A026140.P6842947642768268072.f1, A026140.P6842947642768268072.a, A026141, A026141.P6698721252845057780.a, A026225, A026225.P18152359124507789956.f1, A026225.P18152359124507789956.a, A026227, A026227.P12938836821948586418.a, A026179, A026179.P13758716021262076600.f1, A026179.P13758716021262076600.a]

end A155504

/-! ## A155504.P16438408864466992641

`3*(A026139(n+1)+A026141(n+2)-A026138(n+1))`
-/

namespace A155504.P16438408864466992641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A026139 (n + 1) + (A026141 (n + 2) - A026138 (n + 1)))

end

end A155504.P16438408864466992641

namespace A155504

/-- `3*(A026139(n+1)+A026141(n+2)-A026138(n+1))` -/
def P16438408864466992641.Spec : Prop :=
  ∀ n, P16438408864466992641.a n = A155504 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16438408864466992641.correct : P16438408864466992641.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155504] [A155504.P16438408864466992641.a, A155504.P17724621203955050664.a] [A026138, A026138.P1780830098618766685.a, A026139, A026139.P5835568019489651600.a, A026141, A026141.P6698721252845057780.a, A026225, A026225.P18152359124507789956.f1, A026225.P18152359124507789956.a, A026140, A026140.P6842947642768268072.f1, A026140.P6842947642768268072.a, A026227, A026227.P12938836821948586418.a, A026179, A026179.P13758716021262076600.f1, A026179.P13758716021262076600.a]

end A155504

/-! ## A155504.P5979607671039613231

`A026224(n+2)-1`
-/

namespace A155504.P5979607671039613231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026224 (n + 2) - 1

end

end A155504.P5979607671039613231

namespace A155504

/-- `A026224(n+2)-1` -/
def P5979607671039613231.Spec : Prop :=
  ∀ n, P5979607671039613231.a n = A155504 (n + 1)

end A155504

/-! ## A155504.P1549238707102464665

`A026228(2+n)-2`
-/

namespace A155504.P1549238707102464665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026228 (2 + n) - 2

end

end A155504.P1549238707102464665

namespace A155504

/-- `A026228(2+n)-2` -/
def P1549238707102464665.Spec : Prop :=
  ∀ n, P1549238707102464665.a n = A155504 (n + 1)

end A155504

/-! ## A155504.P7609541517164002374

`3*A026140(2+n)`
-/

namespace A155504.P7609541517164002374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A026140 (2 + n)

end

end A155504.P7609541517164002374

namespace A155504

/-- `3*A026140(2+n)` -/
def P7609541517164002374.Spec : Prop :=
  ∀ n, P7609541517164002374.a n = A155504 (n + 1)

end A155504

/-! ## A155504.P11747293948227638771

`3*(A026138(n+2)-1)`
-/

namespace A155504.P11747293948227638771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A026138 (n + 2) - 1)

end

end A155504.P11747293948227638771

namespace A155504

/-- `3*(A026138(n+2)-1)` -/
def P11747293948227638771.Spec : Prop :=
  ∀ n, P11747293948227638771.a n = A155504 (n + 1)

end A155504

/-! ## A155504.P11115323093937892365

`∑[3*Δ[A026138(n+1)]]`
-/

namespace A155504.P11115323093937892365
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026138 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155504.P11115323093937892365

namespace A155504

/-- `∑[3*Δ[A026138(n+1)]]` -/
def P11115323093937892365.Spec : Prop :=
  ∀ n, P11115323093937892365.a n = A155504 (n + 1)

end A155504

/-! ## A155504.P15078578881550458177

`A026139(n+2)+A026140(n+2)-1`
-/

namespace A155504.P15078578881550458177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026139 (n + 2) + (A026140 (n + 2) - 1)

end

end A155504.P15078578881550458177

namespace A155504

/-- `A026139(n+2)+A026140(n+2)-1` -/
def P15078578881550458177.Spec : Prop :=
  ∀ n, P15078578881550458177.a n = A155504 (n + 1)

end A155504

/-! ## A155504.P16171399145117801089

`A026138(n+2)+A026139(n+2)-2`
-/

namespace A155504.P16171399145117801089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026138 (n + 2) + (A026139 (n + 2) - 2)

end

end A155504.P16171399145117801089

namespace A155504

/-- `A026138(n+2)+A026139(n+2)-2` -/
def P16171399145117801089.Spec : Prop :=
  ∀ n, P16171399145117801089.a n = A155504 (n + 1)

end A155504

/-! ## A155504.P1446258228038787001

`3*(A026168(n+3)-2)`
-/

namespace A155504.P1446258228038787001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A026168 (n + 3) - 2)

end

end A155504.P1446258228038787001

namespace A155504

/-- `3*(A026168(n+3)-2)` -/
def P1446258228038787001.Spec : Prop :=
  ∀ n, P1446258228038787001.a n = A155504 (n + 1)

end A155504

/-! ## A155504.P18252784213480752942

`3*record[A026182(n+2)-1]`
-/

namespace A155504.P18252784213480752942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026182 (n + 2) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155504.P18252784213480752942

namespace A155504

/-- `3*record[A026182(n+2)-1]` -/
def P18252784213480752942.Spec : Prop :=
  ∀ n, P18252784213480752942.a n = A155504 (n + 1)

end A155504

/-! ## A155504.P17960511917815156287

`record[A026215(n+1)+1+n]`
-/

namespace A155504.P17960511917815156287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026215 (n + 1) + 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155504.P17960511917815156287

namespace A155504

/-- `record[A026215(n+1)+1+n]` -/
def P17960511917815156287.Spec : Prop :=
  ∀ n, P17960511917815156287.a n = A155504 (n + 1)

end A155504

/-! ## A155504.P12100665815789099133

`A008486(A026225(n+1))`
-/

namespace A155504.P12100665815789099133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A026225 (n + 1)).toNat

end

end A155504.P12100665815789099133

namespace A155504

/-- `A008486(A026225(n+1))` -/
def P12100665815789099133.Spec : Prop :=
  ∀ n, P12100665815789099133.a n = A155504 (n + 1)

end A155504

/-! ## A155504.P17302652475192084941

`record[A026136(n+2)+n]`
-/

namespace A155504.P17302652475192084941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026136 (n + 2) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155504.P17302652475192084941

namespace A155504

/-- `record[A026136(n+2)+n]` -/
def P17302652475192084941.Spec : Prop :=
  ∀ n, P17302652475192084941.a n = A155504 (n + 1)

end A155504

/-! ## A155504.P11756423822214337564

`A016777(eq[1, A189673(n+1)])-1`
-/

namespace A155504.P11756423822214337564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189673 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) - 1

end

end A155504.P11756423822214337564

namespace A155504

/-- `A016777(eq[1, A189673(n+1)])-1` -/
def P11756423822214337564.Spec : Prop :=
  ∀ n, P11756423822214337564.a n = A155504 (n + 1)

end A155504

/-! ## A155504.P12945942357722057798

`∩[A008585(n), A026225(n+1)]`
-/

namespace A155504.P12945942357722057798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026225 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155504.P12945942357722057798

namespace A155504

/-- `∩[A008585(n), A026225(n+1)]` -/
def P12945942357722057798.Spec : Prop :=
  ∀ n, (P12945942357722057798.a n : ℤ) = A155504 (n + 1)

end A155504

/-! ## A155504.P905892781778088618

`A026225(A026225(n+1)+n+1)`
-/

namespace A155504.P905892781778088618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026225 (A026225 (n + 1) + (n + 1 : ℤ)).toNat

end

end A155504.P905892781778088618

namespace A155504

/-- `A026225(A026225(n+1)+n+1)` -/
def P905892781778088618.Spec : Prop :=
  ∀ n, P905892781778088618.a n = A155504 (n + 1)

end A155504

/-! ## A155504.P5923924685160725477

`A026140(A026138(n+2)+n+1)`
-/

namespace A155504.P5923924685160725477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026140 (A026138 (n + 2) + (n + 1 : ℤ)).toNat

end

end A155504.P5923924685160725477

namespace A155504

/-- `A026140(A026138(n+2)+n+1)` -/
def P5923924685160725477.Spec : Prop :=
  ∀ n, P5923924685160725477.a n = A155504 (n + 1)

end A155504

/-!
# A155505: Numbers k such that k^3 is of form x^2+40y^2 with positive x,y.

The programs for A155505, there is no canonical definition to state claims against.
-/

/-! ## A155505.P17077226523248597095

`lt[A080040(A160467(n+1)), A317641(n)]`
-/

namespace A155505.P17077226523248597095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080040 (A160467 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317641 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A155505.P17077226523248597095

/-! ## A155505.P743961244421172407

`∩[A004773(n), A216580(n+1)]`
-/

namespace A155505.P743961244421172407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004773 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216580 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155505.P743961244421172407

/-! ## A155505.P439385248348207382

`∩[A004775(n+1), A216580(n+1)]`
-/

namespace A155505.P439385248348207382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004775 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216580 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155505.P439385248348207382

/-! ## A155505.P1645561374392894921

`∩[A047412(n+1), A216580(n+1)]`
-/

namespace A155505.P1645561374392894921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047412 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216580 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155505.P1645561374392894921

/-! ## A155505.P15630811075885865063

`∩[A047513(n+1), A216580(n+1)]`
-/

namespace A155505.P15630811075885865063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216580 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155505.P15630811075885865063

/-!
# A155506: An eigensequence of the (L)-sieve transform (LST); LST(A)=A/2.

The programs for A155506, there is no canonical definition to state claims against.
-/

/-! ## A155506.P5725973338099148675

`2*(A199085(A187829(n+1))+n)`
-/

namespace A155506.P5725973338099148675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A199085 (A187829 (n + 1)).toNat + (n : ℤ))

end

end A155506.P5725973338099148675

/-! ## A155506.P3228985565213576667

`∑[A279891(A245636((n+1)*Δ[n^3]))]`
-/

namespace A155506.P3228985565213576667
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279891 (A245636 ((n + 1 : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155506.P3228985565213576667

/-! ## A155506.P13329588390373308951

`A004275(A199085(n+1)+A187829(n+1))`
-/

namespace A155506.P13329588390373308951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A199085 (n + 1) + A187829 (n + 1)).toNat

end

end A155506.P13329588390373308951

/-! ## A155506.P16267273480502643501

`∑[∑[and(2, A134032(3*n+5))]]`
-/

namespace A155506.P16267273480502643501
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A134032 (3 * n + 5))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155506.P16267273480502643501

/-! ## A155506.P641882011958390217

`2*(A199085(A077168(n))+n)`
-/

namespace A155506.P641882011958390217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A199085 (A077168 n).toNat + (n : ℤ))

end

end A155506.P641882011958390217

/-!
# A155507: Emirps with digits 1 and 9 only.

The programs for A155507, there is no canonical definition to state claims against.
-/

/-! ## A155507.P2881319386862053280

`∪[A155508(n+1), A155509(n+1)]`
-/

namespace A155507.P2881319386862053280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155508 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155509 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A155507.P2881319386862053280

/-!
# A155508: Lesser of emirps (pairs) with digits 1 and 9 only.

The programs for A155508, there is no canonical definition to state claims against.
-/

/-! ## A155508.P12296096515644461690

`A155507(lt[A006567(n+1), A350633(2*(n+1))])`
-/

namespace A155508.P12296096515644461690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350633 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155507 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A155508.P12296096515644461690

/-! ## A155508.P621159290924952048

`p?[A057021(n+1)+A155507(n+1)-1]`
-/

namespace A155508.P621159290924952048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057021 (n + 1) + (A155507 (n + 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155508.P621159290924952048

/-!
# A155509: Larger of emirps (pairs) with digits 1 and 9 only.

The programs for A155509, there is no canonical definition to state claims against.
-/

/-! ## A155509.P2387674553645633676

`p?[A155507(n+1)+18]-18`
-/

namespace A155509.P2387674553645633676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155507 (n + 1) + 18

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 18

end

end A155509.P2387674553645633676

/-!
# A155510: Possible cardinalities of the set of all k-th powers of the order n permutations, where k and n are some positive integers.

The programs for A155510, there is no canonical definition to state claims against.
-/

/-! ## A155510.P9409594026601811028

`record[and(A033172(n+4), A167973(n+1))]`
-/

namespace A155510.P9409594026601811028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033172 (n + 4)) (A167973 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155510.P9409594026601811028

/-! ## A155510.P16947646926533653673

`record[A002260(n+1)*A194965(A050446(n))]`
-/

namespace A155510.P16947646926533653673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A194965 (A050446 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155510.P16947646926533653673

/-!
# A155512: Emirps with digits 0 and 1 only.

The programs for A155512, there is no canonical definition to state claims against.
-/

/-! ## A155512.P16766083559792089723

`∪[A155513(n+1), A155514(n+1)]`
-/

namespace A155512.P16766083559792089723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A155512.P16766083559792089723

/-!
# A155515: Number of partitions of n into as many primes as nonprimes.

The programs for A155515, there is no canonical definition to state claims against.
-/

/-! ## A155515.P7173993977386417035

`A000041(n)-A355306(n)`
-/

namespace A155515.P7173993977386417035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A355306 n

end

end A155515.P7173993977386417035

/-! ## A155515.P6530209132598912571

`∑[A002865(n)]-A355306(n)`
-/

namespace A155515.P6530209132598912571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A355306 n

end

end A155515.P6530209132598912571

/-! ## A155515.P15389350997576997823

`∑[A085811(3+n)]-A355306(n)`
-/

namespace A155515.P15389350997576997823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085811 (3 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A355306 n

end

end A155515.P15389350997576997823

/-! ## A155515.P3417129694790707683

`A238343(A000217(n))-A355306(n)`
-/

namespace A155515.P3417129694790707683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238343 (A000217 n).toNat - A355306 n

end

end A155515.P3417129694790707683

/-! ## A155515.P8522775551755257690

`A000837(n)+A018783(n)-A355306(n)`
-/

namespace A155515.P8522775551755257690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000837 n + (A018783 n - A355306 n)

end

end A155515.P8522775551755257690

/-! ## A155515.P8862897924654507959

`A003106(n)+A039900(n)-A355306(n)`
-/

namespace A155515.P8862897924654507959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003106 n + (A039900 n - A355306 n)

end

end A155515.P8862897924654507959

/-! ## A155515.P2002924976653919922

`A052810(n)-(A355306(n)+A057427(n))`
-/

namespace A155515.P2002924976653919922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052810 n - (A355306 n + A057427 n)

end

end A155515.P2002924976653919922

/-! ## A155515.P17906119377011384397

`A052810(n)+A057428(n)-A355306(n)`
-/

namespace A155515.P17906119377011384397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052810 n + (A057428 n - A355306 n)

end

end A155515.P17906119377011384397

/-! ## A155515.P14205111643762518276

`A000041(n)-(A355225(n)+A355158(n))`
-/

namespace A155515.P14205111643762518276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - (A355225 n + A355158 n)

end

end A155515.P14205111643762518276

/-!
# A155516: Triangle T(n, k) = binomial(2*n, 2*k)*binomial(2*n+1, 2*k+1)/(2*n-2*k+1), read by rows.

The programs for A155516, the canonical program `A155516.P9733132145067196468` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155516 has offset 0).

The definition of A155516 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2550 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155516.P9733132145067196468

`A001263(n+1+row(n)²+n)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A155516

/-- `A001263(n+1+row(n)²+n)` -/
def P9733132145067196468.Spec : Prop :=
  ∀ n, P9733132145067196468.a n = A155516 n

theorem P9733132145067196468.correct : P9733132145067196468.Spec := by
  intro n
  simp only [A155516]

end A155516

/-! ## A155516.P9464767777577713531

`A090181(A185869(n+1))`
-/

namespace A155516.P9464767777577713531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090181 (A185869 (n + 1)).toNat

end

end A155516.P9464767777577713531

namespace A155516

/-- `A090181(A185869(n+1))` -/
def P9464767777577713531.Spec : Prop :=
  ∀ n, P9464767777577713531.a n = A155516 n

end A155516

/-! ## A155516.P14422198765783177287

`A089732(A214661(n+1))`
-/

namespace A155516.P14422198765783177287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089732 (A214661 (n + 1)).toNat

end

end A155516.P14422198765783177287

namespace A155516

/-- `A089732(A214661(n+1))` -/
def P14422198765783177287.Spec : Prop :=
  ∀ n, P14422198765783177287.a n = A155516 n

end A155516

/-! ## A155516.P3276495572640671748

`A241066(A086645(n))`
-/

namespace A155516.P3276495572640671748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241066 (A086645 n).toNat

end

end A155516.P3276495572640671748

namespace A155516

/-- `A241066(A086645(n))` -/
def P3276495572640671748.Spec : Prop :=
  ∀ n, P3276495572640671748.a n = A155516 n

end A155516

/-! ## A155516.P7027125164063317679

`A349693(A176627(n))`
-/

namespace A155516.P7027125164063317679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349693 (A176627 n).toNat

end

end A155516.P7027125164063317679

namespace A155516

/-- `A349693(A176627(n))` -/
def P7027125164063317679.Spec : Prop :=
  ∀ n, P7027125164063317679.a n = A155516 n

end A155516

/-!
# A155518: Number of permutations p of {1,2,...,n} such that p(j) + p(n+1-j) != n+1 for all j.

The programs for A155518, there is no canonical definition to state claims against.
-/

/-! ## A155518.P8945961024312212092

`A037223(n)*A053871(ceil(n/2))`
-/

namespace A155518.P8945961024312212092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037223 n * A053871 ⌈(n : ℚ) / 2⌉.toNat

end

end A155518.P8945961024312212092

/-! ## A155518.P16687529851525138494

`A006882(n-and(1, n))*A053871(A110654(n))`
-/

namespace A155518.P16687529851525138494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 (n - Nat.land 1 n) * A053871 (A110654 n).toNat

end

end A155518.P16687529851525138494

/-! ## A155518.P8510926001180878097

`A155517(or(A024206(n+1), A144393(3*n)))`
-/

namespace A155518.P8510926001180878097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155517 (Int.lor (A024206 (n + 1)) (A144393 (3 * n))).toNat

end

end A155518.P8510926001180878097

/-! ## A155518.P15354725872507131048

`and(A020051(n), A245579(A001700(n)))`
-/

namespace A155518.P15354725872507131048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A020051 n) (A245579 (A001700 n).toNat)

end

end A155518.P15354725872507131048

/-!
# A155519: a(n) = Sum (J(p): p is a permutation of {1,2,...,n}), where J(p) is the number of j <= ceiling(n/2) such that p(j) + p(n+1-j) = n+1.

The programs for A155519, there is no canonical definition to state claims against.
-/

/-! ## A155519.P1670248100647958672

`abs(1-n)!*floor(cosh(log((n+1)²)))`
-/

namespace A155519.P1670248100647958672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial |1 - (n : ℤ)|.toNat : ℤ) * ⌊Real.cosh (Real.log ((n + 1) ^ 2 : ℝ))⌋

end

end A155519.P1670248100647958672

/-! ## A155519.P12792015161802720500

`(n+1)!+(1-n)*a(n-1)` with `a(0)=1`
-/

namespace A155519.P12792015161802720500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.factorial (n + 1) : ℤ) + (1 - (n : ℤ)) * a (n - 1)

end

end A155519.P12792015161802720500

/-! ## A155519.P18147559078845187477

`A122748(2*n)`
-/

namespace A155519.P18147559078845187477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122748 (2 * n)

end

end A155519.P18147559078845187477

/-! ## A155519.P9509409353693784047

`A000142(n+1)-(n-1)*a(n-1)` with `a(0)=1`
-/

namespace A155519.P9509409353693784047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000142 (n + 1) - ((n : ℤ) - 1) * a (n - 1)

end

end A155519.P9509409353693784047

/-! ## A155519.P8001337296907483005

`record[A216919(n+1)]+(1-n)*a(n-1)` with `a(0)=1`
-/

namespace A155519.P8001337296907483005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216919 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (1 - (n : ℤ)) * a (n - 1)

end

end A155519.P8001337296907483005

/-!
# A155521: Smallest fixed point summed over all non-derangement permutations of {1,2,...,n}.

The programs for A155521, the canonical program `A155521.P8658041350617391030` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155521 has offset 0).

The definition of A155521 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155521.P8658041350617391030

`(n+1)*a(n-1)+n*(-1)^(n+1)` with `a(0)=0`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155521

/-- `(n+1)*a(n-1)+n*(-1)^(n+1)` -/
def P8658041350617391030.Spec : Prop :=
  ∀ n, P8658041350617391030.a n = A155521 n

theorem P8658041350617391030.correct : P8658041350617391030.Spec := by
  intro n
  simp only [A155521]

end A155521

/-! ## A155521.P5844403141251586809

`a(n-1)-n*((-1)^n-a(n-1))` with `a(0)=0`
-/

namespace A155521.P5844403141251586809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) - (n : ℤ) * ((-1) ^ n - a (n - 1))

end

end A155521.P5844403141251586809

namespace A155521

/-- `a(n-1)-n*((-1)^n-a(n-1))` -/
def P5844403141251586809.Spec : Prop :=
  ∀ n, P5844403141251586809.a n = A155521 n

end A155521

/-! ## A155521.P1590490184735597410

`A055596(n+1)-(-1)^n`
-/

namespace A155521.P1590490184735597410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055596 (n + 1) - (-1) ^ n

end

end A155521.P1590490184735597410

namespace A155521

/-- `A055596(n+1)-(-1)^n` -/
def P1590490184735597410.Spec : Prop :=
  ∀ n, P1590490184735597410.a n = A155521 n

end A155521

/-! ## A155521.P14165232500443383695

`A096654(n-1)-a(n-1)` with `a(0)=0`
-/

namespace A155521.P14165232500443383695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A096654 (n - 1) - a (n - 1)

end

end A155521.P14165232500443383695

namespace A155521

/-- `A096654(n-1)-a(n-1)` -/
def P14165232500443383695.Spec : Prop :=
  ∀ n, P14165232500443383695.a n = A155521 n

end A155521

/-! ## A155521.P4821428801185590556

`a(n-1)+n*A055596(n)` with `a(0)=0`
-/

namespace A155521.P4821428801185590556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (n : ℤ) * A055596 n

end

end A155521.P4821428801185590556

namespace A155521

/-- `a(n-1)+n*A055596(n)` -/
def P4821428801185590556.Spec : Prop :=
  ∀ n, P4821428801185590556.a n = A155521 n

end A155521

/-! ## A155521.P5273588871585381821

`A000166(n+1)-A161130(n)`
-/

namespace A155521.P5273588871585381821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000166 (n + 1) - A161130 n

end

end A155521.P5273588871585381821

namespace A155521

/-- `A000166(n+1)-A161130(n)` -/
def P5273588871585381821.Spec : Prop :=
  ∀ n, P5273588871585381821.a n = A155521 n

/-- Found by the tactic `unfold_references`. -/
theorem P5273588871585381821.correct : P5273588871585381821.Spec := by
  intro n
  simp only [A155521, Nat.add_sub_cancel, A155521.P5273588871585381821.a, A155521.P8658041350617391030.a, A000166, A000166.P17301805902585999237.a, A161130, A161130.P10498569127810044368.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155521

/-! ## A155521.P6464478903045685705

`A002467(n+1)-A000240(n+1)`
-/

namespace A155521.P6464478903045685705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002467 (n + 1) - A000240 (n + 1)

end

end A155521.P6464478903045685705

namespace A155521

/-- `A002467(n+1)-A000240(n+1)` -/
def P6464478903045685705.Spec : Prop :=
  ∀ n, P6464478903045685705.a n = A155521 n

end A155521

/-! ## A155521.P8905103576724975463

`A368765(n+1)-A000166(n+1)`
-/

namespace A155521.P8905103576724975463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368765 (n + 1) - A000166 (n + 1)

end

end A155521.P8905103576724975463

namespace A155521

/-- `A368765(n+1)-A000166(n+1)` -/
def P8905103576724975463.Spec : Prop :=
  ∀ n, P8905103576724975463.a n = A155521 n

end A155521

/-! ## A155521.P8598613115262474043

`A180191(n+1)-n*A000166(n)`
-/

namespace A155521.P8598613115262474043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180191 (n + 1) - (n : ℤ) * A000166 n

end

end A155521.P8598613115262474043

namespace A155521

/-- `A180191(n+1)-n*A000166(n)` -/
def P8598613115262474043.Spec : Prop :=
  ∀ n, P8598613115262474043.a n = A155521 n

end A155521

/-! ## A155521.P15775279197157094892

`A208956(A133263(n))-A000007(n)`
-/

namespace A155521.P15775279197157094892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208956 (A133263 n).toNat - A000007 n

end

end A155521.P15775279197157094892

namespace A155521

/-- `A208956(A133263(n))-A000007(n)` -/
def P15775279197157094892.Spec : Prop :=
  ∀ n, P15775279197157094892.a n = A155521 n

end A155521

/-!
# A155522: Decimal expansion of log_10 (20).

The programs for A155522, there is no canonical definition to state claims against.
-/

/-! ## A155522.P18046952833700045286

`A007524(lcm(n-1, ceil(acot(n))))`
-/

namespace A155522.P18046952833700045286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007524 (Int.lcm ((n : ℤ) - 1) ⌈SequenceMachineLib.acot (n : ℝ)⌉)

end

end A155522.P18046952833700045286

/-!
# A155537: Triangle T(n,k,p,q) = (p^n + q^n)*A001263(n, k) with p=2 and q=1, read by rows.

The programs for A155537, the canonical program `A155537.P495067462620103375` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155537 has offset 1).

The definition of A155537 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6723 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155537.P495067462620103375

`(A140513(n)+1)*A001263(n+1)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A155537

/-- `(A140513(n)+1)*A001263(n+1)` -/
def P495067462620103375.Spec : Prop :=
  ∀ n, P495067462620103375.a n = A155537 (n + 1)

theorem P495067462620103375.correct : P495067462620103375.Spec := by
  intro n
  simp only [A155537, Nat.add_sub_cancel]

end A155537

/-! ## A155537.P13454146982843462618

`A000051(row(n)+1)*A001263(n+1)`
-/

namespace A155537.P13454146982843462618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (SequenceMachineLib.triRow n + 1) * A001263 (n + 1)

end

end A155537.P13454146982843462618

namespace A155537

/-- `A000051(row(n)+1)*A001263(n+1)` -/
def P13454146982843462618.Spec : Prop :=
  ∀ n, P13454146982843462618.a n = A155537 (n + 1)

end A155537

/-! ## A155537.P10634723519587312643

`A001263(1+n)*A048578(A003056(n))`
-/

namespace A155537.P10634723519587312643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001263 (1 + n) * A048578 (A003056 n).toNat

end

end A155537.P10634723519587312643

namespace A155537

/-- `A001263(1+n)*A048578(A003056(n))` -/
def P10634723519587312643.Spec : Prop :=
  ∀ n, P10634723519587312643.a n = A155537 (n + 1)

end A155537

/-! ## A155537.P9971026028114236971

`A000051(A002024(n+1))*A001263(n+1)`
-/

namespace A155537.P9971026028114236971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (A002024 (n + 1)).toNat * A001263 (n + 1)

end

end A155537.P9971026028114236971

namespace A155537

/-- `A000051(A002024(n+1))*A001263(n+1)` -/
def P9971026028114236971.Spec : Prop :=
  ∀ n, P9971026028114236971.a n = A155537 (n + 1)

end A155537

/-! ## A155537.P9448410510144892042

`A000051(A123578(n+1))*A001263(n+1)`
-/

namespace A155537.P9448410510144892042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (A123578 (n + 1)).toNat * A001263 (n + 1)

end

end A155537.P9448410510144892042

namespace A155537

/-- `A000051(A123578(n+1))*A001263(n+1)` -/
def P9448410510144892042.Spec : Prop :=
  ∀ n, P9448410510144892042.a n = A155537 (n + 1)

end A155537

/-! ## A155537.P7520665695574138654

`A000051(A000194(2*(n+1)))*A001263(n+1)`
-/

namespace A155537.P7520665695574138654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (A000194 (2 * (n + 1))).toNat * A001263 (n + 1)

end

end A155537.P7520665695574138654

namespace A155537

/-- `A000051(A000194(2*(n+1)))*A001263(n+1)` -/
def P7520665695574138654.Spec : Prop :=
  ∀ n, P7520665695574138654.a n = A155537 (n + 1)

end A155537

/-! ## A155537.P3310837850038245517

`A001263(n+1)*A233775(A140513(n))`
-/

namespace A155537.P3310837850038245517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001263 (n + 1) * A233775 (A140513 n).toNat

end

end A155537.P3310837850038245517

namespace A155537

/-- `A001263(n+1)*A233775(A140513(n))` -/
def P3310837850038245517.Spec : Prop :=
  ∀ n, P3310837850038245517.a n = A155537 (n + 1)

end A155537

/-!
# A155538: 

The programs for A155538, there is no canonical definition to state claims against.
-/

/-! ## A155538.P17186823723123949652

`floor(2^2^(8-n))`
-/

namespace A155538.P17186823723123949652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℝ) ^ ((2 : ℚ) ^ (8 - (n : ℤ) : ℤ) : ℝ)⌋

end

end A155538.P17186823723123949652

/-!
# A155539: a(n) = n^(n+3) + (n+3)^n.

The programs for A155539, the canonical program `A155539.P9973177122441008102` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155539 has offset 0).

The definition of A155539 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^(n+3)+(n+3)^n` (program `A155539.P9973177122441008102`, by `A155539.P9973177122441008102.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155539.P9973177122441008102

`n^(n+3)+(n+3)^n`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155539

/-- `n^(n+3)+(n+3)^n` -/
def P9973177122441008102.Spec : Prop :=
  ∀ n, (P9973177122441008102.a n : ℤ) = A155539 n

theorem P9973177122441008102.correct : P9973177122441008102.Spec := by
  intro n
  simp only [A155539]

end A155539

/-! ## A155539.P10284486578600138206

`A055652(2*(n+1)*(n+3))`
-/

namespace A155539.P10284486578600138206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055652 (2 * ((n + 1) * (n + 3)))

end

end A155539.P10284486578600138206

namespace A155539

/-- `A055652(2*(n+1)*(n+3))` -/
def P10284486578600138206.Spec : Prop :=
  ∀ n, P10284486578600138206.a n = A155539 n

end A155539

/-! ## A155539.P12869450854531872133

`A156354(2*(n+1)*(n+3))`
-/

namespace A155539.P12869450854531872133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156354 (2 * ((n + 1) * (n + 3)))

end

end A155539.P12869450854531872133

namespace A155539

/-- `A156354(2*(n+1)*(n+3))` -/
def P12869450854531872133.Spec : Prop :=
  ∀ n, P12869450854531872133.a n = A155539 n

end A155539

/-! ## A155539.P14460346597091781809

`record[A055652(A031940(n+1))]`
-/

namespace A155539.P14460346597091781809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055652 (A031940 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155539.P14460346597091781809

namespace A155539

/-- `record[A055652(A031940(n+1))]` -/
def P14460346597091781809.Spec : Prop :=
  ∀ n, P14460346597091781809.a n = A155539 n

end A155539

/-!
# A155542: Expansion of 2*(1 + x)/(1 - 8*x - 25*x^2).

The programs for A155542, the canonical program `A155542.P14015058756942689637` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155542 has offset 0).

The definition of A155542 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2+2x)/(1-8x-25x^2))` (program `A155542.P14015058756942689637`, by `A155542.P14015058756942689637.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155542.P14015058756942689637

`ogf((2+2x)/(1-8x-25x^2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155542

/-- `ogf((2+2x)/(1-8x-25x^2))` -/
def P14015058756942689637.Spec : Prop :=
  ∀ n, P14015058756942689637.a n = A155542 n

theorem P14015058756942689637.correct : P14015058756942689637.Spec := by
  intro n
  simp only [A155542]

end A155542

/-! ## A155542.P7952402487058465312

`8*a(n-1)+25*a(n-2)` with `a(0)=2, a(1)=18`
-/

namespace A155542.P7952402487058465312
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 18] fun n a =>
  8 * a (n - 1) + 25 * a (n - 2)

end

end A155542.P7952402487058465312

namespace A155542

/-- `8*a(n-1)+25*a(n-2)` -/
def P7952402487058465312.Spec : Prop :=
  ∀ n, (P7952402487058465312.a n : ℤ) = A155542 n

/-- Found by the tactic `generating_function`. -/
theorem P7952402487058465312.correct : P7952402487058465312.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155542, Nat.add_sub_cancel, A155542.P7952402487058465312.a, A155542.P14015058756942689637.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155542

/-!
# A155543: a(n) = 2*A081294(n).

The programs for A155543, the canonical program `A155543.P14544471182699445358` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155543 has offset 0).

The definition of A155543 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*A081294(n)` (program `A155543.P14544471182699445358`, by `A155543.P14544471182699445358.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155543.P4875115955854070083

`ogf((2-4x)/(1-4x))`
-/

namespace A155543.P4875115955854070083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -4] [1, -4] n

end

end A155543.P4875115955854070083

namespace A155543

/-- `ogf((2-4x)/(1-4x))` -/
def P4875115955854070083.Spec : Prop :=
  ∀ n, P4875115955854070083.a n = A155543 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4875115955854070083.correct : P4875115955854070083.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155543, Nat.add_sub_cancel, A155543.P4875115955854070083.a, A155543.P14544471182699445358.a, A081294, A081294.P14054507065107062197.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [2, -4] [1, -4] [1] [1, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, -2] [1, -4] [1] [1, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A155543

/-! ## A155543.P14544471182699445358

`2*A081294(n)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A155543

/-- `2*A081294(n)` -/
def P14544471182699445358.Spec : Prop :=
  ∀ n, P14544471182699445358.a n = A155543 n

theorem P14544471182699445358.correct : P14544471182699445358.Spec := by
  intro n
  simp only [A155543]

end A155543

/-! ## A155543.P15446483269715845710

`A090129(2*n+2)`
-/

namespace A155543.P15446483269715845710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090129 (2 * n + 2)

end

end A155543.P15446483269715845710

namespace A155543

/-- `A090129(2*n+2)` -/
def P15446483269715845710.Spec : Prop :=
  ∀ n, P15446483269715845710.a n = A155543 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15446483269715845710.correct : P15446483269715845710.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155543] [A155543.P15446483269715845710.a, A155543.P14544471182699445358.a] [A081294, A081294.P14054507065107062197.a, A090129, A090129.P2495849977123060500.a]

end A155543

/-! ## A155543.P9316496689296941556

`lcm(2, 4^n)`
-/

namespace A155543.P9316496689296941556
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (4 ^ n)

end

end A155543.P9316496689296941556

namespace A155543

/-- `lcm(2, 4^n)` -/
def P9316496689296941556.Spec : Prop :=
  ∀ n, (P9316496689296941556.a n : ℤ) = A155543 n

end A155543

/-! ## A155543.P1018824788663432369

`2^runs[round(sqrt(n))]`
-/

namespace A155543.P1018824788663432369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (n : ℝ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A155543.P1018824788663432369

namespace A155543

/-- `2^runs[round(sqrt(n))]` -/
def P1018824788663432369.Spec : Prop :=
  ∀ n, (P1018824788663432369.a n : ℤ) = A155543 n

end A155543

/-! ## A155543.P2853975728786279343

`record[4*T(n-1,k)]` with `a(0)=2, a(1)=1`
-/

namespace A155543.P2853975728786279343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  4 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155543.P2853975728786279343

namespace A155543

/-- `record[4*T(n-1,k)]` -/
def P2853975728786279343.Spec : Prop :=
  ∀ n, (P2853975728786279343.a n : ℤ) = A155543 n

end A155543

/-! ## A155543.P4292543054781293594

`2^floor(2/acot(n))`
-/

namespace A155543.P4292543054781293594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊2 / SequenceMachineLib.acot (n : ℝ)⌋ : ℤ)

end

end A155543.P4292543054781293594

namespace A155543

/-- `2^floor(2/acot(n))` -/
def P4292543054781293594.Spec : Prop :=
  ∀ n, P4292543054781293594.a n = (A155543 n : ℚ)

end A155543

/-! ## A155543.P1555154657931060062

`floor(acot(n)+4^n)`
-/

namespace A155543.P1555154657931060062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ) + (4 ^ n : ℝ)⌋

end

end A155543.P1555154657931060062

namespace A155543

/-- `floor(acot(n)+4^n)` -/
def P1555154657931060062.Spec : Prop :=
  ∀ n, P1555154657931060062.a n = A155543 n

end A155543

/-! ## A155543.P13729440219367949444

`4^n*ceil(acot(n))`
-/

namespace A155543.P13729440219367949444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * ⌈SequenceMachineLib.acot (n : ℝ)⌉

end

end A155543.P13729440219367949444

namespace A155543

/-- `4^n*ceil(acot(n))` -/
def P13729440219367949444.Spec : Prop :=
  ∀ n, P13729440219367949444.a n = A155543 n

end A155543

/-! ## A155543.P765894132129433343

`4*a(n-1)` with `a(0)=2, a(1)=4`
-/

namespace A155543.P765894132129433343
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4] fun n a =>
  4 * a (n - 1)

end

end A155543.P765894132129433343

namespace A155543

/-- `4*a(n-1)` -/
def P765894132129433343.Spec : Prop :=
  ∀ n, (P765894132129433343.a n : ℤ) = A155543 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P765894132129433343.correct : P765894132129433343.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155543] [A155543.P765894132129433343.a, A155543.P14544471182699445358.a] [A081294, A081294.P14054507065107062197.a]

end A155543

/-! ## A155543.P1912694129352401296

`and(4^n+1, -2)`
-/

namespace A155543.P1912694129352401296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (4 ^ n + 1 : ℤ) (-2)

end

end A155543.P1912694129352401296

namespace A155543

/-- `and(4^n+1, -2)` -/
def P1912694129352401296.Spec : Prop :=
  ∀ n, P1912694129352401296.a n = A155543 n

end A155543

/-! ## A155543.P12659062322793702174

`1-or(1, -4^n)`
-/

namespace A155543.P12659062322793702174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.lor 1 (-(4 ^ n : ℤ))

end

end A155543.P12659062322793702174

namespace A155543

/-- `1-or(1, -4^n)` -/
def P12659062322793702174.Spec : Prop :=
  ∀ n, P12659062322793702174.a n = A155543 n

end A155543

/-! ## A155543.P9184588229900491323

`2*ceil(4^n/2)`
-/

namespace A155543.P9184588229900491323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈(4 ^ n : ℚ) / 2⌉

end

end A155543.P9184588229900491323

namespace A155543

/-- `2*ceil(4^n/2)` -/
def P9184588229900491323.Spec : Prop :=
  ∀ n, P9184588229900491323.a n = A155543 n

end A155543

/-! ## A155543.P3787360394214143276

`abs(record[(-2)^(n+1)])`
-/

namespace A155543.P3787360394214143276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A155543.P3787360394214143276

namespace A155543

/-- `abs(record[(-2)^(n+1)])` -/
def P3787360394214143276.Spec : Prop :=
  ∀ n, P3787360394214143276.a n = A155543 n

end A155543

/-! ## A155543.P18256334143192946199

`2^fp[sqrt(∑[n]/2)]`
-/

namespace A155543.P18256334143192946199
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / 2 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A155543.P18256334143192946199

namespace A155543

/-- `2^fp[sqrt(∑[n]/2)]` -/
def P18256334143192946199.Spec : Prop :=
  ∀ n, (P18256334143192946199.a n : ℤ) = A155543 n

end A155543

/-! ## A155543.P14644233442509029808

`C(2, n+2)+4^n`
-/

namespace A155543.P14644233442509029808
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (n + 2) + 4 ^ n

end

end A155543.P14644233442509029808

namespace A155543

/-- `C(2, n+2)+4^n` -/
def P14644233442509029808.Spec : Prop :=
  ∀ n, (P14644233442509029808.a n : ℤ) = A155543 n

end A155543

/-! ## A155543.P13951504210138602943

`4^(n%a(n-1))` with `a(0)=2`
-/

namespace A155543.P13951504210138602943
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  4 ^ (n % a (n - 1))

end

end A155543.P13951504210138602943

namespace A155543

/-- `4^(n%a(n-1))` -/
def P13951504210138602943.Spec : Prop :=
  ∀ n, (P13951504210138602943.a n : ℤ) = A155543 n

end A155543

/-! ## A155543.P12010534809544437122

`2^round(1/acot(2*n))`
-/

namespace A155543.P12010534809544437122
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (SequenceMachineLib.roundAway (1 / SequenceMachineLib.acot (2 * n : ℝ)) : ℤ)

end

end A155543.P12010534809544437122

namespace A155543

/-- `2^round(1/acot(2*n))` -/
def P12010534809544437122.Spec : Prop :=
  ∀ n, P12010534809544437122.a n = (A155543 n : ℚ)

end A155543

/-! ## A155543.P9706209430337105922

`round(acot(n+1)+4^n)`
-/

namespace A155543.P9706209430337105922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (n + 1 : ℝ) + (4 ^ n : ℝ))

end

end A155543.P9706209430337105922

namespace A155543

/-- `round(acot(n+1)+4^n)` -/
def P9706209430337105922.Spec : Prop :=
  ∀ n, P9706209430337105922.a n = A155543 n

end A155543

/-! ## A155543.P3895940290292825797

`a(((-1)^n)²)^n` with `a(0)=2, a(1)=4`
-/

namespace A155543.P3895940290292825797
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4] fun n a =>
  a (((-1) ^ n) ^ 2).toNat ^ n

end

end A155543.P3895940290292825797

namespace A155543

/-- `a(((-1)^n)²)^n` -/
def P3895940290292825797.Spec : Prop :=
  ∀ n, (P3895940290292825797.a n : ℤ) = A155543 n

end A155543

/-!
# A155544: Indices of primes having three or more identical digits.

The programs for A155544, there is no canonical definition to state claims against.
-/

/-! ## A155544.P9043452764355609455

`A000720(p?[A291346(n+1)])`
-/

namespace A155544.P9043452764355609455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291346 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A155544.P9043452764355609455

/-! ## A155544.P523029136193315381

`A003963(p?[A291346(n+1)])`
-/

namespace A155544.P523029136193315381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291346 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A155544.P523029136193315381

/-! ## A155544.P12185075305644925661

`A026233(p?[A291346(n+1)])`
-/

namespace A155544.P12185075305644925661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291346 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026233 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A155544.P12185075305644925661

/-! ## A155544.P15902342143986823406

`A026238(p?[A291346(n+1)])`
-/

namespace A155544.P15902342143986823406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291346 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026238 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A155544.P15902342143986823406

/-! ## A155544.P16217464370525626634

`lt[1, A107846(A000040(n+1))]+1`
-/

namespace A155544.P16217464370525626634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A000040 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A155544.P16217464370525626634

/-!
# A155546: Triangle read by rows where T(m,n)=2mn + m + n - 5, 1<=n<=m.

The programs for A155546, the canonical program `A155546.P2386952917106834247` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155546 has offset 1).

The definition of A155546 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155546.P5039136733637836861

`A155550(1+n)+1`
-/

namespace A155546.P5039136733637836861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155550 (1 + n) + 1

end

end A155546.P5039136733637836861

namespace A155546

/-- `A155550(1+n)+1` -/
def P5039136733637836861.Spec : Prop :=
  ∀ n, P5039136733637836861.a n = A155546 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5039136733637836861.correct : P5039136733637836861.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155546] [A155546.P5039136733637836861.a, A155546.P2386952917106834247.a] [A154684, A154684.P4294763165931368592.a, A155550, A155550.P8821418468961937899.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a]

end A155546

/-! ## A155546.P3352805562443160395

`A144670(1+n)+2`
-/

namespace A155546.P3352805562443160395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144670 (1 + n) + 2

end

end A155546.P3352805562443160395

namespace A155546

/-- `A144670(1+n)+2` -/
def P3352805562443160395.Spec : Prop :=
  ∀ n, P3352805562443160395.a n = A155546 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3352805562443160395.correct : P3352805562443160395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155546] [A155546.P3352805562443160395.a, A155546.P2386952917106834247.a] [A144670, A144670.P15519066857371879371.a, A154684, A154684.P4294763165931368592.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, A324937, A324937.P12117470399023503512.a]

end A155546

/-! ## A155546.P16787463779087754843

`A155724(1+n)-1`
-/

namespace A155546.P16787463779087754843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155724 (1 + n) - 1

end

end A155546.P16787463779087754843

namespace A155546

/-- `A155724(1+n)-1` -/
def P16787463779087754843.Spec : Prop :=
  ∀ n, P16787463779087754843.a n = A155546 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16787463779087754843.correct : P16787463779087754843.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155546] [A155546.P16787463779087754843.a, A155546.P2386952917106834247.a] [A154684, A154684.P4294763165931368592.a, A155724, A155724.P13035978009969684852.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a]

end A155546

/-! ## A155546.P2386952917106834247

`A154684(n+1)-2`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A155546

/-- `A154684(n+1)-2` -/
def P2386952917106834247.Spec : Prop :=
  ∀ n, P2386952917106834247.a n = A155546 (n + 1)

theorem P2386952917106834247.correct : P2386952917106834247.Spec := by
  intro n
  simp only [A155546, Nat.add_sub_cancel]

end A155546

/-! ## A155546.P7338389005997905496

`A324937(n+1)+3`
-/

namespace A155546.P7338389005997905496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324937 (n + 1) + 3

end

end A155546.P7338389005997905496

namespace A155546

/-- `A324937(n+1)+3` -/
def P7338389005997905496.Spec : Prop :=
  ∀ n, P7338389005997905496.a n = A155546 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7338389005997905496.correct : P7338389005997905496.Spec := by
  intro n
  simp only [A155546, Nat.add_sub_cancel, A155546.P7338389005997905496.a, A155546.P2386952917106834247.a, A154684, A154684.P4294763165931368592.a, A324937, A324937.P12117470399023503512.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155546

/-! ## A155546.P1395155124183332552

`A154680(n+1)-3`
-/

namespace A155546.P1395155124183332552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154680 (n + 1) - 3

end

end A155546.P1395155124183332552

namespace A155546

/-- `A154680(n+1)-3` -/
def P1395155124183332552.Spec : Prop :=
  ∀ n, P1395155124183332552.a n = A155546 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1395155124183332552.correct : P1395155124183332552.Spec := by
  intro n
  simp only [A155546, Nat.add_sub_cancel, A155546.P1395155124183332552.a, A155546.P2386952917106834247.a, A154680, A154680.P11179278242672813373.a, A154684, A154684.P4294763165931368592.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155546

/-! ## A155546.P4323718925908595554

`A155551(n+1)+4`
-/

namespace A155546.P4323718925908595554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155551 (n + 1) + 4

end

end A155546.P4323718925908595554

namespace A155546

/-- `A155551(n+1)+4` -/
def P4323718925908595554.Spec : Prop :=
  ∀ n, P4323718925908595554.a n = A155546 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4323718925908595554.correct : P4323718925908595554.Spec := by
  intro n
  simp only [A155546, Nat.add_sub_cancel, A155546.P4323718925908595554.a, A155546.P2386952917106834247.a, A154684, A154684.P4294763165931368592.a, A155551, A155551.P15753300162867372955.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155546

/-! ## A155546.P13616554826155637628

`A144562(n+1)-4`
-/

namespace A155546.P13616554826155637628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144562 (n + 1) - 4

end

end A155546.P13616554826155637628

namespace A155546

/-- `A144562(n+1)-4` -/
def P13616554826155637628.Spec : Prop :=
  ∀ n, P13616554826155637628.a n = A155546 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13616554826155637628.correct : P13616554826155637628.Spec := by
  intro n
  simp only [A155546, Nat.add_sub_cancel, A155546.P13616554826155637628.a, A155546.P2386952917106834247.a, A144562, A144562.P16025350127225318845.a, A154684, A154684.P4294763165931368592.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155546

/-! ## A155546.P4179718699823687820

`A083487(n+1)-5`
-/

namespace A155546.P4179718699823687820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083487 (n + 1) - 5

end

end A155546.P4179718699823687820

namespace A155546

/-- `A083487(n+1)-5` -/
def P4179718699823687820.Spec : Prop :=
  ∀ n, P4179718699823687820.a n = A155546 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4179718699823687820.correct : P4179718699823687820.Spec := by
  intro n
  simp only [A155546, Nat.add_sub_cancel, A155546.P4179718699823687820.a, A155546.P2386952917106834247.a, A083487, A083487.P8449240486603242499.a, A154684, A154684.P4294763165931368592.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155546

/-! ## A155546.P372730965462784649

`A144650(n+1)-6`
-/

namespace A155546.P372730965462784649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144650 (n + 1) - 6

end

end A155546.P372730965462784649

namespace A155546

/-- `A144650(n+1)-6` -/
def P372730965462784649.Spec : Prop :=
  ∀ n, P372730965462784649.a n = A155546 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P372730965462784649.correct : P372730965462784649.Spec := by
  intro n
  simp only [A155546, Nat.add_sub_cancel, A155546.P372730965462784649.a, A155546.P2386952917106834247.a, A144650, A144650.P1368958266719371934.a, A154684, A154684.P4294763165931368592.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155546

/-! ## A155546.P2608714700422972615

`A155705(n+1)-7`
-/

namespace A155546.P2608714700422972615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155705 (n + 1) - 7

end

end A155546.P2608714700422972615

namespace A155546

/-- `A155705(n+1)-7` -/
def P2608714700422972615.Spec : Prop :=
  ∀ n, P2608714700422972615.a n = A155546 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2608714700422972615.correct : P2608714700422972615.Spec := by
  intro n
  simp only [A155546, Nat.add_sub_cancel, A155546.P2608714700422972615.a, A155546.P2386952917106834247.a, A154684, A154684.P4294763165931368592.a, A155705, A155705.P4288212106648644331.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155546

/-! ## A155546.P13522903087966857831

`A154681(n+1)-8`
-/

namespace A155546.P13522903087966857831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154681 (n + 1) - 8

end

end A155546.P13522903087966857831

namespace A155546

/-- `A154681(n+1)-8` -/
def P13522903087966857831.Spec : Prop :=
  ∀ n, P13522903087966857831.a n = A155546 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13522903087966857831.correct : P13522903087966857831.Spec := by
  intro n
  simp only [A155546, Nat.add_sub_cancel, A155546.P13522903087966857831.a, A155546.P2386952917106834247.a, A154681, A154681.P7152750088420565166.a, A154684, A154684.P4294763165931368592.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155546

/-! ## A155546.P16308229390404434197

`A154685(n+1)-9`
-/

namespace A155546.P16308229390404434197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154685 (n + 1) - 9

end

end A155546.P16308229390404434197

namespace A155546

/-- `A154685(n+1)-9` -/
def P16308229390404434197.Spec : Prop :=
  ∀ n, P16308229390404434197.a n = A155546 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16308229390404434197.correct : P16308229390404434197.Spec := by
  intro n
  simp only [A155546, Nat.add_sub_cancel, A155546.P16308229390404434197.a, A155546.P2386952917106834247.a, A154684, A154684.P4294763165931368592.a, A154685, A154685.P15243887039204204434.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155546

/-! ## A155546.P7642627982111796297

`A155156(n+1)/2-5`
-/

namespace A155546.P7642627982111796297
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155156 (n + 1) : ℚ) / 2 - 5

end

end A155546.P7642627982111796297

namespace A155546

/-- `A155156(n+1)/2-5` -/
def P7642627982111796297.Spec : Prop :=
  ∀ n, P7642627982111796297.a n = (A155546 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7642627982111796297.correct : P7642627982111796297.Spec := by
  intro n
  simp only [A155546, Nat.add_sub_cancel, A155546.P7642627982111796297.a, A155546.P2386952917106834247.a, A154684, A154684.P4294763165931368592.a, A155156, A155156.P11088672852986007837.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155546

/-! ## A155546.P500459204620782836

`A155156(n+1)-A154631(n+1)`
-/

namespace A155546.P500459204620782836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155156 (n + 1) - A154631 (n + 1)

end

end A155546.P500459204620782836

namespace A155546

/-- `A155156(n+1)-A154631(n+1)` -/
def P500459204620782836.Spec : Prop :=
  ∀ n, P500459204620782836.a n = A155546 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P500459204620782836.correct : P500459204620782836.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155546] [A155546.P500459204620782836.a, A155546.P2386952917106834247.a] [A154631, A154631.P13348714221072917018.a, A154684, A154684.P4294763165931368592.a, A155156, A155156.P11088672852986007837.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, A154685, A154685.P15243887039204204434.a]

end A155546

/-! ## A155546.P12117908718812297015

`A155151(n+1)-A163672(n+1)`
-/

namespace A155546.P12117908718812297015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155151 (n + 1) - A163672 (n + 1)

end

end A155546.P12117908718812297015

namespace A155546

/-- `A155151(n+1)-A163672(n+1)` -/
def P12117908718812297015.Spec : Prop :=
  ∀ n, P12117908718812297015.a n = A155546 (n + 1)

end A155546

/-! ## A155546.P823197522009022044

`A172292(n+1)-A163652(n+1)`
-/

namespace A155546.P823197522009022044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172292 (n + 1) - A163652 (n + 1)

end

end A155546.P823197522009022044

namespace A155546

/-- `A172292(n+1)-A163652(n+1)` -/
def P823197522009022044.Spec : Prop :=
  ∀ n, P823197522009022044.a n = A155546 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P823197522009022044.correct : P823197522009022044.Spec := by
  intro n
  simp only [A155546, Nat.add_sub_cancel, A155546.P823197522009022044.a, A155546.P2386952917106834247.a, A154684, A154684.P4294763165931368592.a, A163652, A163652.P14560044892926155095.a, A172292, A172292.P15210621315686720524.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155546

/-! ## A155546.P1369787666523655126

`A131421(n+1)+A151890(n)-2`
-/

namespace A155546.P1369787666523655126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131421 (n + 1) + (A151890 n - 2)

end

end A155546.P1369787666523655126

namespace A155546

/-- `A131421(n+1)+A151890(n)-2` -/
def P1369787666523655126.Spec : Prop :=
  ∀ n, P1369787666523655126.a n = A155546 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1369787666523655126.correct : P1369787666523655126.Spec := by
  intro n
  simp only [A155546, Nat.add_sub_cancel, A155546.P1369787666523655126.a, A155546.P2386952917106834247.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, A154684, A154684.P4294763165931368592.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155546

/-! ## A155546.P2270435585001855925

`A163676(n+1)+1-A154631(n+1)`
-/

namespace A155546.P2270435585001855925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163676 (n + 1) + (1 - A154631 (n + 1))

end

end A155546.P2270435585001855925

namespace A155546

/-- `A163676(n+1)+1-A154631(n+1)` -/
def P2270435585001855925.Spec : Prop :=
  ∀ n, P2270435585001855925.a n = A155546 (n + 1)

end A155546

/-! ## A155546.P16048578320380915026

`A155151(n+1)+1-A163657(n+1)`
-/

namespace A155546.P16048578320380915026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155151 (n + 1) + (1 - A163657 (n + 1))

end

end A155546.P16048578320380915026

namespace A155546

/-- `A155151(n+1)+1-A163657(n+1)` -/
def P16048578320380915026.Spec : Prop :=
  ∀ n, P16048578320380915026.a n = A155546 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16048578320380915026.correct : P16048578320380915026.Spec := by
  intro n
  simp only [A155546, Nat.add_sub_cancel, A155546.P16048578320380915026.a, A155546.P2386952917106834247.a, A154684, A154684.P4294763165931368592.a, A155151, A155151.P14048722157311829906.a, A163657, A163657.P12720512025270475605.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155546

/-!
# A155547: a(n) = prime(n) without prime digits in n.

The programs for A155547, the canonical program `A155547.P11493025815740283595` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155547 has offset 1).

The definition of A155547 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1296 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155547.P11493025815740283595

`A000040(A084984(2+n))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A155547

/-- `A000040(A084984(2+n))` -/
def P11493025815740283595.Spec : Prop :=
  ∀ n, P11493025815740283595.a n = A155547 (n + 1)

theorem P11493025815740283595.correct : P11493025815740283595.Spec := by
  intro n
  simp only [A155547, Nat.add_sub_cancel]

end A155547

/-! ## A155547.P17206514244062921198

`record[gcd(A000040(n+1), A085563(n+1))]`
-/

namespace A155547.P17206514244062921198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000040 (n + 1)) (A085563 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155547.P17206514244062921198

namespace A155547

/-- `record[gcd(A000040(n+1), A085563(n+1))]` -/
def P17206514244062921198.Spec : Prop :=
  ∀ n, (P17206514244062921198.a n : ℤ) = A155547 (n + 1)

end A155547

/-! ## A155547.P1774178120012490441

`A008578(A084984(n+2)+1)`
-/

namespace A155547.P1774178120012490441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A084984 (n + 2) + 1).toNat

end

end A155547.P1774178120012490441

namespace A155547

/-- `A008578(A084984(n+2)+1)` -/
def P1774178120012490441.Spec : Prop :=
  ∀ n, P1774178120012490441.a n = A155547 (n + 1)

end A155547

/-! ## A155547.P2912597087706239761

`A182986(A084984(n+2)+1)`
-/

namespace A155547.P2912597087706239761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A084984 (n + 2) + 1).toNat

end

end A155547.P2912597087706239761

namespace A155547

/-- `A182986(A084984(n+2)+1)` -/
def P2912597087706239761.Spec : Prop :=
  ∀ n, P2912597087706239761.a n = A155547 (n + 1)

end A155547

/-! ## A155547.P3268060119940772273

`A123318(A348719(n+1))`
-/

namespace A155547.P3268060119940772273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123318 (A348719 (n + 1)).toNat

end

end A155547.P3268060119940772273

namespace A155547

/-- `A123318(A348719(n+1))` -/
def P3268060119940772273.Spec : Prop :=
  ∀ n, P3268060119940772273.a n = A155547 (n + 1)

end A155547

/-!
# A155548: Primes p such that p and the p-th prime have the same number of prime digits.

The programs for A155548, there is no canonical definition to state claims against.
-/

/-! ## A155548.P10807393687545894671

`record[p?[A051162(A033742(n))]]`
-/

namespace A155548.P10807393687545894671
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 (A033742 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155548.P10807393687545894671

/-! ## A155548.P13959196999257904267

`A155141(A069149(n+1)%A201647(n+1))`
-/

namespace A155548.P13959196999257904267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155141 (Int.tmod (A069149 (n + 1)) (A201647 (n + 1))).toNat

end

end A155548.P13959196999257904267

/-!
# A155549: EKG exceptional numbers: A064413(n) =/= p and A064413(n) <= n - 1.

The programs for A155549, there is no canonical definition to state claims against.
-/

/-! ## A155549.P7241280986872853

`record[A382705(n+4)]`
-/

namespace A155549.P7241280986872853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382705 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155549.P7241280986872853

/-! ## A155549.P16537502553700521943

`filter[A382705(n+1), A005171(#)]`
-/

namespace A155549.P16537502553700521943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382705 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A155549.P16537502553700521943

/-! ## A155549.P9707075722134430532

`filter[A382705(n+1), A065043(#)]`
-/

namespace A155549.P9707075722134430532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382705 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065043 (f1 j).toNat = 1) n)

end

end A155549.P9707075722134430532

/-! ## A155549.P9418164409125100464

`filter[A382705(n+1), A066247(#)]`
-/

namespace A155549.P9418164409125100464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382705 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A155549.P9418164409125100464

/-! ## A155549.P877432343888423314

`filter[A382705(n+1), A174898(#)]`
-/

namespace A155549.P877432343888423314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382705 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174898 (f1 j).toNat = 1) n)

end

end A155549.P877432343888423314

/-!
# A155550: Triangle read by rows where T(m,n)=2*m*n + m + n - 6.

The programs for A155550, the canonical program `A155550.P8821418468961937899` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155550 has offset 1).

The definition of A155550 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(row(n)+1)*(col(n)+1)+row(n)+1+col(n)+1-6` (program `A155550.P8821418468961937899`, by `A155550.P8821418468961937899.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155550.P8821418468961937899

`2*(row(n)+1)*(col(n)+1)+row(n)+1+col(n)+1-6`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155550

/-- `2*(row(n)+1)*(col(n)+1)+row(n)+1+col(n)+1-6` -/
def P8821418468961937899.Spec : Prop :=
  ∀ n, P8821418468961937899.a n = A155550 (n + 1)

theorem P8821418468961937899.correct : P8821418468961937899.Spec := by
  intro n
  simp only [A155550, Nat.add_sub_cancel]

end A155550

/-! ## A155550.P2295535605402384961

`A144670(1+n)+1`
-/

namespace A155550.P2295535605402384961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144670 (1 + n) + 1

end

end A155550.P2295535605402384961

namespace A155550

/-- `A144670(1+n)+1` -/
def P2295535605402384961.Spec : Prop :=
  ∀ n, P2295535605402384961.a n = A155550 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2295535605402384961.correct : P2295535605402384961.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155550] [A155550.P2295535605402384961.a, A155550.P8821418468961937899.a] [A144670, A144670.P15519066857371879371.a, A324937, A324937.P12117470399023503512.a]

end A155550

/-! ## A155550.P14809448421189483111

`A155546(1+n)-1`
-/

namespace A155550.P14809448421189483111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155546 (1 + n) - 1

end

end A155550.P14809448421189483111

namespace A155550

/-- `A155546(1+n)-1` -/
def P14809448421189483111.Spec : Prop :=
  ∀ n, P14809448421189483111.a n = A155550 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14809448421189483111.correct : P14809448421189483111.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155550] [A155550.P14809448421189483111.a, A155550.P8821418468961937899.a] [A155546, A155546.P2386952917106834247.a, A154684, A154684.P4294763165931368592.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a]

end A155550

/-! ## A155550.P14257902417855919298

`A324937(1+n)+2`
-/

namespace A155550.P14257902417855919298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324937 (1 + n) + 2

end

end A155550.P14257902417855919298

namespace A155550

/-- `A324937(1+n)+2` -/
def P14257902417855919298.Spec : Prop :=
  ∀ n, P14257902417855919298.a n = A155550 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14257902417855919298.correct : P14257902417855919298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155550] [A155550.P14257902417855919298.a, A155550.P8821418468961937899.a] [A324937, A324937.P12117470399023503512.a]

end A155550

/-! ## A155550.P3175587490710996289

`A155551(1+n)+3`
-/

namespace A155550.P3175587490710996289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155551 (1 + n) + 3

end

end A155550.P3175587490710996289

namespace A155550

/-- `A155551(1+n)+3` -/
def P3175587490710996289.Spec : Prop :=
  ∀ n, P3175587490710996289.a n = A155550 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3175587490710996289.correct : P3175587490710996289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155550] [A155550.P3175587490710996289.a, A155550.P8821418468961937899.a] [A155551, A155551.P15753300162867372955.a]

end A155550

/-! ## A155550.P13067269729689224682

`A155724(n+1)-2`
-/

namespace A155550.P13067269729689224682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155724 (n + 1) - 2

end

end A155550.P13067269729689224682

namespace A155550

/-- `A155724(n+1)-2` -/
def P13067269729689224682.Spec : Prop :=
  ∀ n, P13067269729689224682.a n = A155550 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13067269729689224682.correct : P13067269729689224682.Spec := by
  intro n
  simp only [A155550, Nat.add_sub_cancel, A155550.P13067269729689224682.a, A155550.P8821418468961937899.a, A155724, A155724.P13035978009969684852.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155550

/-! ## A155550.P542294033274413288

`A154684(n+1)-3`
-/

namespace A155550.P542294033274413288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154684 (n + 1) - 3

end

end A155550.P542294033274413288

namespace A155550

/-- `A154684(n+1)-3` -/
def P542294033274413288.Spec : Prop :=
  ∀ n, P542294033274413288.a n = A155550 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P542294033274413288.correct : P542294033274413288.Spec := by
  intro n
  simp only [A155550, Nat.add_sub_cancel, A155550.P542294033274413288.a, A155550.P8821418468961937899.a, A154684, A154684.P4294763165931368592.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155550

/-! ## A155550.P8043960457688449307

`A154680(n+1)-4`
-/

namespace A155550.P8043960457688449307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154680 (n + 1) - 4

end

end A155550.P8043960457688449307

namespace A155550

/-- `A154680(n+1)-4` -/
def P8043960457688449307.Spec : Prop :=
  ∀ n, P8043960457688449307.a n = A155550 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8043960457688449307.correct : P8043960457688449307.Spec := by
  intro n
  simp only [A155550, Nat.add_sub_cancel, A155550.P8043960457688449307.a, A155550.P8821418468961937899.a, A154680, A154680.P11179278242672813373.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155550

/-! ## A155550.P14831581302708949069

`A144562(n+1)-5`
-/

namespace A155550.P14831581302708949069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144562 (n + 1) - 5

end

end A155550.P14831581302708949069

namespace A155550

/-- `A144562(n+1)-5` -/
def P14831581302708949069.Spec : Prop :=
  ∀ n, P14831581302708949069.a n = A155550 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14831581302708949069.correct : P14831581302708949069.Spec := by
  intro n
  simp only [A155550, Nat.add_sub_cancel, A155550.P14831581302708949069.a, A155550.P8821418468961937899.a, A144562, A144562.P16025350127225318845.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155550

/-! ## A155550.P6721894133556767257

`A083487(n+1)-6`
-/

namespace A155550.P6721894133556767257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083487 (n + 1) - 6

end

end A155550.P6721894133556767257

namespace A155550

/-- `A083487(n+1)-6` -/
def P6721894133556767257.Spec : Prop :=
  ∀ n, P6721894133556767257.a n = A155550 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6721894133556767257.correct : P6721894133556767257.Spec := by
  intro n
  simp only [A155550, Nat.add_sub_cancel, A155550.P6721894133556767257.a, A155550.P8821418468961937899.a, A083487, A083487.P8449240486603242499.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155550

/-! ## A155550.P15354122558289547846

`A144650(n+1)-7`
-/

namespace A155550.P15354122558289547846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144650 (n + 1) - 7

end

end A155550.P15354122558289547846

namespace A155550

/-- `A144650(n+1)-7` -/
def P15354122558289547846.Spec : Prop :=
  ∀ n, P15354122558289547846.a n = A155550 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15354122558289547846.correct : P15354122558289547846.Spec := by
  intro n
  simp only [A155550, Nat.add_sub_cancel, A155550.P15354122558289547846.a, A155550.P8821418468961937899.a, A144650, A144650.P1368958266719371934.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155550

/-! ## A155550.P2017673207500684408

`A155705(n+1)-8`
-/

namespace A155550.P2017673207500684408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155705 (n + 1) - 8

end

end A155550.P2017673207500684408

namespace A155550

/-- `A155705(n+1)-8` -/
def P2017673207500684408.Spec : Prop :=
  ∀ n, P2017673207500684408.a n = A155550 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2017673207500684408.correct : P2017673207500684408.Spec := by
  intro n
  simp only [A155550, Nat.add_sub_cancel, A155550.P2017673207500684408.a, A155550.P8821418468961937899.a, A155705, A155705.P4288212106648644331.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155550

/-! ## A155550.P16771337004462990142

`A154681(n+1)-9`
-/

namespace A155550.P16771337004462990142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154681 (n + 1) - 9

end

end A155550.P16771337004462990142

namespace A155550

/-- `A154681(n+1)-9` -/
def P16771337004462990142.Spec : Prop :=
  ∀ n, P16771337004462990142.a n = A155550 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16771337004462990142.correct : P16771337004462990142.Spec := by
  intro n
  simp only [A155550, Nat.add_sub_cancel, A155550.P16771337004462990142.a, A155550.P8821418468961937899.a, A154681, A154681.P7152750088420565166.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155550

/-! ## A155550.P2636487597856189844

`A163676(n+1)-A154631(n+1)`
-/

namespace A155550.P2636487597856189844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163676 (n + 1) - A154631 (n + 1)

end

end A155550.P2636487597856189844

namespace A155550

/-- `A163676(n+1)-A154631(n+1)` -/
def P2636487597856189844.Spec : Prop :=
  ∀ n, P2636487597856189844.a n = A155550 (n + 1)

end A155550

/-! ## A155550.P12629156559422493617

`A155151(n+1)-A163657(n+1)`
-/

namespace A155550.P12629156559422493617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155151 (n + 1) - A163657 (n + 1)

end

end A155550.P12629156559422493617

namespace A155550

/-- `A155151(n+1)-A163657(n+1)` -/
def P12629156559422493617.Spec : Prop :=
  ∀ n, P12629156559422493617.a n = A155550 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12629156559422493617.correct : P12629156559422493617.Spec := by
  intro n
  simp only [A155550, Nat.add_sub_cancel, A155550.P12629156559422493617.a, A155550.P8821418468961937899.a, A155151, A155151.P14048722157311829906.a, A163657, A163657.P12720512025270475605.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155550

/-! ## A155550.P5699456658690334889

`A155156(n+1)-A163652(n+1)`
-/

namespace A155550.P5699456658690334889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155156 (n + 1) - A163652 (n + 1)

end

end A155550.P5699456658690334889

namespace A155550

/-- `A155156(n+1)-A163652(n+1)` -/
def P5699456658690334889.Spec : Prop :=
  ∀ n, P5699456658690334889.a n = A155550 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5699456658690334889.correct : P5699456658690334889.Spec := by
  intro n
  simp only [A155550, Nat.add_sub_cancel, A155550.P5699456658690334889.a, A155550.P8821418468961937899.a, A155156, A155156.P11088672852986007837.a, A163652, A163652.P14560044892926155095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155550

/-! ## A155550.P1652419022767071071

`A172292(n+1)-A163672(n+1)`
-/

namespace A155550.P1652419022767071071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172292 (n + 1) - A163672 (n + 1)

end

end A155550.P1652419022767071071

namespace A155550

/-- `A172292(n+1)-A163672(n+1)` -/
def P1652419022767071071.Spec : Prop :=
  ∀ n, P1652419022767071071.a n = A155550 (n + 1)

end A155550

/-! ## A155550.P16566785248018385208

`A155156(n+1)-(A154631(n+1)+1)`
-/

namespace A155550.P16566785248018385208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155156 (n + 1) - (A154631 (n + 1) + 1)

end

end A155550.P16566785248018385208

namespace A155550

/-- `A155156(n+1)-(A154631(n+1)+1)` -/
def P16566785248018385208.Spec : Prop :=
  ∀ n, P16566785248018385208.a n = A155550 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16566785248018385208.correct : P16566785248018385208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155550] [A155550.P16566785248018385208.a, A155550.P8821418468961937899.a] [A154631, A154631.P13348714221072917018.a, A155156, A155156.P11088672852986007837.a, A154685, A154685.P15243887039204204434.a]

end A155550

/-! ## A155550.P5721965534637879136

`A155151(n+1)-(A163672(n+1)+1)`
-/

namespace A155550.P5721965534637879136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155151 (n + 1) - (A163672 (n + 1) + 1)

end

end A155550.P5721965534637879136

namespace A155550

/-- `A155151(n+1)-(A163672(n+1)+1)` -/
def P5721965534637879136.Spec : Prop :=
  ∀ n, P5721965534637879136.a n = A155550 (n + 1)

end A155550

/-! ## A155550.P3856471869242284797

`A155151(n+1)+1-A163674(n+1)`
-/

namespace A155550.P3856471869242284797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155151 (n + 1) + (1 - A163674 (n + 1))

end

end A155550.P3856471869242284797

namespace A155550

/-- `A155151(n+1)+1-A163674(n+1)` -/
def P3856471869242284797.Spec : Prop :=
  ∀ n, P3856471869242284797.a n = A155550 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3856471869242284797.correct : P3856471869242284797.Spec := by
  intro n
  simp only [A155550, Nat.add_sub_cancel, A155550.P3856471869242284797.a, A155550.P8821418468961937899.a, A155151, A155151.P14048722157311829906.a, A163674, A163674.P13425160265099091409.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155550

/-!
# A155551: Triangle read by rows where T(m,n)=2*m*n + m + n - 9.

The programs for A155551, the canonical program `A155551.P15753300162867372955` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155551 has offset 1).

The definition of A155551 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(row(n)+1)*(col(n)+1)+row(n)+1+col(n)+1-9` (program `A155551.P15753300162867372955`, by `A155551.P15753300162867372955.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155551.P15753300162867372955

`2*(row(n)+1)*(col(n)+1)+row(n)+1+col(n)+1-9`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155551

/-- `2*(row(n)+1)*(col(n)+1)+row(n)+1+col(n)+1-9` -/
def P15753300162867372955.Spec : Prop :=
  ∀ n, P15753300162867372955.a n = A155551 (n + 1)

theorem P15753300162867372955.correct : P15753300162867372955.Spec := by
  intro n
  simp only [A155551, Nat.add_sub_cancel]

end A155551

/-! ## A155551.P15841126115900566173

`A324937(1+n)-1`
-/

namespace A155551.P15841126115900566173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324937 (1 + n) - 1

end

end A155551.P15841126115900566173

namespace A155551

/-- `A324937(1+n)-1` -/
def P15841126115900566173.Spec : Prop :=
  ∀ n, P15841126115900566173.a n = A155551 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15841126115900566173.correct : P15841126115900566173.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155551] [A155551.P15841126115900566173.a, A155551.P15753300162867372955.a] [A324937, A324937.P12117470399023503512.a]

end A155551

/-! ## A155551.P13227856619658235875

`A144670(1+n)-2`
-/

namespace A155551.P13227856619658235875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144670 (1 + n) - 2

end

end A155551.P13227856619658235875

namespace A155551

/-- `A144670(1+n)-2` -/
def P13227856619658235875.Spec : Prop :=
  ∀ n, P13227856619658235875.a n = A155551 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13227856619658235875.correct : P13227856619658235875.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155551] [A155551.P13227856619658235875.a, A155551.P15753300162867372955.a] [A144670, A144670.P15519066857371879371.a, A324937, A324937.P12117470399023503512.a]

end A155551

/-! ## A155551.P164788176589614961

`A155550(n+1)-3`
-/

namespace A155551.P164788176589614961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155550 (n + 1) - 3

end

end A155551.P164788176589614961

namespace A155551

/-- `A155550(n+1)-3` -/
def P164788176589614961.Spec : Prop :=
  ∀ n, P164788176589614961.a n = A155551 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P164788176589614961.correct : P164788176589614961.Spec := by
  intro n
  simp only [A155551, Nat.add_sub_cancel, A155551.P164788176589614961.a, A155551.P15753300162867372955.a, A155550, A155550.P8821418468961937899.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155551

/-! ## A155551.P9909127743030203165

`A155546(1+n)-4`
-/

namespace A155551.P9909127743030203165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155546 (1 + n) - 4

end

end A155551.P9909127743030203165

namespace A155551

/-- `A155546(1+n)-4` -/
def P9909127743030203165.Spec : Prop :=
  ∀ n, P9909127743030203165.a n = A155551 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9909127743030203165.correct : P9909127743030203165.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155551] [A155551.P9909127743030203165.a, A155551.P15753300162867372955.a] [A155546, A155546.P2386952917106834247.a, A154684, A154684.P4294763165931368592.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a]

end A155551

/-! ## A155551.P19927656723302564

`A155724(n+1)-5`
-/

namespace A155551.P19927656723302564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155724 (n + 1) - 5

end

end A155551.P19927656723302564

namespace A155551

/-- `A155724(n+1)-5` -/
def P19927656723302564.Spec : Prop :=
  ∀ n, P19927656723302564.a n = A155551 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P19927656723302564.correct : P19927656723302564.Spec := by
  intro n
  simp only [A155551, Nat.add_sub_cancel, A155551.P19927656723302564.a, A155551.P15753300162867372955.a, A155724, A155724.P13035978009969684852.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155551

/-! ## A155551.P11607860235496878510

`A154684(n+1)-6`
-/

namespace A155551.P11607860235496878510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154684 (n + 1) - 6

end

end A155551.P11607860235496878510

namespace A155551

/-- `A154684(n+1)-6` -/
def P11607860235496878510.Spec : Prop :=
  ∀ n, P11607860235496878510.a n = A155551 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11607860235496878510.correct : P11607860235496878510.Spec := by
  intro n
  simp only [A155551, Nat.add_sub_cancel, A155551.P11607860235496878510.a, A155551.P15753300162867372955.a, A154684, A154684.P4294763165931368592.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155551

/-! ## A155551.P15089235899400638102

`A154680(n+1)-7`
-/

namespace A155551.P15089235899400638102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154680 (n + 1) - 7

end

end A155551.P15089235899400638102

namespace A155551

/-- `A154680(n+1)-7` -/
def P15089235899400638102.Spec : Prop :=
  ∀ n, P15089235899400638102.a n = A155551 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15089235899400638102.correct : P15089235899400638102.Spec := by
  intro n
  simp only [A155551, Nat.add_sub_cancel, A155551.P15089235899400638102.a, A155551.P15753300162867372955.a, A154680, A154680.P11179278242672813373.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155551

/-! ## A155551.P552891232457714182

`A144562(n+1)-8`
-/

namespace A155551.P552891232457714182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144562 (n + 1) - 8

end

end A155551.P552891232457714182

namespace A155551

/-- `A144562(n+1)-8` -/
def P552891232457714182.Spec : Prop :=
  ∀ n, P552891232457714182.a n = A155551 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P552891232457714182.correct : P552891232457714182.Spec := by
  intro n
  simp only [A155551, Nat.add_sub_cancel, A155551.P552891232457714182.a, A155551.P15753300162867372955.a, A144562, A144562.P16025350127225318845.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155551

/-! ## A155551.P7067760774829078177

`A083487(n+1)-9`
-/

namespace A155551.P7067760774829078177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083487 (n + 1) - 9

end

end A155551.P7067760774829078177

namespace A155551

/-- `A083487(n+1)-9` -/
def P7067760774829078177.Spec : Prop :=
  ∀ n, P7067760774829078177.a n = A155551 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7067760774829078177.correct : P7067760774829078177.Spec := by
  intro n
  simp only [A155551, Nat.add_sub_cancel, A155551.P7067760774829078177.a, A155551.P15753300162867372955.a, A083487, A083487.P8449240486603242499.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155551

/-! ## A155551.P9764504351074932938

`A155705(n+1)-11`
-/

namespace A155551.P9764504351074932938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155705 (n + 1) - 11

end

end A155551.P9764504351074932938

namespace A155551

/-- `A155705(n+1)-11` -/
def P9764504351074932938.Spec : Prop :=
  ∀ n, P9764504351074932938.a n = A155551 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9764504351074932938.correct : P9764504351074932938.Spec := by
  intro n
  simp only [A155551, Nat.add_sub_cancel, A155551.P9764504351074932938.a, A155551.P15753300162867372955.a, A155705, A155705.P4288212106648644331.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155551

/-! ## A155551.P801118086993975715

`A163672(n+1)-(8/2)²`
-/

namespace A155551.P801118086993975715
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163672 (n + 1) : ℚ) - ((8 : ℚ) / 2) ^ 2

end

end A155551.P801118086993975715

namespace A155551

/-- `A163672(n+1)-(8/2)²` -/
def P801118086993975715.Spec : Prop :=
  ∀ n, P801118086993975715.a n = (A155551 (n + 1) : ℚ)

end A155551

/-! ## A155551.P13088264709411331217

`A155156(n+1)-A163674(n+1)`
-/

namespace A155551.P13088264709411331217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155156 (n + 1) - A163674 (n + 1)

end

end A155551.P13088264709411331217

namespace A155551

/-- `A155156(n+1)-A163674(n+1)` -/
def P13088264709411331217.Spec : Prop :=
  ∀ n, P13088264709411331217.a n = A155551 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13088264709411331217.correct : P13088264709411331217.Spec := by
  intro n
  simp only [A155551, Nat.add_sub_cancel, A155551.P13088264709411331217.a, A155551.P15753300162867372955.a, A155156, A155156.P11088672852986007837.a, A163674, A163674.P13425160265099091409.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155551

/-! ## A155551.P17240765070530604497

`A163676(n+1)-A163657(n+1)`
-/

namespace A155551.P17240765070530604497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163676 (n + 1) - A163657 (n + 1)

end

end A155551.P17240765070530604497

namespace A155551

/-- `A163676(n+1)-A163657(n+1)` -/
def P17240765070530604497.Spec : Prop :=
  ∀ n, P17240765070530604497.a n = A155551 (n + 1)

end A155551

/-! ## A155551.P9698223119273882854

`A172292(n+1)-A155704(n+1)`
-/

namespace A155551.P9698223119273882854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172292 (n + 1) - A155704 (n + 1)

end

end A155551.P9698223119273882854

namespace A155551

/-- `A172292(n+1)-A155704(n+1)` -/
def P9698223119273882854.Spec : Prop :=
  ∀ n, P9698223119273882854.a n = A155551 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9698223119273882854.correct : P9698223119273882854.Spec := by
  intro n
  simp only [A155551, Nat.add_sub_cancel, A155551.P9698223119273882854.a, A155551.P15753300162867372955.a, A155704, A155704.P8650019513373998533.a, A172292, A172292.P15210621315686720524.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155551

/-! ## A155551.P5901356436209545229

`A155151(n+1)-(A155704(n+1)+1)`
-/

namespace A155551.P5901356436209545229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155151 (n + 1) - (A155704 (n + 1) + 1)

end

end A155551.P5901356436209545229

namespace A155551

/-- `A155151(n+1)-(A155704(n+1)+1)` -/
def P5901356436209545229.Spec : Prop :=
  ∀ n, P5901356436209545229.a n = A155551 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5901356436209545229.correct : P5901356436209545229.Spec := by
  intro n
  simp only [A155551, Nat.add_sub_cancel, A155551.P5901356436209545229.a, A155551.P15753300162867372955.a, A155151, A155151.P14048722157311829906.a, A155704, A155704.P8650019513373998533.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155551

/-! ## A155551.P6077675405222516362

`A155156(n+1)-(A163657(n+1)+1)`
-/

namespace A155551.P6077675405222516362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155156 (n + 1) - (A163657 (n + 1) + 1)

end

end A155551.P6077675405222516362

namespace A155551

/-- `A155156(n+1)-(A163657(n+1)+1)` -/
def P6077675405222516362.Spec : Prop :=
  ∀ n, P6077675405222516362.a n = A155551 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6077675405222516362.correct : P6077675405222516362.Spec := by
  intro n
  simp only [A155551, Nat.add_sub_cancel, A155551.P6077675405222516362.a, A155551.P15753300162867372955.a, A155156, A155156.P11088672852986007837.a, A163657, A163657.P12720512025270475605.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155551

/-! ## A155551.P5530998802386777209

`A163676(n+1)-(A163672(n+1)+1)`
-/

namespace A155551.P5530998802386777209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163676 (n + 1) - (A163672 (n + 1) + 1)

end

end A155551.P5530998802386777209

namespace A155551

/-- `A163676(n+1)-(A163672(n+1)+1)` -/
def P5530998802386777209.Spec : Prop :=
  ∀ n, P5530998802386777209.a n = A155551 (n + 1)

end A155551

/-! ## A155551.P14462515160145207025

`A163676(n+1)+1-A163674(n+1)`
-/

namespace A155551.P14462515160145207025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163676 (n + 1) + (1 - A163674 (n + 1))

end

end A155551.P14462515160145207025

namespace A155551

/-- `A163676(n+1)+1-A163674(n+1)` -/
def P14462515160145207025.Spec : Prop :=
  ∀ n, P14462515160145207025.a n = A155551 (n + 1)

end A155551

/-! ## A155551.P16913004169857219006

`A172292(n+1)-(A163674(n+1)+1)`
-/

namespace A155551.P16913004169857219006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172292 (n + 1) - (A163674 (n + 1) + 1)

end

end A155551.P16913004169857219006

namespace A155551

/-- `A172292(n+1)-(A163674(n+1)+1)` -/
def P16913004169857219006.Spec : Prop :=
  ∀ n, P16913004169857219006.a n = A155551 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16913004169857219006.correct : P16913004169857219006.Spec := by
  intro n
  simp only [A155551, Nat.add_sub_cancel, A155551.P16913004169857219006.a, A155551.P15753300162867372955.a, A163674, A163674.P13425160265099091409.a, A172292, A172292.P15210621315686720524.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155551

/-!
# A155555: Primes p such that (number of prime digits of p) < (number of prime digits of prime(p)).

The programs for A155555, there is no canonical definition to state claims against.
-/

/-! ## A155555.P17443204138013933181

`A015917(lt[A231382(2*n+1), A324925(3*n+2)])`
-/

namespace A155555.P17443204138013933181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231382 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324925 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015917 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A155555.P17443204138013933181

/-!
# A155556: Multi-bifurcating recursion of a factorial type based on the Eulerian numbers A008292 as a triangle sequence: t(n,k) = Sum_{j=0..k+1} (-1)^j * binomial(n + 1, j)*(k + 1 - j)^n; f(n, m) = If[m <= floor(n/2), f(m, 1)*f(n - m, 1)*t(n + 1, m)].

The programs for A155556, there is no canonical definition to state claims against.
-/

/-! ## A155556.P11122270307378395847

`∏[A137317(n!²)]`
-/

namespace A155556.P11122270307378395847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137317 (Nat.factorial n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A155556.P11122270307378395847

/-!
# A155558: Multi-bifurcating recursion of a factorial type based on the MacMahon numbers A060187 as a triangle sequence: t(n,k) = A060187(n,m) from polynomials; f(n, m) = If[m <= Floor[n/2], f(m, 1)*f(n - m, 1)*t(n + 1, m)].

The programs for A155558, there is no canonical definition to state claims against.
-/

/-! ## A155558.P13402702516202972457

`∏[A350873(n)%84]`
-/

namespace A155558.P13402702516202972457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A350873 n) 84

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A155558.P13402702516202972457

/-!
# A155559: a(n) = 2*A131577(n).

The programs for A155559, the canonical program `A155559.P218960338783892964` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155559 has offset 0).

The definition of A155559 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155559.P11822606545293128767

`ogf(2x/(1-2x))`
-/

namespace A155559.P11822606545293128767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -2] n

end

end A155559.P11822606545293128767

namespace A155559

/-- `ogf(2x/(1-2x))` -/
def P11822606545293128767.Spec : Prop :=
  ∀ n, P11822606545293128767.a n = A155559 n

end A155559

/-! ## A155559.P218960338783892964

`2*A131577(n)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A155559

/-- `2*A131577(n)` -/
def P218960338783892964.Spec : Prop :=
  ∀ n, P218960338783892964.a n = A155559 n

theorem P218960338783892964.correct : P218960338783892964.Spec := by
  intro n
  simp only [A155559]

end A155559

/-! ## A155559.P5260956852853322912

`(-1)^(n+1)*A084633(n+1)`
-/

namespace A155559.P5260956852853322912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n + 1) * A084633 (n + 1)

end

end A155559.P5260956852853322912

namespace A155559

/-- `(-1)^(n+1)*A084633(n+1)` -/
def P5260956852853322912.Spec : Prop :=
  ∀ n, P5260956852853322912.a n = A155559 n

end A155559

/-! ## A155559.P7771553896451611716

`A090129(n+3)-A090129(n+2)`
-/

namespace A155559.P7771553896451611716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090129 (n + 3) - A090129 (n + 2)

end

end A155559.P7771553896451611716

namespace A155559

/-- `A090129(n+3)-A090129(n+2)` -/
def P7771553896451611716.Spec : Prop :=
  ∀ n, P7771553896451611716.a n = A155559 n

end A155559

/-! ## A155559.P2741549808098923609

`and(2^n, -2)`
-/

namespace A155559.P2741549808098923609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (2 ^ n : ℤ) (-2)

end

end A155559.P2741549808098923609

namespace A155559

/-- `and(2^n, -2)` -/
def P2741549808098923609.Spec : Prop :=
  ∀ n, P2741549808098923609.a n = A155559 n

end A155559

/-! ## A155559.P5913304285772992927

`gcd(2, T(n-1,k+1))^n` with `a(0)=0`
-/

namespace A155559.P5913304285772992927
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.gcd 2 (SequenceMachineLib.triUpRight a n) ^ n

end

end A155559.P5913304285772992927

namespace A155559

/-- `gcd(2, T(n-1,k+1))^n` -/
def P5913304285772992927.Spec : Prop :=
  ∀ n, (P5913304285772992927.a n : ℤ) = A155559 n

end A155559

/-! ## A155559.P14651547839901635922

`or(1, 2^n)-1`
-/

namespace A155559.P14651547839901635922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (2 ^ n) : ℤ) - 1

end

end A155559.P14651547839901635922

namespace A155559

/-- `or(1, 2^n)-1` -/
def P14651547839901635922.Spec : Prop :=
  ∀ n, P14651547839901635922.a n = A155559 n

end A155559

/-! ## A155559.P4172159462727912380

`xor(1, or(1, 2^n))`
-/

namespace A155559.P4172159462727912380
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (Nat.lor 1 (2 ^ n))

end

end A155559.P4172159462727912380

namespace A155559

/-- `xor(1, or(1, 2^n))` -/
def P4172159462727912380.Spec : Prop :=
  ∀ n, (P4172159462727912380.a n : ℤ) = A155559 n

end A155559

/-! ## A155559.P3406995658167637444

`2^n-floor(acot(n))`
-/

namespace A155559.P3406995658167637444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A155559.P3406995658167637444

namespace A155559

/-- `2^n-floor(acot(n))` -/
def P3406995658167637444.Spec : Prop :=
  ∀ n, P3406995658167637444.a n = A155559 n

end A155559

/-! ## A155559.P8850175881388460567

`ceil(2^n-acot(n))`
-/

namespace A155559.P8850175881388460567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 ^ n : ℝ) - SequenceMachineLib.acot (n : ℝ)⌉

end

end A155559.P8850175881388460567

namespace A155559

/-- `ceil(2^n-acot(n))` -/
def P8850175881388460567.Spec : Prop :=
  ∀ n, P8850175881388460567.a n = A155559 n

end A155559

/-! ## A155559.P15410953942485481617

`2*a(n-1)` with `a(0)=0, a(1)=2`
-/

namespace A155559.P15410953942485481617
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n a =>
  2 * a (n - 1)

end

end A155559.P15410953942485481617

namespace A155559

/-- `2*a(n-1)` -/
def P15410953942485481617.Spec : Prop :=
  ∀ n, (P15410953942485481617.a n : ℤ) = A155559 n

end A155559

/-! ## A155559.P5866861132577724158

`2*floor(2^(n-1))`
-/

namespace A155559.P5866861132577724158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

end

end A155559.P5866861132577724158

namespace A155559

/-- `2*floor(2^(n-1))` -/
def P5866861132577724158.Spec : Prop :=
  ∀ n, P5866861132577724158.a n = A155559 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P5866861132577724158.correct : P5866861132577724158.Spec := by
  sequence_tactic Tactics.offset_window_closers [A155559] [A155559.P5866861132577724158.a, A155559.P218960338783892964.a] []

end A155559

/-! ## A155559.P2696068752732586239

`lcm(2^n, or(n, -n))`
-/

namespace A155559.P2696068752732586239
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 ^ n : ℤ) (Int.lor (n : ℤ) (-(n : ℤ)))

end

end A155559.P2696068752732586239

namespace A155559

/-- `lcm(2^n, or(n, -n))` -/
def P2696068752732586239.Spec : Prop :=
  ∀ n, (P2696068752732586239.a n : ℤ) = A155559 n

end A155559

/-! ## A155559.P6548952553381972853

`∑{d}[n, C(2, #²)^n]`
-/

namespace A155559.P6548952553381972853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Nat.choose 2 (d ^ 2) ^ n

end

end A155559.P6548952553381972853

namespace A155559

/-- `∑{d}[n, C(2, #²)^n]` -/
def P6548952553381972853.Spec : Prop :=
  ∀ n, (P6548952553381972853.a n : ℤ) = A155559 n

end A155559

/-! ## A155559.P18145400712808471273

`2^n-floor(cos(n)²)`
-/

namespace A155559.P18145400712808471273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - ⌊Real.cos (n : ℝ) ^ 2⌋

end

end A155559.P18145400712808471273

namespace A155559

/-- `2^n-floor(cos(n)²)` -/
def P18145400712808471273.Spec : Prop :=
  ∀ n, P18145400712808471273.a n = A155559 n

end A155559

/-! ## A155559.P15942116781593708419

`∑{p}[xor(n, -n), #^n]`
-/

namespace A155559.P15942116781593708419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p ^ n

end

end A155559.P15942116781593708419

namespace A155559

/-- `∑{p}[xor(n, -n), #^n]` -/
def P15942116781593708419.Spec : Prop :=
  ∀ n, (P15942116781593708419.a n : ℤ) = A155559 n

end A155559

/-! ## A155559.P17145453084939350569

`2^n-C(2, n+2)`
-/

namespace A155559.P17145453084939350569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - (Nat.choose 2 (n + 2) : ℤ)

end

end A155559.P17145453084939350569

namespace A155559

/-- `2^n-C(2, n+2)` -/
def P17145453084939350569.Spec : Prop :=
  ∀ n, P17145453084939350569.a n = A155559 n

end A155559

/-! ## A155559.P3440133926673566285

`xor(2^n, C(2, n+2))`
-/

namespace A155559.P3440133926673566285
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 ^ n) (Nat.choose 2 (n + 2))

end

end A155559.P3440133926673566285

namespace A155559

/-- `xor(2^n, C(2, n+2))` -/
def P3440133926673566285.Spec : Prop :=
  ∀ n, (P3440133926673566285.a n : ℤ) = A155559 n

end A155559

/-! ## A155559.P6346404685618865574

`round(2^n-acot(n+1))`
-/

namespace A155559.P6346404685618865574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 ^ n : ℝ) - SequenceMachineLib.acot (n + 1 : ℝ))

end

end A155559.P6346404685618865574

namespace A155559

/-- `round(2^n-acot(n+1))` -/
def P6346404685618865574.Spec : Prop :=
  ∀ n, P6346404685618865574.a n = A155559 n

end A155559

/-! ## A155559.P7352932990086962340

`a(((-1)^n)²)^n` with `a(0)=0, a(1)=2`
-/

namespace A155559.P7352932990086962340
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (((-1) ^ n) ^ 2).toNat ^ n

end

end A155559.P7352932990086962340

namespace A155559

/-- `a(((-1)^n)²)^n` -/
def P7352932990086962340.Spec : Prop :=
  ∀ n, (P7352932990086962340.a n : ℤ) = A155559 n

end A155559

/-!
# A155560: Intersection of A000404 and A092572: N = a^2 + b^2 = c^2 + 3d^2 with a,b,c,d>0.

The programs for A155560, the canonical program `A155560.P7235455371610208254` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155560 has offset 1).

The definition of A155560 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2672 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155560.P7235455371610208254

`filter[A092572(1+n), A353814(#)]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A155560

/-- `filter[A092572(1+n), A353814(#)]` -/
def P7235455371610208254.Spec : Prop :=
  ∀ n, P7235455371610208254.a n = A155560 (n + 1)

theorem P7235455371610208254.correct : P7235455371610208254.Spec := by
  intro n
  simp only [A155560, Nat.add_sub_cancel]

end A155560

/-! ## A155560.P15553134600762418007

`∩[A092572(1+n), A097268(n+1)]`
-/

namespace A155560.P15553134600762418007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092572 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097268 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155560.P15553134600762418007

namespace A155560

/-- `∩[A092572(1+n), A097268(n+1)]` -/
def P15553134600762418007.Spec : Prop :=
  ∀ n, (P15553134600762418007.a n : ℤ) = A155560 (n + 1)

end A155560

/-! ## A155560.P9935952037080848175

`∩[A092572(n+1), A264732(n+1)]`
-/

namespace A155560.P9935952037080848175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092572 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264732 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155560.P9935952037080848175

namespace A155560

/-- `∩[A092572(n+1), A264732(n+1)]` -/
def P9935952037080848175.Spec : Prop :=
  ∀ n, (P9935952037080848175.a n : ℤ) = A155560 (n + 1)

end A155560

/-! ## A155560.P17205159912524606153

`∩[A004431(n+1), A092572(n+1)]`
-/

namespace A155560.P17205159912524606153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155560.P17205159912524606153

namespace A155560

/-- `∩[A004431(n+1), A092572(n+1)]` -/
def P17205159912524606153.Spec : Prop :=
  ∀ n, (P17205159912524606153.a n : ℤ) = A155560 (n + 1)

end A155560

/-! ## A155560.P5411980971424503262

`∩[A000404(n+1), A092572(n+1)]`
-/

namespace A155560.P5411980971424503262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155560.P5411980971424503262

namespace A155560

/-- `∩[A000404(n+1), A092572(n+1)]` -/
def P5411980971424503262.Spec : Prop :=
  ∀ n, (P5411980971424503262.a n : ℤ) = A155560 (n + 1)

end A155560

/-! ## A155560.P6775625956713955078

`lt[1, A063725(n)*A092573(n)]`
-/

namespace A155560.P6775625956713955078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 n * A092573 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A155560.P6775625956713955078

namespace A155560

/-- `lt[1, A063725(n)*A092573(n)]` -/
def P6775625956713955078.Spec : Prop :=
  ∀ n, (P6775625956713955078.a n : ℤ) = A155560 (n + 1)

end A155560

/-!
# A155561: Intersection of A000404 and A154777: N = a^2 + b^2 = c^2 + 2d^2 with a,b,c,d>0.

The programs for A155561, there is no canonical definition to state claims against.
-/

/-! ## A155561.P4465049363200671078

`∩[A000404(1+n), A154777(n+1)]`
-/

namespace A155561.P4465049363200671078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155561.P4465049363200671078

/-! ## A155561.P3263456800511506147

`∩[lt[0, A025426(n)], A154777(n+1)]`
-/

namespace A155561.P3263456800511506147
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155561.P3263456800511506147

/-! ## A155561.P16629079469855156835

`∩[lt[4, A133692(n)²], A000404(n+1)]`
-/

namespace A155561.P16629079469855156835
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133692 n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155561.P16629079469855156835

/-! ## A155561.P8653990584221900912

`∩[lt[2, A133692(2*n)], A000404(n+2)]`
-/

namespace A155561.P8653990584221900912
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133692 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155561.P8653990584221900912

/-!
# A155562: Intersection of A001481 and A002479: N = a^2 + b^2 = c^2 + 2d^2 for some integers a,b,c,d.

The programs for A155562, the canonical program `A155562.P8802644400243401487` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155562 has offset 1).

The definition of A155562 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3067 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155562.P8802644400243401487

`filter[A002479(n+1), A229062(#)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A155562

/-- `filter[A002479(n+1), A229062(#)]` -/
def P8802644400243401487.Spec : Prop :=
  ∀ n, P8802644400243401487.a n = A155562 (n + 1)

theorem P8802644400243401487.correct : P8802644400243401487.Spec := by
  intro n
  simp only [A155562, Nat.add_sub_cancel]

end A155562

/-! ## A155562.P12374144655668340893

`∩[A001481(1+n), A002479(n+1)]`
-/

namespace A155562.P12374144655668340893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002479 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155562.P12374144655668340893

namespace A155562

/-- `∩[A001481(1+n), A002479(n+1)]` -/
def P12374144655668340893.Spec : Prop :=
  ∀ n, (P12374144655668340893.a n : ℤ) = A155562 (n + 1)

end A155562

/-! ## A155562.P3688617749283294811

`filter[A001481(1+n), A391183(#)]`
-/

namespace A155562.P3688617749283294811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A391183 (f1 j).toNat = 1) n)

end

end A155562.P3688617749283294811

namespace A155562

/-- `filter[A001481(1+n), A391183(#)]` -/
def P3688617749283294811.Spec : Prop :=
  ∀ n, P3688617749283294811.a n = A155562 (n + 1)

end A155562

/-! ## A155562.P8475330535565228384

`eq[0, A070176(n)^A033715(n)]`
-/

namespace A155562.P8475330535565228384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070176 n : ℚ) ^ (A033715 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A155562.P8475330535565228384

namespace A155562

/-- `eq[0, A070176(n)^A033715(n)]` -/
def P8475330535565228384.Spec : Prop :=
  ∀ n, (P8475330535565228384.a n : ℤ) = A155562 (n + 1)

end A155562

/-! ## A155562.P7749171143564794381

`∩[lt[0, A033715(n)], A001481(n+1)]`
-/

namespace A155562.P7749171143564794381
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033715 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155562.P7749171143564794381

namespace A155562

/-- `∩[lt[0, A033715(n)], A001481(n+1)]` -/
def P7749171143564794381.Spec : Prop :=
  ∀ n, (P7749171143564794381.a n : ℤ) = A155562 (n + 1)

end A155562

/-! ## A155562.P5457347231739987078

`∩[lt[0, A139093(n)²], A001481(n+1)]`
-/

namespace A155562.P5457347231739987078
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139093 n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155562.P5457347231739987078

namespace A155562

/-- `∩[lt[0, A139093(n)²], A001481(n+1)]` -/
def P5457347231739987078.Spec : Prop :=
  ∀ n, (P5457347231739987078.a n : ℤ) = A155562 (n + 1)

end A155562

/-! ## A155562.P10051504694046807059

`∩[lt[0, A033715(n)], A166687(n+1)-1]`
-/

namespace A155562.P10051504694046807059
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033715 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166687 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155562.P10051504694046807059

namespace A155562

/-- `∩[lt[0, A033715(n)], A166687(n+1)-1]` -/
def P10051504694046807059.Spec : Prop :=
  ∀ n, (P10051504694046807059.a n : ℤ) = A155562 (n + 1)

end A155562

/-! ## A155562.P4506968655381702662

`lt[A070176(n), A019425(A033715(n))]`
-/

namespace A155562.P4506968655381702662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070176 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019425 (A033715 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A155562.P4506968655381702662

namespace A155562

/-- `lt[A070176(n), A019425(A033715(n))]` -/
def P4506968655381702662.Spec : Prop :=
  ∀ n, (P4506968655381702662.a n : ℤ) = A155562 (n + 1)

end A155562

/-! ## A155562.P5257239789879217107

`lt[n*A070176(2*n), A033715(n)]`
-/

namespace A155562.P5257239789879217107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A070176 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033715 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A155562.P5257239789879217107

namespace A155562

/-- `lt[n*A070176(2*n), A033715(n)]` -/
def P5257239789879217107.Spec : Prop :=
  ∀ n, (P5257239789879217107.a n : ℤ) = A155562 (n + 1)

end A155562

/-! ## A155562.P16362528769857165253

`lt[A070176(n), A057427(A033715(3*n))]`
-/

namespace A155562.P16362528769857165253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070176 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A033715 (3 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A155562.P16362528769857165253

namespace A155562

/-- `lt[A070176(n), A057427(A033715(3*n))]` -/
def P16362528769857165253.Spec : Prop :=
  ∀ n, (P16362528769857165253.a n : ℤ) = A155562 (n + 1)

end A155562

/-!
# A155563: Intersection of A001481 and A003136: N = a^2 + b^2 = c^2 + 3d^2 for some integers a,b,c,d.

The programs for A155563, the canonical program `A155563.P969035966800582859` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155563 has offset 1).

The definition of A155563 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155563.P8392644814939411401

`∪[A155560(1+n), n²]`
-/

namespace A155563.P8392644814939411401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155560 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A155563.P8392644814939411401

namespace A155563

/-- `∪[A155560(1+n), n²]` -/
def P8392644814939411401.Spec : Prop :=
  ∀ n, (P8392644814939411401.a n : ℤ) = A155563 (n + 1)

end A155563

/-! ## A155563.P12486113535924463316

`∪[A264732(n+1), n²]`
-/

namespace A155563.P12486113535924463316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264732 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A155563.P12486113535924463316

namespace A155563

/-- `∪[A264732(n+1), n²]` -/
def P12486113535924463316.Spec : Prop :=
  ∀ n, (P12486113535924463316.a n : ℤ) = A155563 (n + 1)

end A155563

/-! ## A155563.P969035966800582859

`∪[A353198(1+n), n²]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A155563

/-- `∪[A353198(1+n), n²]` -/
def P969035966800582859.Spec : Prop :=
  ∀ n, (P969035966800582859.a n : ℤ) = A155563 (n + 1)

theorem P969035966800582859.correct : P969035966800582859.Spec := by
  intro n
  simp only [A155563, Nat.add_sub_cancel]

end A155563

/-! ## A155563.P8406259040074378835

`∪[n*n, A353198(n+1)]`
-/

namespace A155563.P8406259040074378835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353198 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A155563.P8406259040074378835

namespace A155563

/-- `∪[n*n, A353198(n+1)]` -/
def P8406259040074378835.Spec : Prop :=
  ∀ n, (P8406259040074378835.a n : ℤ) = A155563 (n + 1)

end A155563

/-! ## A155563.P9884711130787770383

`∪[A000290(n), A155560(n+1)]`
-/

namespace A155563.P9884711130787770383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155560 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A155563.P9884711130787770383

namespace A155563

/-- `∪[A000290(n), A155560(n+1)]` -/
def P9884711130787770383.Spec : Prop :=
  ∀ n, (P9884711130787770383.a n : ℤ) = A155563 (n + 1)

end A155563

/-! ## A155563.P12011434385427308748

`∪[A000290(n), A264732(n+1)]`
-/

namespace A155563.P12011434385427308748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264732 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A155563.P12011434385427308748

namespace A155563

/-- `∪[A000290(n), A264732(n+1)]` -/
def P12011434385427308748.Spec : Prop :=
  ∀ n, (P12011434385427308748.a n : ℤ) = A155563 (n + 1)

end A155563

/-! ## A155563.P6493247770189415069

`filter[A020672(n+1), A353816(#)]`
-/

namespace A155563.P6493247770189415069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020672 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353816 (f1 j).toNat = 1) n)

end

end A155563.P6493247770189415069

namespace A155563

/-- `filter[A020672(n+1), A353816(#)]` -/
def P6493247770189415069.Spec : Prop :=
  ∀ n, P6493247770189415069.a n = A155563 (n + 1)

end A155563

/-! ## A155563.P16856523200872795059

`∩[A020672(n+1), A272933(n+1)]`
-/

namespace A155563.P16856523200872795059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020672 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272933 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155563.P16856523200872795059

namespace A155563

/-- `∩[A020672(n+1), A272933(n+1)]` -/
def P16856523200872795059.Spec : Prop :=
  ∀ n, (P16856523200872795059.a n : ℤ) = A155563 (n + 1)

end A155563

/-! ## A155563.P12162001398315453701

`filter[A272933(n+1), A229062(#)]`
-/

namespace A155563.P12162001398315453701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272933 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A229062 (f1 j).toNat = 1) n)

end

end A155563.P12162001398315453701

namespace A155563

/-- `filter[A272933(n+1), A229062(#)]` -/
def P12162001398315453701.Spec : Prop :=
  ∀ n, P12162001398315453701.a n = A155563 (n + 1)

end A155563

/-! ## A155563.P14847206102027994062

`filter[A243175(n+1), A229062(#)]`
-/

namespace A155563.P14847206102027994062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243175 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A229062 (f1 j).toNat = 1) n)

end

end A155563.P14847206102027994062

namespace A155563

/-- `filter[A243175(n+1), A229062(#)]` -/
def P14847206102027994062.Spec : Prop :=
  ∀ n, P14847206102027994062.a n = A155563 (n + 1)

end A155563

/-! ## A155563.P17010984755600485942

`∩[A020672(n+1), A243175(n+1)]`
-/

namespace A155563.P17010984755600485942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020672 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243175 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155563.P17010984755600485942

namespace A155563

/-- `∩[A020672(n+1), A243175(n+1)]` -/
def P17010984755600485942.Spec : Prop :=
  ∀ n, (P17010984755600485942.a n : ℤ) = A155563 (n + 1)

end A155563

/-! ## A155563.P3730225552586994569

`filter[A020668(n+1), A353816(#)]`
-/

namespace A155563.P3730225552586994569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020668 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353816 (f1 j).toNat = 1) n)

end

end A155563.P3730225552586994569

namespace A155563

/-- `filter[A020668(n+1), A353816(#)]` -/
def P3730225552586994569.Spec : Prop :=
  ∀ n, P3730225552586994569.a n = A155563 (n + 1)

end A155563

/-! ## A155563.P2757871054008951821

`∩[A020668(n+1), A243175(n+1)]`
-/

namespace A155563.P2757871054008951821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020668 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243175 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155563.P2757871054008951821

namespace A155563

/-- `∩[A020668(n+1), A243175(n+1)]` -/
def P2757871054008951821.Spec : Prop :=
  ∀ n, (P2757871054008951821.a n : ℤ) = A155563 (n + 1)

end A155563

/-! ## A155563.P17632462658507480341

`∩[A020668(n+1), A272933(n+1)]`
-/

namespace A155563.P17632462658507480341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020668 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272933 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155563.P17632462658507480341

namespace A155563

/-- `∩[A020668(n+1), A272933(n+1)]` -/
def P17632462658507480341.Spec : Prop :=
  ∀ n, (P17632462658507480341.a n : ℤ) = A155563 (n + 1)

end A155563

/-! ## A155563.P3842499817812175152

`filter[A003136(n+1), A229062(#)]`
-/

namespace A155563.P3842499817812175152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A229062 (f1 j).toNat = 1) n)

end

end A155563.P3842499817812175152

namespace A155563

/-- `filter[A003136(n+1), A229062(#)]` -/
def P3842499817812175152.Spec : Prop :=
  ∀ n, P3842499817812175152.a n = A155563 (n + 1)

end A155563

/-! ## A155563.P18177897350474117041

`∩[A003136(n+1), A020668(n+1)]`
-/

namespace A155563.P18177897350474117041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020668 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155563.P18177897350474117041

namespace A155563

/-- `∩[A003136(n+1), A020668(n+1)]` -/
def P18177897350474117041.Spec : Prop :=
  ∀ n, (P18177897350474117041.a n : ℤ) = A155563 (n + 1)

end A155563

/-! ## A155563.P8425061929696762782

`∩[A003136(n+1), A020672(n+1)]`
-/

namespace A155563.P8425061929696762782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020672 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155563.P8425061929696762782

namespace A155563

/-- `∩[A003136(n+1), A020672(n+1)]` -/
def P8425061929696762782.Spec : Prop :=
  ∀ n, (P8425061929696762782.a n : ℤ) = A155563 (n + 1)

end A155563

/-! ## A155563.P7867036357825476220

`filter[A001481(n+1), A353816(#)]`
-/

namespace A155563.P7867036357825476220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353816 (f1 j).toNat = 1) n)

end

end A155563.P7867036357825476220

namespace A155563

/-- `filter[A001481(n+1), A353816(#)]` -/
def P7867036357825476220.Spec : Prop :=
  ∀ n, P7867036357825476220.a n = A155563 (n + 1)

end A155563

/-! ## A155563.P10606043818916775539

`∩[A001481(n+1), A003136(n+1)]`
-/

namespace A155563.P10606043818916775539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155563.P10606043818916775539

namespace A155563

/-- `∩[A001481(n+1), A003136(n+1)]` -/
def P10606043818916775539.Spec : Prop :=
  ∀ n, (P10606043818916775539.a n : ℤ) = A155563 (n + 1)

end A155563

/-! ## A155563.P14434417480997658077

`∩[A001481(n+1), A243175(n+1)]`
-/

namespace A155563.P14434417480997658077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243175 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155563.P14434417480997658077

namespace A155563

/-- `∩[A001481(n+1), A243175(n+1)]` -/
def P14434417480997658077.Spec : Prop :=
  ∀ n, (P14434417480997658077.a n : ℤ) = A155563 (n + 1)

end A155563

/-!
# A155564: Intersection of A002479 and A003136: N = a^2 + 2b^2 = c^2 + 3d^2 for some integers a,b,c,d.

The programs for A155564, the canonical program `A155564.P201373467867719471` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155564 has offset 1).

The definition of A155564 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2731 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155564.P201373467867719471

`filter[A002479(1+n), A353816(#)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A155564

/-- `filter[A002479(1+n), A353816(#)]` -/
def P201373467867719471.Spec : Prop :=
  ∀ n, P201373467867719471.a n = A155564 (n + 1)

theorem P201373467867719471.correct : P201373467867719471.Spec := by
  intro n
  simp only [A155564, Nat.add_sub_cancel]

end A155564

/-! ## A155564.P16800739112561524216

`∩[A002479(n+1), A003136(n+1)]`
-/

namespace A155564.P16800739112561524216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002479 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155564.P16800739112561524216

namespace A155564

/-- `∩[A002479(n+1), A003136(n+1)]` -/
def P16800739112561524216.Spec : Prop :=
  ∀ n, (P16800739112561524216.a n : ℤ) = A155564 (n + 1)

end A155564

/-! ## A155564.P16487064186173010022

`∩[A002479(n+1), A270672(n+1)-A270050(n+1)]`
-/

namespace A155564.P16487064186173010022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002479 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270672 (n + 1) - A270050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155564.P16487064186173010022

namespace A155564

/-- `∩[A002479(n+1), A270672(n+1)-A270050(n+1)]` -/
def P16487064186173010022.Spec : Prop :=
  ∀ n, (P16487064186173010022.a n : ℤ) = A155564 (n + 1)

end A155564

/-! ## A155564.P5558922593499467540

`lt[acot(A033715(n)), A353816(n)]`
-/

namespace A155564.P5558922593499467540
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A033715 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353816 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A155564.P5558922593499467540

namespace A155564

/-- `lt[acot(A033715(n)), A353816(n)]` -/
def P5558922593499467540.Spec : Prop :=
  ∀ n, (P5558922593499467540.a n : ℤ) = A155564 (n + 1)

end A155564

/-! ## A155564.P8118872345026124742

`filter[A003136(n+1), A391183(#)]`
-/

namespace A155564.P8118872345026124742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A391183 (f1 j).toNat = 1) n)

end

end A155564.P8118872345026124742

namespace A155564

/-- `filter[A003136(n+1), A391183(#)]` -/
def P8118872345026124742.Spec : Prop :=
  ∀ n, P8118872345026124742.a n = A155564 (n + 1)

end A155564

/-! ## A155564.P14285862267051337771

`lt[A151878(A033715(3*n)), A353816(n)]`
-/

namespace A155564.P14285862267051337771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151878 (A033715 (3 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353816 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A155564.P14285862267051337771

namespace A155564

/-- `lt[A151878(A033715(3*n)), A353816(n)]` -/
def P14285862267051337771.Spec : Prop :=
  ∀ n, (P14285862267051337771.a n : ℤ) = A155564 (n + 1)

end A155564

/-! ## A155564.P6355832947983133673

`filter[A242661(n+1), A353816(#)]`
-/

namespace A155564.P6355832947983133673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242661 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353816 (f1 j).toNat = 1) n)

end

end A155564.P6355832947983133673

namespace A155564

/-- `filter[A242661(n+1), A353816(#)]` -/
def P6355832947983133673.Spec : Prop :=
  ∀ n, P6355832947983133673.a n = A155564 (n + 1)

end A155564

/-! ## A155564.P16421202668225986430

`filter[A242661(n+1), A391183(#)]`
-/

namespace A155564.P16421202668225986430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242661 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A391183 (f1 j).toNat = 1) n)

end

end A155564.P16421202668225986430

namespace A155564

/-- `filter[A242661(n+1), A391183(#)]` -/
def P16421202668225986430.Spec : Prop :=
  ∀ n, P16421202668225986430.a n = A155564 (n + 1)

end A155564

/-!
# A155565: Intersection of A001481 and A020669: N = a^2 + b^2 = c^2 + 5d^2 for some integers a,b,c,d.

The programs for A155565, there is no canonical definition to state claims against.
-/

/-! ## A155565.P10039614948738859247

`filter[A020669(1+n), A229062(#)]`
-/

namespace A155565.P10039614948738859247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020669 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A229062 (f1 j).toNat = 1) n)

end

end A155565.P10039614948738859247

/-! ## A155565.P10592217406581379983

`∩[A020668(1+n), A020669(n+1)]`
-/

namespace A155565.P10592217406581379983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020668 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020669 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155565.P10592217406581379983

/-! ## A155565.P9645357198019913538

`∩[A001481(n+1), A020669(n+1)]`
-/

namespace A155565.P9645357198019913538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020669 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155565.P9645357198019913538

/-! ## A155565.P5614476632548309561

`lt[char[A232681(n+1)], A229062(n)]`
-/

namespace A155565.P5614476632548309561
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232681 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229062 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n

end

end A155565.P5614476632548309561

/-! ## A155565.P6472115739386824699

`eq[A222639(n), A374276(n)]`
-/

namespace A155565.P6472115739386824699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222639 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374276 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155565.P6472115739386824699

/-!
# A155566: Intersection of A001481 and A002481: N = a^2 + b^2 = c^2 + 6d^2 for some integers a,b,c,d.

The programs for A155566, there is no canonical definition to state claims against.
-/

/-! ## A155566.P15006093462516462781

`filter[A002481(1+n), A229062(#)]`
-/

namespace A155566.P15006093462516462781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002481 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A229062 (f1 j).toNat = 1) n)

end

end A155566.P15006093462516462781

/-! ## A155566.P18228213995122515026

`∩[A002481(n+1), A020672(n+1)]`
-/

namespace A155566.P18228213995122515026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020672 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155566.P18228213995122515026

/-! ## A155566.P5269565492787894502

`∩[∪[A000415(n+1), n²], A002481(n+1)]`
-/

namespace A155566.P5269565492787894502
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000415 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002481 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155566.P5269565492787894502

/-! ## A155566.P10308375827020078817

`∩[∪[A000404(n+1), n²], A002481(n+1)]`
-/

namespace A155566.P10308375827020078817
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002481 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155566.P10308375827020078817

/-! ## A155566.P13084453415656650233

`∩[A001481(n+1), A002481(n+1)]`
-/

namespace A155566.P13084453415656650233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002481 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155566.P13084453415656650233

/-! ## A155566.P3950913766999610357

`∩[A002481(n+1), A166687(n+1)-1]`
-/

namespace A155566.P3950913766999610357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166687 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155566.P3950913766999610357

/-! ## A155566.P4770758185191910945

`∩[A002481(n+1), floor(A128106(n+1)/2)]`
-/

namespace A155566.P4770758185191910945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A128106 (n + 1) : ℚ) / 2⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155566.P4770758185191910945

/-! ## A155566.P14838509393776197282

`∩[A125110(n+1)%A166687(n+1), A002481(n+1)]`
-/

namespace A155566.P14838509393776197282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A125110 (n + 1)) (A166687 (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002481 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155566.P14838509393776197282

/-! ## A155566.P7058799194303119130

`∪[n², A155576(n+1)]`
-/

namespace A155566.P7058799194303119130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155576 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A155566.P7058799194303119130

/-!
# A155567: Intersection of A002479 and A020669 : N = a^2 + 2b^2 = c^2 + 5d^2 for some integers a,b,c,d.

The programs for A155567, there is no canonical definition to state claims against.
-/

/-! ## A155567.P13094695366275695720

`∩[A002479(n+1), A020669(n+1)]`
-/

namespace A155567.P13094695366275695720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002479 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020669 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155567.P13094695366275695720

/-! ## A155567.P12871526423506598370

`filter[A020669(1+n), A391183(#)]`
-/

namespace A155567.P12871526423506598370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020669 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A391183 (f1 j).toNat = 1) n)

end

end A155567.P12871526423506598370

/-! ## A155567.P5725338957072837961

`∩[lt[1, A028586(2*n)+1], A002479(n+1)]`
-/

namespace A155567.P5725338957072837961
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028586 (2 * n) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002479 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155567.P5725338957072837961

/-! ## A155567.P1132575189386850714

`∪[n², A155577(n+1)]`
-/

namespace A155567.P1132575189386850714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155577 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A155567.P1132575189386850714

/-! ## A155567.P14913088044073889404

`filter[A242664(n+1), A391183(#)]`
-/

namespace A155567.P14913088044073889404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242664 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A391183 (f1 j).toNat = 1) n)

end

end A155567.P14913088044073889404

/-!
# A155568: Intersection of A001481 inter A020670: N = a^2 + b^2 = c^2 + 7d^2 for some integers a,b,c,d.

The programs for A155568, there is no canonical definition to state claims against.
-/

/-! ## A155568.P7458795059846816895

`filter[A020670(n+1), A229062(#)]`
-/

namespace A155568.P7458795059846816895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020670 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A229062 (f1 j).toNat = 1) n)

end

end A155568.P7458795059846816895

/-! ## A155568.P12083897350825270782

`∩[A020668(n+1), A020670(n+1)]`
-/

namespace A155568.P12083897350825270782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020668 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155568.P12083897350825270782

/-! ## A155568.P9116109308950374817

`∩[A001481(n+1), A020670(n+1)]`
-/

namespace A155568.P9116109308950374817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155568.P9116109308950374817

/-! ## A155568.P1759759416353897258

`eq[char[A020670(n+1)], A262750(n+1)]`
-/

namespace A155568.P1759759416353897258
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020670 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262750 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A155568.P1759759416353897258

/-! ## A155568.P5644714979225142354

`eq[A019425(A033719(n)), A262750(n+1)]`
-/

namespace A155568.P5644714979225142354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019425 (A033719 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262750 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155568.P5644714979225142354

/-! ## A155568.P11975478026276070609

`∩[A020668(n+1), A242662(n)]`
-/

namespace A155568.P11975478026276070609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020668 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242662 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155568.P11975478026276070609

/-! ## A155568.P11626970177447030219

`∩[A020670(n+1), A242662(n)]`
-/

namespace A155568.P11626970177447030219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020670 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242662 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155568.P11626970177447030219

/-! ## A155568.P9606926152966181483

`∪[n², A155578(n+1)]`
-/

namespace A155568.P9606926152966181483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A155568.P9606926152966181483

/-!
# A155569: Intersection of A002479 inter A002481: N = a^2 + 2b^2 = c^2 + 6d^2 for some integers a,b,c,d.

The programs for A155569, there is no canonical definition to state claims against.
-/

/-! ## A155569.P345100589086248205

`∩[A002479(n+1), A002481(n+1)]`
-/

namespace A155569.P345100589086248205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002479 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002481 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155569.P345100589086248205

/-! ## A155569.P16939423181002551010

`filter[A002481(1+n), A391183(#)]`
-/

namespace A155569.P16939423181002551010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002481 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A391183 (f1 j).toNat = 1) n)

end

end A155569.P16939423181002551010

/-! ## A155569.P3864298058594297839

`∩[lt[0, A033715(n)], A002481(n+1)]`
-/

namespace A155569.P3864298058594297839
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033715 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002481 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155569.P3864298058594297839

/-! ## A155569.P11226999813469119035

`∩[lt[0, A046113(n)], A002479(n+1)]`
-/

namespace A155569.P11226999813469119035
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046113 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002479 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155569.P11226999813469119035

/-! ## A155569.P2926815194228990304

`∩[lt[0, A139093(n)²], A002481(n+1)]`
-/

namespace A155569.P2926815194228990304
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139093 n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002481 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155569.P2926815194228990304

/-! ## A155569.P546250077432025318

`∩[lt[1, A108563(2*n)+1], A002479(n+1)]`
-/

namespace A155569.P546250077432025318
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108563 (2 * n) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002479 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155569.P546250077432025318

/-!
# A155570: Intersection of A003136 and A020669: N = a^2 + 3b^2 = c^2 + 5d^2 for some integers a,b,c,d.

The programs for A155570, there is no canonical definition to state claims against.
-/

/-! ## A155570.P3894614032116225511

`filter[A243188(1+n), A353816(#)]`
-/

namespace A155570.P3894614032116225511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243188 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353816 (f1 j).toNat = 1) n)

end

end A155570.P3894614032116225511

/-! ## A155570.P17908418165210847341

`filter[A020669(n+1), A353816(#)]`
-/

namespace A155570.P17908418165210847341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020669 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353816 (f1 j).toNat = 1) n)

end

end A155570.P17908418165210847341

/-! ## A155570.P14278627138661352915

`∩[A020669(1+n), A243188(n+1)]`
-/

namespace A155570.P14278627138661352915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020669 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243188 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155570.P14278627138661352915

/-! ## A155570.P16468146043867727958

`∩[A020669(n+1), A272933(n+1)]`
-/

namespace A155570.P16468146043867727958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020669 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272933 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155570.P16468146043867727958

/-! ## A155570.P17628160621365917627

`∩[A243188(n+1), A272933(n+1)]`
-/

namespace A155570.P17628160621365917627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243188 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272933 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155570.P17628160621365917627

/-! ## A155570.P3797243898845132880

`∩[A003136(n+1), A020669(n+1)]`
-/

namespace A155570.P3797243898845132880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020669 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155570.P3797243898845132880

/-! ## A155570.P12859984308350621508

`∩[A003136(n+1), A243188(n+1)]`
-/

namespace A155570.P12859984308350621508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243188 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155570.P12859984308350621508

/-! ## A155570.P16854987557880938918

`∪[n², A155710(n+1)]`
-/

namespace A155570.P16854987557880938918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155710 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A155570.P16854987557880938918

/-!
# A155571: Intersection of A000404, A092572 and A154778: N = a^2 + b^2 = c^2 + 3d^2 = e^2 + 5f^2 for some positive integers a,b,c,d,e,f.

The programs for A155571, there is no canonical definition to state claims against.
-/

/-! ## A155571.P8788437977395878975

`∩[A154778(n+1), A155560(n+1)]`
-/

namespace A155571.P8788437977395878975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154778 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155560 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155571.P8788437977395878975

/-! ## A155571.P1190888010840724323

`filter[A155710(n+1), A353814(#)]`
-/

namespace A155571.P1190888010840724323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155710 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353814 (f1 j).toNat = 1) n)

end

end A155571.P1190888010840724323

/-! ## A155571.P7675880160727960451

`∩[A000404(n+1), A155710(n+1)]`
-/

namespace A155571.P7675880160727960451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155710 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155571.P7675880160727960451

/-! ## A155571.P3187092566735524699

`∩[A004431(n+1), A155710(n+1)]`
-/

namespace A155571.P3187092566735524699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155710 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155571.P3187092566735524699

/-! ## A155571.P5065000620794947000

`∩[A018821(n+1), A155710(n+1)]`
-/

namespace A155571.P5065000620794947000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018821 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155710 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155571.P5065000620794947000

/-!
# A155572: Intersection of A000404, A154777 and A154778: N = a^2 + b^2 = c^2 + 2d^2 = e^2 + 5f^2 for some positive integers a,b,c,d,e,f.

The programs for A155572, there is no canonical definition to state claims against.
-/

/-! ## A155572.P10537195441475619277

`filter[A155577(n+1), A353814(#)]`
-/

namespace A155572.P10537195441475619277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155577 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353814 (f1 j).toNat = 1) n)

end

end A155572.P10537195441475619277

/-! ## A155572.P413367051948322044

`filter[A155575(n+1), A391183(#)]`
-/

namespace A155572.P413367051948322044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155575 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A391183 (f1 j).toNat = 1) n)

end

end A155572.P413367051948322044

/-! ## A155572.P14288647245762520497

`∩[A000404(n+1), A155577(n+1)]`
-/

namespace A155572.P14288647245762520497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155577 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155572.P14288647245762520497

/-! ## A155572.P5093783960886696173

`∩[A002479(n+1), A155575(n+1)]`
-/

namespace A155572.P5093783960886696173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002479 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155575 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155572.P5093783960886696173

/-! ## A155572.P2463757067366803575

`∩[A004431(n+1), A155577(n+1)]`
-/

namespace A155572.P2463757067366803575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155577 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155572.P2463757067366803575

/-!
# A155573: Intersection of A000404, A154777 and A092572: N = a^2 + b^2 = c^2 + 2d^2 = e^2 + 3f^2 for some positive integers a,b,c,d,e,f.

The programs for A155573, there is no canonical definition to state claims against.
-/

/-! ## A155573.P15259115257930620548

`∩[A154777(n+1), A155560(n+1)]`
-/

namespace A155573.P15259115257930620548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154777 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155560 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155573.P15259115257930620548

/-! ## A155573.P1442048529320408754

`filter[A155576(n+1), A358769(#)]`
-/

namespace A155573.P1442048529320408754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155576 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358769 (f1 j).toNat = 1) n)

end

end A155573.P1442048529320408754

/-! ## A155573.P13724609670791820406

`filter[A155576(n+1), A358770(#)]`
-/

namespace A155573.P13724609670791820406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155576 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358770 (f1 j).toNat = 1) n)

end

end A155573.P13724609670791820406

/-! ## A155573.P12496377940343503519

`∩[A024614(n+1), A155576(n+1)]`
-/

namespace A155573.P12496377940343503519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024614 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155576 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155573.P12496377940343503519

/-! ## A155573.P8892556772841530071

`∩[A074628(n+1), A155576(n+1)]`
-/

namespace A155573.P8892556772841530071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074628 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155576 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155573.P8892556772841530071

/-!
# A155574: Intersection of A154777 and A092572: N = a^2 + 2b^2 = c^2 + 3d^2 for some positive integers a,b,c,d.

The programs for A155574, there is no canonical definition to state claims against.
-/

/-! ## A155574.P8766615413490892976

`∩[A092572(n+1), A154777(n+1)]`
-/

namespace A155574.P8766615413490892976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092572 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155574.P8766615413490892976

/-! ## A155574.P7412574087603246830

`∩[lt[0, A092573(n)], A154777(n+1)]`
-/

namespace A155574.P7412574087603246830
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092573 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155574.P7412574087603246830

/-! ## A155574.P3131040900817533920

`∩[lt[2, A033716(n)], A154777(n+1)]`
-/

namespace A155574.P3131040900817533920
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033716 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155574.P3131040900817533920

/-! ## A155574.P12090188765982710146

`∩[lt[4, A133692(n)²], A092572(n+1)]`
-/

namespace A155574.P12090188765982710146
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133692 n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155574.P12090188765982710146

/-! ## A155574.P15975218314790717892

`∩[lt[2, A133692(2*n)], A092572(n+2)]`
-/

namespace A155574.P15975218314790717892
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133692 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092572 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155574.P15975218314790717892

/-! ## A155574.P7309116451255594413

`∩[lt[1, A096936(n+1)]+1, A154777(n+1)]`
-/

namespace A155574.P7309116451255594413
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096936 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155574.P7309116451255594413

/-! ## A155574.P13410674224431720987

`∩[lt[1, A112298(n+1)]+1, A154777(n+1)]`
-/

namespace A155574.P13410674224431720987
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112298 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155574.P13410674224431720987

/-!
# A155575: Intersection of A000404 and A154778: N = a^2 + b^2 = c^2 + 5d^2 for some positive integers a,b,c,d.

The programs for A155575, there is no canonical definition to state claims against.
-/

/-! ## A155575.P12759479721411012683

`filter[A154778(n+1), A353814(#)]`
-/

namespace A155575.P12759479721411012683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154778 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353814 (f1 j).toNat = 1) n)

end

end A155575.P12759479721411012683

/-! ## A155575.P17650437372086112156

`lt[2, C(A033718(n), A025441(n))]`
-/

namespace A155575.P17650437372086112156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A033718 n).toNat (A025441 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A155575.P17650437372086112156

/-! ## A155575.P163460515344503369

`∩[A000404(n+1), A154778(n+1)]`
-/

namespace A155575.P163460515344503369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154778 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155575.P163460515344503369

/-! ## A155575.P10195096791744176151

`∩[A004431(n+1), A154778(n+1)]`
-/

namespace A155575.P10195096791744176151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154778 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155575.P10195096791744176151

/-! ## A155575.P2496065359230472358

`∩[A097268(n+1), A154778(n+1)]`
-/

namespace A155575.P2496065359230472358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097268 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154778 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155575.P2496065359230472358

/-! ## A155575.P2605071290870756981

`∩[A100829(n+1), A154778(n+1)]`
-/

namespace A155575.P2605071290870756981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100829 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154778 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155575.P2605071290870756981

/-! ## A155575.P18338369576746173105

`∩[lt[2, A033718(n)], A097268(n+1)]`
-/

namespace A155575.P18338369576746173105
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033718 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097268 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155575.P18338369576746173105

/-! ## A155575.P12299900513794189972

`∩[lt[2, A028586(2*n)], A097268(n+1)]`
-/

namespace A155575.P12299900513794189972
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028586 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097268 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155575.P12299900513794189972

/-! ## A155575.P6912965475289410519

`∩[lt[0, A216279(n+1)]+1, A097268(n+1)]`
-/

namespace A155575.P6912965475289410519
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216279 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097268 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155575.P6912965475289410519

/-! ## A155575.P10852944312217941664

`lt[A010168(A033718(n)), A063725(n)]`
-/

namespace A155575.P10852944312217941664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010168 (A033718 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A155575.P10852944312217941664

/-!
# A155576: Intersection of A000404 and A155716: N = a^2 + b^2 = c^2 + 6d^2 for some positive integers a,b,c,d.

The programs for A155576, there is no canonical definition to state claims against.
-/

/-! ## A155576.P10309947509260873362

`filter[A155716(1+n), A353814(#)]`
-/

namespace A155576.P10309947509260873362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155716 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353814 (f1 j).toNat = 1) n)

end

end A155576.P10309947509260873362

/-! ## A155576.P15217449896333561475

`∩[A000404(n+1), A155716(n+1)]`
-/

namespace A155576.P15217449896333561475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155716 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155576.P15217449896333561475

/-! ## A155576.P8936421258991600564

`∩[A004431(n+1), A155716(n+1)]`
-/

namespace A155576.P8936421258991600564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155716 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155576.P8936421258991600564

/-! ## A155576.P12526492022655257877

`∩[A100829(n+1), A155716(n+1)]`
-/

namespace A155576.P12526492022655257877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100829 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155716 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155576.P12526492022655257877

/-! ## A155576.P17739553351185101958

`lt[A010168(A046113(n)), A063725(n)]`
-/

namespace A155576.P17739553351185101958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010168 (A046113 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A155576.P17739553351185101958

/-!
# A155577: Intersection of A154777 and A154778: N = a^2 + 2b^2 = c^2 + 5d^2 for some positive integers a,b,c,d.

The programs for A155577, there is no canonical definition to state claims against.
-/

/-! ## A155577.P4995240253629931246

`∩[A154777(n+1), A154778(n+1)]`
-/

namespace A155577.P4995240253629931246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154777 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154778 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155577.P4995240253629931246

/-! ## A155577.P6760288376028289570

`∩[lt[2, A033718(n)], A154777(n+1)]`
-/

namespace A155577.P6760288376028289570
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033718 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155577.P6760288376028289570

/-! ## A155577.P4719460345823901940

`∩[lt[2, A028586(2*n)], A154777(n+1)]`
-/

namespace A155577.P4719460345823901940
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028586 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155577.P4719460345823901940

/-! ## A155577.P2067654220676384729

`∩[lt[0, A216279(n+1)]+1, A154777(n+1)]`
-/

namespace A155577.P2067654220676384729
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216279 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155577.P2067654220676384729

/-! ## A155577.P4368714396658530875

`∩[lt[1, A111949(n+1)]+1, A154777(n+1)]`
-/

namespace A155577.P4368714396658530875
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111949 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155577.P4368714396658530875

/-!
# A155578: Intersection of A000404 and A155717: N = a^2 + b^2 = c^2 + 7*d^2 for some positive integers a,b,c,d.

The programs for A155578, there is no canonical definition to state claims against.
-/

/-! ## A155578.P9358450199447924927

`∩[A000404(n+1), A155717(n+1)]`
-/

namespace A155578.P9358450199447924927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155578.P9358450199447924927

/-! ## A155578.P3924293545785534715

`∩[A097268(n+1), A155717(n+1)]`
-/

namespace A155578.P3924293545785534715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097268 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155578.P3924293545785534715

/-! ## A155578.P8020289832446237479

`∩[A100829(n+1), A155717(n+1)]`
-/

namespace A155578.P8020289832446237479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100829 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155578.P8020289832446237479

/-! ## A155578.P14903929724058792534

`∩[lt[2, A033719(n)], A097268(n+1)]`
-/

namespace A155578.P14903929724058792534
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033719 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097268 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155578.P14903929724058792534

/-! ## A155578.P1634664849819521597

`∩[lt[13^(n%4-1), A063725(n)], A155717(n+1)]`
-/

namespace A155578.P1634664849819521597
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (13 : ℚ) ^ (((n % 4 : ℕ) : ℤ) - 1 : ℤ)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℚ)) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A155578.P1634664849819521597

/-!
# A155579: Recursive sequence (n+1)*a(n) = 3*(3*n-2)*a(n-1), a(0) = 2.

The programs for A155579, the canonical program `A155579.P9743455769077789618` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155579 has offset 0).

The definition of A155579 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155579.P9743455769077789618

`3*(3-5/(n+1))*a(n-1)` with `a(0)=2`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155579

/-- `3*(3-5/(n+1))*a(n-1)` -/
def P9743455769077789618.Spec : Prop :=
  ∀ n, P9743455769077789618.a n = (A155579 n : ℚ)

end A155579

/-! ## A155579.P17142601585662706220

`A004989(n+1)/A004990(n+1)*A097188(n)`
-/

namespace A155579.P17142601585662706220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004989 (n + 1) : ℚ) / (A004990 (n + 1) : ℚ) * (A097188 n : ℚ)

end

end A155579.P17142601585662706220

namespace A155579

/-- `A004989(n+1)/A004990(n+1)*A097188(n)` -/
def P17142601585662706220.Spec : Prop :=
  ∀ n, P17142601585662706220.a n = (A155579 n : ℚ)

end A155579

/-! ## A155579.P7405365727872007799

`2/(n+1)*A004987(n)`
-/

namespace A155579.P7405365727872007799
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (n + 1 : ℚ) * (A004987 n : ℚ)

end

end A155579.P7405365727872007799

namespace A155579

/-- `2/(n+1)*A004987(n)` -/
def P7405365727872007799.Spec : Prop :=
  ∀ n, P7405365727872007799.a n = (A155579 n : ℚ)

end A155579

/-! ## A155579.P15427303200822731108

`3*A004987(n)-A034171(n)`
-/

namespace A155579.P15427303200822731108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A004987 n - A034171 n

end

end A155579.P15427303200822731108

namespace A155579

/-- `3*A004987(n)-A034171(n)` -/
def P15427303200822731108.Spec : Prop :=
  ∀ n, P15427303200822731108.a n = A155579 n

end A155579

/-! ## A155579.P12353972296372349719

`2/A016777(n)*A034171(n)`
-/

namespace A155579.P12353972296372349719
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A016777 n : ℚ) * (A034171 n : ℚ)

end

end A155579.P12353972296372349719

namespace A155579

/-- `2/A016777(n)*A034171(n)` -/
def P12353972296372349719.Spec : Prop :=
  ∀ n, P12353972296372349719.a n = (A155579 n : ℚ)

end A155579

/-! ## A155579.P14578456420668590284

`Δ[A004987(n)]/A016813(n)`
-/

namespace A155579.P14578456420668590284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004987 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A016813 n : ℚ)

end

end A155579.P14578456420668590284

namespace A155579

/-- `Δ[A004987(n)]/A016813(n)` -/
def P14578456420668590284.Spec : Prop :=
  ∀ n, P14578456420668590284.a n = (A155579 n : ℚ)

end A155579

/-! ## A155579.P5978292986364440484

`Δ[A004987(n)]/ratio[A007696(n)]`
-/

namespace A155579.P5978292986364440484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004987 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007696 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / ((f2 (n + 1) : ℚ) / (f2 n : ℚ))

end

end A155579.P5978292986364440484

namespace A155579

/-- `Δ[A004987(n)]/ratio[A007696(n)]` -/
def P5978292986364440484.Spec : Prop :=
  ∀ n, P5978292986364440484.a n = (A155579 n : ℚ)

end A155579

/-!
# A155580: a(n)=If[IntegerQ[((3*n - 2)/( n + 1))*a(n - 1)], ((3*n - 2)/(n + 1))* a(n - 1), If[IntegerQ[((4*n - 2)/(n + 1))*a( n - 1)], ((4*n - 2)/(n + 1))*a(n - 1), n*a(n - 1)]].

The programs for A155580, there is no canonical definition to state claims against.
-/

/-! ## A155580.P8586664240097355477

`A018321(round(cosh(log(acot(n))))+C(n, 2))`
-/

namespace A155580.P8586664240097355477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018321 (SequenceMachineLib.roundAway (Real.cosh (Real.log (SequenceMachineLib.acot (n : ℝ)))) + (Nat.choose n 2 : ℤ)).toNat

end

end A155580.P8586664240097355477

/-! ## A155580.P1791851370629860603

`A265769(a(n-1))-1` with `a(0)=1, a(1)=1, a(2)=2, a(3)=5`
-/

namespace A155580.P1791851370629860603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 5] fun n a =>
  A265769 (a (n - 1)).toNat - 1

end

end A155580.P1791851370629860603

/-! ## A155580.P13247826310584647895

`A219842(∑[n*a(n-1)]+1)` with `a(0)=3`
-/

namespace A155580.P13247826310584647895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  n * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219842 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A155580.P13247826310584647895

/-!
# A155581: a(n)=If[IntegerQ[((6*n - 4)/( n + 1))*a(n - 1)], ((6*n - 4)/(n + 1))* a(n - 1), If[IntegerQ[((4*n - 2)/(n + 1))*a( n - 1)], ((4*n - 2)/(n + 1))*a(n - 1), n*a(n - 1)]].

The programs for A155581, there is no canonical definition to state claims against.
-/

/-! ## A155581.P6499519227772336071

`A298479(A095892(n)+A052103(n))`
-/

namespace A155581.P6499519227772336071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298479 (A095892 n + A052103 n).toNat

end

end A155581.P6499519227772336071

/-!
# A155582: See Mathematica program for definition.

The programs for A155582, there is no canonical definition to state claims against.
-/

/-! ## A155582.P7583053828538222605

`A256435(A129276(n)+1)`
-/

namespace A155582.P7583053828538222605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256435 (A129276 n + 1).toNat

end

end A155582.P7583053828538222605

/-! ## A155582.P14276662393441710660

`∏{e}[A063539(A157273(n)), #]`
-/

namespace A155582.P14276662393441710660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063539 (A157273 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A155582.P14276662393441710660

/-! ## A155582.P17168859779900412857

`A341594(A220786(n+1))+1`
-/

namespace A155582.P17168859779900412857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341594 (A220786 (n + 1)).toNat + 1

end

end A155582.P17168859779900412857

/-! ## A155582.P1223155278714574285

`∑{e}[A274059(A196863(n+1)), #]`
-/

namespace A155582.P1223155278714574285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274059 (A196863 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A155582.P1223155278714574285

/-! ## A155582.P16200682535555702693

`A006530(A196863(n+1)^A099774(n+1))`
-/

namespace A155582.P16200682535555702693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (SequenceMachineLib.roundAway ((A196863 (n + 1) : ℚ) ^ (A099774 (n + 1) : ℤ))).toNat

end

end A155582.P16200682535555702693

/-!
# A155584: Array, read by antidiagonals, of n-th strobogrammatic number in base k.

The programs for A155584, there is no canonical definition to state claims against.
-/

/-! ## A155584.P6566545172332204887

`A025691(n+1)+A023416(A304320(n+1))`
-/

namespace A155584.P6566545172332204887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025691 (n + 1) + A023416 (A304320 (n + 1)).toNat

end

end A155584.P6566545172332204887

/-! ## A155584.P11637992677100026498

`lcm(A000120(A291774(n+1)), A276172(n+1))`
-/

namespace A155584.P11637992677100026498
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000120 (A291774 (n + 1)).toNat) (A276172 (n + 1))

end

end A155584.P11637992677100026498

/-! ## A155584.P8434283074502193089

`A196062(A079474(n+1))`
-/

namespace A155584.P8434283074502193089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196062 (A079474 (n + 1)).toNat

end

end A155584.P8434283074502193089

/-! ## A155584.P15691623238665847650

`A303370(A265882(n+1))`
-/

namespace A155584.P15691623238665847650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303370 (A265882 (n + 1)).toNat

end

end A155584.P15691623238665847650

/-! ## A155584.P1528695423980409136

`A111972(A364074(n+2))`
-/

namespace A155584.P1528695423980409136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111972 (A364074 (n + 2)).toNat

end

end A155584.P1528695423980409136

/-!
# A155585: a(n) = 2^n*E(n, 1) where E(n, x) are the Euler polynomials.

The programs for A155585, there is no canonical definition to state claims against.
-/

/-! ## A155585.P8210746804104846083

`A398998(∑[n])`
-/

namespace A155585.P8210746804104846083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398998 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A155585.P8210746804104846083

/-! ## A155585.P12920822605586728454

`A209849(∑[n]+1)`
-/

namespace A155585.P12920822605586728454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209849 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A155585.P12920822605586728454

/-! ## A155585.P13413662419689095267

`(1-and(2, n))*A009006(n)`
-/

namespace A155585.P13413662419689095267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (Nat.land 2 n : ℤ)) * A009006 n

end

end A155585.P13413662419689095267

/-! ## A155585.P17871967484512501221

`∑{#}[n, C(n, #)*A122045(#)]`
-/

namespace A155585.P17871967484512501221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A122045 k

end

end A155585.P17871967484512501221

/-! ## A155585.P13941192455445667594

`(1-and(2, n))*A108040(∑[n])`
-/

namespace A155585.P13941192455445667594
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (Nat.land 2 n : ℤ)) * A108040 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A155585.P13941192455445667594

/-! ## A155585.P11743657682616647092

`∑{#}[n, A119879(C(n+1, 2)+#)]`
-/

namespace A155585.P11743657682616647092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A119879 (Nat.choose (n + 1) 2 + k)

end

end A155585.P11743657682616647092

/-! ## A155585.P1114983782981098297

`∑{#}[n, (-1)^(n-#)*C(n, #)*A119880(#)]`
-/

namespace A155585.P1114983782981098297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A119880 k : ℚ)

end

end A155585.P1114983782981098297

/-! ## A155585.P9018585646710727283

`A009570(n)+A009126(n)`
-/

namespace A155585.P9018585646710727283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009570 n + A009126 n

end

end A155585.P9018585646710727283

/-! ## A155585.P1928160547517083042

`A122045(n)-A163747(n)`
-/

namespace A155585.P1928160547517083042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122045 n - A163747 n

end

end A155585.P1928160547517083042

/-! ## A155585.P2163952864754218946

`A009006(n)*A057077(n)`
-/

namespace A155585.P2163952864754218946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009006 n * A057077 n

end

end A155585.P2163952864754218946

/-!
# A155586: A modified Catalan sequence array.

The programs for A155586, there is no canonical definition to state claims against.
-/

/-! ## A155586.P4916135188716005941

`abs(A343233(abs(1-n)))`
-/

namespace A155586.P4916135188716005941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(A343233 |1 - (n : ℤ)|.toNat)|

end

end A155586.P4916135188716005941

/-! ## A155586.P13561733264657504739

`A000108(col(n-col(n)-col(n)))`
-/

namespace A155586.P13561733264657504739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (SequenceMachineLib.triCol ((n : ℤ) - (SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat)

end

end A155586.P13561733264657504739

/-! ## A155586.P7711014875224296439

`A120588(A193592(n))`
-/

namespace A155586.P7711014875224296439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 (A193592 n).toNat

end

end A155586.P7711014875224296439

/-! ## A155586.P13995767286994355914

`A091894(A193592(n)²)`
-/

namespace A155586.P13995767286994355914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091894 (A193592 n ^ 2).toNat

end

end A155586.P13995767286994355914

/-! ## A155586.P16796850757452440290

`A069739(A057728(n+1))`
-/

namespace A155586.P16796850757452440290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069739 (A057728 (n + 1)).toNat

end

end A155586.P16796850757452440290

/-! ## A155586.P3704360030124012787

`A122698(2^A193592(n))`
-/

namespace A155586.P3704360030124012787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122698 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A193592 n : ℤ))).toNat

end

end A155586.P3704360030124012787

/-! ## A155586.P8987267797593196308

`A039599(C(A193592(n), 2))`
-/

namespace A155586.P8987267797593196308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039599 (Nat.choose (A193592 n).toNat 2)

end

end A155586.P8987267797593196308

/-! ## A155586.P11915167200212856069

`gcd(A073423(n), A106270(n))`
-/

namespace A155586.P11915167200212856069
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A073423 n) (A106270 n)

end

end A155586.P11915167200212856069

/-!
# A155587: Expansion of (1 + x*c(x))/(1 - x), where c(x) is the g.f. of A000108.

The programs for A155587, the canonical program `A155587.P7484894017318581983` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155587 has offset 0).

The definition of A155587 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155587.P14207092178001655826

`∑[(4-6/n)*a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A155587.P14207092178001655826
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  (4 - 6 / (n : ℚ)) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155587.P14207092178001655826

namespace A155587

/-- `∑[(4-6/n)*a(n-1)]` -/
def P14207092178001655826.Spec : Prop :=
  ∀ n, P14207092178001655826.a n = (A155587 n : ℚ)

end A155587

/-! ## A155587.P7484894017318581983

`∑[A120588(n)]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A155587

/-- `∑[A120588(n)]` -/
def P7484894017318581983.Spec : Prop :=
  ∀ n, P7484894017318581983.a n = A155587 n

theorem P7484894017318581983.correct : P7484894017318581983.Spec := by
  intro n
  simp only [A155587]

end A155587

/-! ## A155587.P11980103963609417886

`A166588(2*n)`
-/

namespace A155587.P11980103963609417886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166588 (2 * n)

end

end A155587.P11980103963609417886

namespace A155587

/-- `A166588(2*n)` -/
def P11980103963609417886.Spec : Prop :=
  ∀ n, P11980103963609417886.a n = A155587 n

end A155587

/-! ## A155587.P4054369671633252358

`∑[abs(A115140(n))]`
-/

namespace A155587.P4054369671633252358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A115140 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155587.P4054369671633252358

namespace A155587

/-- `∑[abs(A115140(n))]` -/
def P4054369671633252358.Spec : Prop :=
  ∀ n, P4054369671633252358.a n = A155587 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P4054369671633252358.correct : P4054369671633252358.Spec := by
  sequence_tactic Tactics.offset_window_closers [A155587] [A155587.P4054369671633252358.f1, A155587.P4054369671633252358.a, A155587.P7484894017318581983.f1, A155587.P7484894017318581983.a] []

end A155587

/-! ## A155587.P3924013979347024187

`abs(∑[A246432(n)])`
-/

namespace A155587.P3924013979347024187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246432 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A155587.P3924013979347024187

namespace A155587

/-- `abs(∑[A246432(n)])` -/
def P3924013979347024187.Spec : Prop :=
  ∀ n, P3924013979347024187.a n = A155587 n

end A155587

/-! ## A155587.P3625617393458708280

`∑[A000108(abs(1-n))]`
-/

namespace A155587.P3625617393458708280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155587.P3625617393458708280

namespace A155587

/-- `∑[A000108(abs(1-n))]` -/
def P3625617393458708280.Spec : Prop :=
  ∀ n, P3625617393458708280.a n = A155587 n

end A155587

/-! ## A155587.P14419841345491531573

`∑[abs(∑[A115142(n)])]-n`
-/

namespace A155587.P14419841345491531573
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115142 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f2 j|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A155587.P14419841345491531573

namespace A155587

/-- `∑[abs(∑[A115142(n)])]-n` -/
def P14419841345491531573.Spec : Prop :=
  ∀ n, P14419841345491531573.a n = A155587 n

end A155587

/-! ## A155587.P17578343238214387195

`∑[A126120(abs(2*(1-n)))]`
-/

namespace A155587.P17578343238214387195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126120 |2 * (1 - (n : ℤ))|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155587.P17578343238214387195

namespace A155587

/-- `∑[A126120(abs(2*(1-n)))]` -/
def P17578343238214387195.Spec : Prop :=
  ∀ n, P17578343238214387195.a n = A155587 n

end A155587

/-! ## A155587.P8169274445042029870

`∑[ceil(A089408(2*n)/2)]`
-/

namespace A155587.P8169274445042029870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A089408 (2 * n) : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155587.P8169274445042029870

namespace A155587

/-- `∑[ceil(A089408(2*n)/2)]` -/
def P8169274445042029870.Spec : Prop :=
  ∀ n, P8169274445042029870.a n = A155587 n

end A155587

/-! ## A155587.P3833050010142398275

`a(n-1)-A115141(n)` with `a(0)=1, a(1)=2`
-/

namespace A155587.P3833050010142398275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) - A115141 n

end

end A155587.P3833050010142398275

namespace A155587

/-- `a(n-1)-A115141(n)` -/
def P3833050010142398275.Spec : Prop :=
  ∀ n, P3833050010142398275.a n = A155587 n

end A155587

/-! ## A155587.P16746914722672218878

`a(n-1)+A000108(n-1)` with `a(0)=1`
-/

namespace A155587.P16746914722672218878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A000108 (n - 1)

end

end A155587.P16746914722672218878

namespace A155587

/-- `a(n-1)+A000108(n-1)` -/
def P16746914722672218878.Spec : Prop :=
  ∀ n, P16746914722672218878.a n = A155587 n

end A155587

/-! ## A155587.P10103746131101259111

`A075163(A008578(n+1))`
-/

namespace A155587.P10103746131101259111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075163 (A008578 (n + 1)).toNat

end

end A155587.P10103746131101259111

namespace A155587

/-- `A075163(A008578(n+1))` -/
def P10103746131101259111.Spec : Prop :=
  ∀ n, P10103746131101259111.a n = A155587 n

end A155587

/-! ## A155587.P3862764542466795168

`∑[abs(A105523(A004273(n)))]`
-/

namespace A155587.P3862764542466795168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A105523 (A004273 n).toNat|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155587.P3862764542466795168

namespace A155587

/-- `∑[abs(A105523(A004273(n)))]` -/
def P3862764542466795168.Spec : Prop :=
  ∀ n, P3862764542466795168.a n = A155587 n

end A155587

/-! ## A155587.P15478122826319380754

`∑[A097331(record[A006369(n)])]`
-/

namespace A155587.P15478122826319380754
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006369 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097331 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155587.P15478122826319380754

namespace A155587

/-- `∑[A097331(record[A006369(n)])]` -/
def P15478122826319380754.Spec : Prop :=
  ∀ n, P15478122826319380754.a n = A155587 n

end A155587

/-! ## A155587.P6201453439597034119

`2-A033999(n)*A099324(n)`
-/

namespace A155587.P6201453439597034119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A033999 n * A099324 n

end

end A155587.P6201453439597034119

namespace A155587

/-- `2-A033999(n)*A099324(n)` -/
def P6201453439597034119.Spec : Prop :=
  ∀ n, P6201453439597034119.a n = A155587 n

end A155587

/-! ## A155587.P856724686397076944

`∑[A028304(A004277(abs(1-n)))]`
-/

namespace A155587.P856724686397076944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028304 (A004277 |1 - (n : ℤ)|.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155587.P856724686397076944

namespace A155587

/-- `∑[A028304(A004277(abs(1-n)))]` -/
def P856724686397076944.Spec : Prop :=
  ∀ n, P856724686397076944.a n = A155587 n

end A155587

/-! ## A155587.P8636101303821602189

`(3-A106191(n))/2`
-/

namespace A155587.P8636101303821602189
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 - A106191 n : ℚ) / 2

end

end A155587.P8636101303821602189

namespace A155587

/-- `(3-A106191(n))/2` -/
def P8636101303821602189.Spec : Prop :=
  ∀ n, P8636101303821602189.a n = (A155587 n : ℚ)

end A155587

/-! ## A155587.P7397895095447088264

`A014138(n)-A120304(n)`
-/

namespace A155587.P7397895095447088264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014138 n - A120304 n

end

end A155587.P7397895095447088264

namespace A155587

/-- `A014138(n)-A120304(n)` -/
def P7397895095447088264.Spec : Prop :=
  ∀ n, P7397895095447088264.a n = A155587 n

end A155587

/-! ## A155587.P10572553236404044604

`A081293(n)-A131428(n)`
-/

namespace A155587.P10572553236404044604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081293 n - A131428 n

end

end A155587.P10572553236404044604

namespace A155587

/-- `A081293(n)-A131428(n)` -/
def P10572553236404044604.Spec : Prop :=
  ∀ n, P10572553236404044604.a n = A155587 n

end A155587

/-! ## A155587.P4289812342770152293

`∑[A378145(∑[n])]`
-/

namespace A155587.P4289812342770152293
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378145 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155587.P4289812342770152293

namespace A155587

/-- `∑[A378145(∑[n])]` -/
def P4289812342770152293.Spec : Prop :=
  ∀ n, P4289812342770152293.a n = A155587 n

end A155587

/-!
# A155588: a(n) = 5^n + 2^n - 1^n.

The programs for A155588, the canonical program `A155588.P8924744068557299207` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155588 has offset 0).

The definition of A155588 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5^n+2^n-1` (program `A155588.P8924744068557299207`, by `A155588.P8924744068557299207.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155588.P8924744068557299207

`5^n+2^n-1`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155588

/-- `5^n+2^n-1` -/
def P8924744068557299207.Spec : Prop :=
  ∀ n, P8924744068557299207.a n = A155588 n

theorem P8924744068557299207.correct : P8924744068557299207.Spec := by
  intro n
  simp only [A155588]

end A155588

/-! ## A155588.P4983519891696828329

`ogf((1-2x-3x^2)/(1-8x+17x^2-10x^3))`
-/

namespace A155588.P4983519891696828329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -3] [1, -8, 17, -10] n

end

end A155588.P4983519891696828329

namespace A155588

/-- `ogf((1-2x-3x^2)/(1-8x+17x^2-10x^3))` -/
def P4983519891696828329.Spec : Prop :=
  ∀ n, P4983519891696828329.a n = A155588 n

/-- Found by the tactic `generating_function`. -/
theorem P4983519891696828329.correct : P4983519891696828329.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155588, Nat.add_sub_cancel, A155588.P4983519891696828329.a, A155588.P8924744068557299207.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155588

/-! ## A155588.P11283680829122865363

`5^n+2^n-1^n`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A155588.P11283680829122865363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ n + 2 ^ n : ℤ) - (1 ^ n : ℤ)

end

end A155588.P11283680829122865363

namespace A155588

/-- `5^n+2^n-1^n` -/
def P11283680829122865363.Spec : Prop :=
  ∀ n, P11283680829122865363.a n = A155588 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11283680829122865363.correct : P11283680829122865363.Spec := by
  intro n
  simp only [A155588, Nat.add_sub_cancel, A155588.P11283680829122865363.a, A155588.P8924744068557299207.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A155588

/-! ## A155588.P5995904235142004305

`7*a(n-1)-10*a(n-2)-4` with `a(0)=1, a(1)=6`
-/

namespace A155588.P5995904235142004305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  7 * a (n - 1) - 10 * a (n - 2) - 4

end

end A155588.P5995904235142004305

namespace A155588

/-- `7*a(n-1)-10*a(n-2)-4` -/
def P5995904235142004305.Spec : Prop :=
  ∀ n, P5995904235142004305.a n = A155588 n

/-- Found by the tactic `recursion_induction`. -/
theorem P5995904235142004305.correct : P5995904235142004305.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A155588, Nat.add_sub_cancel, A155588.P5995904235142004305.a, A155588.P8924744068557299207.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A155588, Nat.add_sub_cancel, A155588.P5995904235142004305.a, A155588.P8924744068557299207.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A155588

/-! ## A155588.P2249192094124205384

`∑[ogf((1-2x-3x^2)/(1-7x+10x^2))]`
-/

namespace A155588.P2249192094124205384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -3] [1, -7, 10] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155588.P2249192094124205384

namespace A155588

/-- `∑[ogf((1-2x-3x^2)/(1-7x+10x^2))]` -/
def P2249192094124205384.Spec : Prop :=
  ∀ n, P2249192094124205384.a n = A155588 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2249192094124205384.correct : P2249192094124205384.Spec := by
  sequence_tactic Tactics.keepers_merged [A155588] [A155588.P2249192094124205384.f1, A155588.P2249192094124205384.a, A155588.P8924744068557299207.a] []

end A155588

/-! ## A155588.P3620626258017889741

`xor(-(2^n+5^n), -1)`
-/

namespace A155588.P3620626258017889741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-(2 ^ n + 5 ^ n : ℤ)) (-1)

end

end A155588.P3620626258017889741

namespace A155588

/-- `xor(-(2^n+5^n), -1)` -/
def P3620626258017889741.Spec : Prop :=
  ∀ n, P3620626258017889741.a n = A155588 n

end A155588

/-! ## A155588.P7248570587805214272

`abs(2-A074501(n))`
-/

namespace A155588.P7248570587805214272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A074501 n|

end

end A155588.P7248570587805214272

namespace A155588

/-- `abs(2-A074501(n))` -/
def P7248570587805214272.Spec : Prop :=
  ∀ n, P7248570587805214272.a n = A155588 n

end A155588

/-! ## A155588.P10235768325944089853

`∑[A131577(n)+A005054(n)]`
-/

namespace A155588.P10235768325944089853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n + A005054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155588.P10235768325944089853

namespace A155588

/-- `∑[A131577(n)+A005054(n)]` -/
def P10235768325944089853.Spec : Prop :=
  ∀ n, P10235768325944089853.a n = A155588 n

end A155588

/-! ## A155588.P7918777909239415748

`abs(A028243(n+1)-A135160(n))`
-/

namespace A155588.P7918777909239415748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A028243 (n + 1) - A135160 n|

end

end A155588.P7918777909239415748

namespace A155588

/-- `abs(A028243(n+1)-A135160(n))` -/
def P7918777909239415748.Spec : Prop :=
  ∀ n, P7918777909239415748.a n = A155588 n

end A155588

/-! ## A155588.P10540388091976469643

`abs(2-(A155596(n)+A155559(n+1)))`
-/

namespace A155588.P10540388091976469643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (A155596 n + A155559 (n + 1))|

end

end A155588.P10540388091976469643

namespace A155588

/-- `abs(2-(A155596(n)+A155559(n+1)))` -/
def P10540388091976469643.Spec : Prop :=
  ∀ n, P10540388091976469643.a n = A155588 n

end A155588

/-! ## A155588.P18156952790917078540

`abs(1-(A104745(n)+A000079(n)-n))`
-/

namespace A155588.P18156952790917078540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (A104745 n + A000079 n - (n : ℤ))|

end

end A155588.P18156952790917078540

namespace A155588

/-- `abs(1-(A104745(n)+A000079(n)-n))` -/
def P18156952790917078540.Spec : Prop :=
  ∀ n, P18156952790917078540.a n = A155588 n

end A155588

/-! ## A155588.P13400729401107569146

`Δ[A003463(n)+A000295(n)]`
-/

namespace A155588.P13400729401107569146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003463 n + A000295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155588.P13400729401107569146

namespace A155588

/-- `Δ[A003463(n)+A000295(n)]` -/
def P13400729401107569146.Spec : Prop :=
  ∀ n, P13400729401107569146.a n = A155588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13400729401107569146.correct : P13400729401107569146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155588] [A155588.P13400729401107569146.f1, A155588.P13400729401107569146.a, A155588.P8924744068557299207.a] [A000295, A000295.P9955939544913215267.a, A003463, A003463.P9179413395597355560.a]

end A155588

/-! ## A155588.P1126503068368397053

`record[A230445(n)+A191702(n+1)]`
-/

namespace A155588.P1126503068368397053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230445 n + A191702 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155588.P1126503068368397053

namespace A155588

/-- `record[A230445(n)+A191702(n+1)]` -/
def P1126503068368397053.Spec : Prop :=
  ∀ n, P1126503068368397053.a n = A155588 n

end A155588

/-!
# A155589: a(n) = 6^n + 2^n - 1.

The programs for A155589, the canonical program `A155589.P17710979720063210091` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155589 has offset 0).

The definition of A155589 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6^n+2^n-1` (program `A155589.P17710979720063210091`, by `A155589.P17710979720063210091.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155589.P17710979720063210091

`6^n+2^n-1`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155589

/-- `6^n+2^n-1` -/
def P17710979720063210091.Spec : Prop :=
  ∀ n, P17710979720063210091.a n = A155589 n

theorem P17710979720063210091.correct : P17710979720063210091.Spec := by
  intro n
  simp only [A155589]

end A155589

/-! ## A155589.P6117994851288528049

`ogf((1-2x-4x^2)/(1-9x+20x^2-12x^3))`
-/

namespace A155589.P6117994851288528049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -4] [1, -9, 20, -12] n

end

end A155589.P6117994851288528049

namespace A155589

/-- `ogf((1-2x-4x^2)/(1-9x+20x^2-12x^3))` -/
def P6117994851288528049.Spec : Prop :=
  ∀ n, P6117994851288528049.a n = A155589 n

/-- Found by the tactic `generating_function`. -/
theorem P6117994851288528049.correct : P6117994851288528049.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155589, Nat.add_sub_cancel, A155589.P6117994851288528049.a, A155589.P17710979720063210091.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155589

/-! ## A155589.P15901412758502051387

`8*a(n-1)-12*a(n-2)-5` with `a(0)=1, a(1)=7`
-/

namespace A155589.P15901412758502051387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n a =>
  8 * a (n - 1) - 12 * a (n - 2) - 5

end

end A155589.P15901412758502051387

namespace A155589

/-- `8*a(n-1)-12*a(n-2)-5` -/
def P15901412758502051387.Spec : Prop :=
  ∀ n, P15901412758502051387.a n = A155589 n

/-- Found by the tactic `recursion_induction`. -/
theorem P15901412758502051387.correct : P15901412758502051387.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A155589, Nat.add_sub_cancel, A155589.P15901412758502051387.a, A155589.P17710979720063210091.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A155589, Nat.add_sub_cancel, A155589.P15901412758502051387.a, A155589.P17710979720063210091.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A155589

/-! ## A155589.P9420656630917012352

`or(6^n, ∑[2^n])`
-/

namespace A155589.P9420656630917012352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (6 ^ n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A155589.P9420656630917012352

namespace A155589

/-- `or(6^n, ∑[2^n])` -/
def P9420656630917012352.Spec : Prop :=
  ∀ n, (P9420656630917012352.a n : ℤ) = A155589 n

end A155589

/-! ## A155589.P7299228983220794294

`xor(2^n-1, 6^n)`
-/

namespace A155589.P7299228983220794294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((2 ^ n : ℤ) - 1) (6 ^ n : ℤ)

end

end A155589.P7299228983220794294

namespace A155589

/-- `xor(2^n-1, 6^n)` -/
def P7299228983220794294.Spec : Prop :=
  ∀ n, P7299228983220794294.a n = A155589 n

end A155589

/-! ## A155589.P8589508785810523429

`abs(or(2^n-1, 6^n))`
-/

namespace A155589.P8589508785810523429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor ((2 ^ n : ℤ) - 1) (6 ^ n : ℤ)|

end

end A155589.P8589508785810523429

namespace A155589

/-- `abs(or(2^n-1, 6^n))` -/
def P8589508785810523429.Spec : Prop :=
  ∀ n, P8589508785810523429.a n = A155589 n

end A155589

/-! ## A155589.P13737405005617983955

`abs(1-A074601(n))`
-/

namespace A155589.P13737405005617983955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A074601 n|

end

end A155589.P13737405005617983955

namespace A155589

/-- `abs(1-A074601(n))` -/
def P13737405005617983955.Spec : Prop :=
  ∀ n, P13737405005617983955.a n = A155589 n

end A155589

/-! ## A155589.P7099279496542083947

`abs(2-A074502(n))`
-/

namespace A155589.P7099279496542083947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A074502 n|

end

end A155589.P7099279496542083947

namespace A155589

/-- `abs(2-A074502(n))` -/
def P7099279496542083947.Spec : Prop :=
  ∀ n, P7099279496542083947.a n = A155589 n

end A155589

/-! ## A155589.P11320294318102067498

`∑[abs(Δ[A092807(n)])]`
-/

namespace A155589.P11320294318102067498
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092807 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155589.P11320294318102067498

namespace A155589

/-- `∑[abs(Δ[A092807(n)])]` -/
def P11320294318102067498.Spec : Prop :=
  ∀ n, P11320294318102067498.a n = A155589 n

end A155589

/-! ## A155589.P13698335834162436135

`Δ[A003464(n)+A000295(n)]`
-/

namespace A155589.P13698335834162436135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003464 n + A000295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155589.P13698335834162436135

namespace A155589

/-- `Δ[A003464(n)+A000295(n)]` -/
def P13698335834162436135.Spec : Prop :=
  ∀ n, P13698335834162436135.a n = A155589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13698335834162436135.correct : P13698335834162436135.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155589] [A155589.P13698335834162436135.f1, A155589.P13698335834162436135.a, A155589.P17710979720063210091.a] [A000295, A000295.P9955939544913215267.a, A003464, A003464.P5796604965084250752.a]

end A155589

/-! ## A155589.P4280792028033074865

`∑[A074601(n)-A092807(n)]`
-/

namespace A155589.P4280792028033074865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074601 n - A092807 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155589.P4280792028033074865

namespace A155589

/-- `∑[A074601(n)-A092807(n)]` -/
def P4280792028033074865.Spec : Prop :=
  ∀ n, P4280792028033074865.a n = A155589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4280792028033074865.correct : P4280792028033074865.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155589] [A155589.P4280792028033074865.f1, A155589.P4280792028033074865.a, A155589.P17710979720063210091.a] [A074601, A074601.P15053699154710411113.a, A092807, A092807.P7830710792441340514.a]

end A155589

/-! ## A155589.P18053335643774174869

`∑[A052934(n)+Δ[A011782(n)]]`
-/

namespace A155589.P18053335643774174869
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052934 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155589.P18053335643774174869

namespace A155589

/-- `∑[A052934(n)+Δ[A011782(n)]]` -/
def P18053335643774174869.Spec : Prop :=
  ∀ n, P18053335643774174869.a n = A155589 n

end A155589

/-! ## A155589.P13435337861551292367

`∑[A052934(n)+A034008(n+1)]`
-/

namespace A155589.P13435337861551292367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052934 n + A034008 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155589.P13435337861551292367

namespace A155589

/-- `∑[A052934(n)+A034008(n+1)]` -/
def P13435337861551292367.Spec : Prop :=
  ∀ n, P13435337861551292367.a n = A155589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13435337861551292367.correct : P13435337861551292367.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155589] [A155589.P13435337861551292367.f1, A155589.P13435337861551292367.a, A155589.P17710979720063210091.a] [A034008, A034008.P3865077651518371232.a, A052934, A052934.P6438643668590336558.a]

end A155589

/-! ## A155589.P10866760509825129183

`∑[A158780(2*n)+A052934(n)]`
-/

namespace A155589.P10866760509825129183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158780 (2 * n) + A052934 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155589.P10866760509825129183

namespace A155589

/-- `∑[A158780(2*n)+A052934(n)]` -/
def P10866760509825129183.Spec : Prop :=
  ∀ n, P10866760509825129183.a n = A155589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10866760509825129183.correct : P10866760509825129183.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155589] [A155589.P10866760509825129183.f1, A155589.P10866760509825129183.a, A155589.P17710979720063210091.a] [A052934, A052934.P6438643668590336558.a, A158780, A158780.P14805444417345533651.a]

end A155589

/-! ## A155589.P13798890580170293744

`Δ[A003464(n)+A000225(n)-n]`
-/

namespace A155589.P13798890580170293744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003464 n + A000225 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155589.P13798890580170293744

namespace A155589

/-- `Δ[A003464(n)+A000225(n)-n]` -/
def P13798890580170293744.Spec : Prop :=
  ∀ n, P13798890580170293744.a n = A155589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13798890580170293744.correct : P13798890580170293744.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155589] [A155589.P13798890580170293744.f1, A155589.P13798890580170293744.a, A155589.P17710979720063210091.a] [A000225, A000225.P6535533121115206393.a, A003464, A003464.P5796604965084250752.a]

end A155589

/-! ## A155589.P10522903706995151926

`Δ[A001478(n+1)+A003464(n)+A000225(n)]`
-/

namespace A155589.P10522903706995151926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) + (A003464 n + A000225 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155589.P10522903706995151926

namespace A155589

/-- `Δ[A001478(n+1)+A003464(n)+A000225(n)]` -/
def P10522903706995151926.Spec : Prop :=
  ∀ n, P10522903706995151926.a n = A155589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10522903706995151926.correct : P10522903706995151926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155589] [A155589.P10522903706995151926.f1, A155589.P10522903706995151926.a, A155589.P17710979720063210091.a] [A000225, A000225.P6535533121115206393.a, A001478, A001478.P11279598861711037921.a, A003464, A003464.P5796604965084250752.a]

end A155589

/-!
# A155590: a(n) = 7^n + 2^n - 1.

The programs for A155590, the canonical program `A155590.P9114205197239892315` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155590 has offset 0).

The definition of A155590 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7^n+2^n-1` (program `A155590.P9114205197239892315`, by `A155590.P9114205197239892315.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155590.P9114205197239892315

`7^n+2^n-1`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155590

/-- `7^n+2^n-1` -/
def P9114205197239892315.Spec : Prop :=
  ∀ n, P9114205197239892315.a n = A155590 n

theorem P9114205197239892315.correct : P9114205197239892315.Spec := by
  intro n
  simp only [A155590]

end A155590

/-! ## A155590.P13216907755986877421

`ogf((1-2x-5x^2)/(1-10x+23x^2-14x^3))`
-/

namespace A155590.P13216907755986877421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -5] [1, -10, 23, -14] n

end

end A155590.P13216907755986877421

namespace A155590

/-- `ogf((1-2x-5x^2)/(1-10x+23x^2-14x^3))` -/
def P13216907755986877421.Spec : Prop :=
  ∀ n, P13216907755986877421.a n = A155590 n

/-- Found by the tactic `generating_function`. -/
theorem P13216907755986877421.correct : P13216907755986877421.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155590, Nat.add_sub_cancel, A155590.P13216907755986877421.a, A155590.P9114205197239892315.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155590

/-! ## A155590.P10879322516384532303

`9*a(n-1)-14*a(n-2)-6` with `a(0)=1, a(1)=8`
-/

namespace A155590.P10879322516384532303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  9 * a (n - 1) - 14 * a (n - 2) - 6

end

end A155590.P10879322516384532303

namespace A155590

/-- `9*a(n-1)-14*a(n-2)-6` -/
def P10879322516384532303.Spec : Prop :=
  ∀ n, P10879322516384532303.a n = A155590 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10879322516384532303.correct : P10879322516384532303.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A155590, Nat.add_sub_cancel, A155590.P10879322516384532303.a, A155590.P9114205197239892315.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A155590, Nat.add_sub_cancel, A155590.P10879322516384532303.a, A155590.P9114205197239892315.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A155590

/-! ## A155590.P1375428890343971588

`abs(1-A074602(n))`
-/

namespace A155590.P1375428890343971588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A074602 n|

end

end A155590.P1375428890343971588

namespace A155590

/-- `abs(1-A074602(n))` -/
def P1375428890343971588.Spec : Prop :=
  ∀ n, P1375428890343971588.a n = A155590 n

end A155590

/-! ## A155590.P14568409025380369470

`abs(2-A074503(n))`
-/

namespace A155590.P14568409025380369470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A074503 n|

end

end A155590.P14568409025380369470

namespace A155590

/-- `abs(2-A074503(n))` -/
def P14568409025380369470.Spec : Prop :=
  ∀ n, P14568409025380369470.a n = A155590 n

end A155590

/-! ## A155590.P9933934628270689927

`xor(4^n-A074534(n), -1)`
-/

namespace A155590.P9933934628270689927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((4 ^ n : ℤ) - A074534 n) (-1)

end

end A155590.P9933934628270689927

namespace A155590

/-- `xor(4^n-A074534(n), -1)` -/
def P9933934628270689927.Spec : Prop :=
  ∀ n, P9933934628270689927.a n = A155590 n

end A155590

/-! ## A155590.P5502967565600942962

`∑[A131577(n)+A055272(n)]`
-/

namespace A155590.P5502967565600942962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n + A055272 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155590.P5502967565600942962

namespace A155590

/-- `∑[A131577(n)+A055272(n)]` -/
def P5502967565600942962.Spec : Prop :=
  ∀ n, P5502967565600942962.a n = A155590 n

end A155590

/-! ## A155590.P16036128136859532176

`Δ[A023000(n)+A000295(n)]`
-/

namespace A155590.P16036128136859532176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023000 n + A000295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155590.P16036128136859532176

namespace A155590

/-- `Δ[A023000(n)+A000295(n)]` -/
def P16036128136859532176.Spec : Prop :=
  ∀ n, P16036128136859532176.a n = A155590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16036128136859532176.correct : P16036128136859532176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155590] [A155590.P16036128136859532176.f1, A155590.P16036128136859532176.a, A155590.P9114205197239892315.a] [A000295, A000295.P9955939544913215267.a, A023000, A023000.P211291010459174643.a]

end A155590

/-! ## A155590.P16827575521273167427

`∑[A055272(n)+∑[A166444(n)]]`
-/

namespace A155590.P16827575521273167427
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166444 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055272 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155590.P16827575521273167427

namespace A155590

/-- `∑[A055272(n)+∑[A166444(n)]]` -/
def P16827575521273167427.Spec : Prop :=
  ∀ n, P16827575521273167427.a n = A155590 n

end A155590

/-! ## A155590.P15413888059246758628

`xor(A000244(C(2, n+2)), A074602(n))`
-/

namespace A155590.P15413888059246758628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000244 (Nat.choose 2 (n + 2))) (A074602 n)

end

end A155590.P15413888059246758628

namespace A155590

/-- `xor(A000244(C(2, n+2)), A074602(n))` -/
def P15413888059246758628.Spec : Prop :=
  ∀ n, P15413888059246758628.a n = A155590 n

end A155590

/-! ## A155590.P17361253091789997106

`xor(A074602(n), A320472(C(2, n+2)))`
-/

namespace A155590.P17361253091789997106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A074602 n) (A320472 (Nat.choose 2 (n + 2)))

end

end A155590.P17361253091789997106

namespace A155590

/-- `xor(A074602(n), A320472(C(2, n+2)))` -/
def P17361253091789997106.Spec : Prop :=
  ∀ n, P17361253091789997106.a n = A155590 n

end A155590

/-! ## A155590.P16478997350018212246

`Δ[A047852(n)+A024000(n)+A000225(n)]`
-/

namespace A155590.P16478997350018212246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047852 n + (A024000 n + A000225 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155590.P16478997350018212246

namespace A155590

/-- `Δ[A047852(n)+A024000(n)+A000225(n)]` -/
def P16478997350018212246.Spec : Prop :=
  ∀ n, P16478997350018212246.a n = A155590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16478997350018212246.correct : P16478997350018212246.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155590] [A155590.P16478997350018212246.f1, A155590.P16478997350018212246.a, A155590.P9114205197239892315.a] [A000225, A000225.P6535533121115206393.a, A024000, A024000.P8748414335487061084.a, A047852, A047852.P11940963155217222415.a]

end A155590

/-! ## A155590.P7850056041036724091

`(A198687(n)+2^n)%A208704(n+1)`
-/

namespace A155590.P7850056041036724091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A198687 n + (2 ^ n : ℤ)) (A208704 (n + 1))

end

end A155590.P7850056041036724091

namespace A155590

/-- `(A198687(n)+2^n)%A208704(n+1)` -/
def P7850056041036724091.Spec : Prop :=
  ∀ n, P7850056041036724091.a n = A155590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7850056041036724091.correct : P7850056041036724091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155590] [A155590.P7850056041036724091.a, A155590.P9114205197239892315.a] [A198687, A198687.P4521838440088221776.a, A208704, A208704.P8210822804906090689.a]

end A155590

/-! ## A155590.P12262704967339549402

`(∑[A000079(n)]+A109808(n+1)-1)/2`
-/

namespace A155590.P12262704967339549402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + (A109808 (n + 1) - 1) : ℤ) : ℚ) / 2

end

end A155590.P12262704967339549402

namespace A155590

/-- `(∑[A000079(n)]+A109808(n+1)-1)/2` -/
def P12262704967339549402.Spec : Prop :=
  ∀ n, P12262704967339549402.a n = (A155590 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12262704967339549402.correct : P12262704967339549402.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155590] [A155590.P12262704967339549402.f1, A155590.P12262704967339549402.a, A155590.P9114205197239892315.a] [A000079, A000079.P10855139691139572931.a, A109808, A109808.P10761423487218282710.a]

end A155590

/-!
# A155592: a(n) = 8^n+2^n-1^n.

The programs for A155592, the canonical program `A155592.P5195456742387795530` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155592 has offset 0).

The definition of A155592 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8^n+2^n-1` (program `A155592.P5195456742387795530`, by `A155592.P5195456742387795530.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155592.P5195456742387795530

`8^n+2^n-1`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155592

/-- `8^n+2^n-1` -/
def P5195456742387795530.Spec : Prop :=
  ∀ n, P5195456742387795530.a n = A155592 n

theorem P5195456742387795530.correct : P5195456742387795530.Spec := by
  intro n
  simp only [A155592]

end A155592

/-! ## A155592.P15998390058469953049

`ogf((1-2x-6x^2)/(1-11x+26x^2-16x^3))`
-/

namespace A155592.P15998390058469953049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -6] [1, -11, 26, -16] n

end

end A155592.P15998390058469953049

namespace A155592

/-- `ogf((1-2x-6x^2)/(1-11x+26x^2-16x^3))` -/
def P15998390058469953049.Spec : Prop :=
  ∀ n, P15998390058469953049.a n = A155592 n

/-- Found by the tactic `generating_function`. -/
theorem P15998390058469953049.correct : P15998390058469953049.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155592, Nat.add_sub_cancel, A155592.P15998390058469953049.a, A155592.P5195456742387795530.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155592

/-! ## A155592.P17092941284287877260

`8^n+2^n-1^n`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A155592.P17092941284287877260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 ^ n + 2 ^ n : ℤ) - (1 ^ n : ℤ)

end

end A155592.P17092941284287877260

namespace A155592

/-- `8^n+2^n-1^n` -/
def P17092941284287877260.Spec : Prop :=
  ∀ n, P17092941284287877260.a n = A155592 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17092941284287877260.correct : P17092941284287877260.Spec := by
  intro n
  simp only [A155592, Nat.add_sub_cancel, A155592.P17092941284287877260.a, A155592.P5195456742387795530.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A155592

/-! ## A155592.P9240190040801699458

`10*a(n-1)-16*a(n-2)-7` with `a(0)=1, a(1)=9`
-/

namespace A155592.P9240190040801699458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9] fun n a =>
  10 * a (n - 1) - 16 * a (n - 2) - 7

end

end A155592.P9240190040801699458

namespace A155592

/-- `10*a(n-1)-16*a(n-2)-7` -/
def P9240190040801699458.Spec : Prop :=
  ∀ n, P9240190040801699458.a n = A155592 n

/-- Found by the tactic `recursion_induction`. -/
theorem P9240190040801699458.correct : P9240190040801699458.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A155592, Nat.add_sub_cancel, A155592.P9240190040801699458.a, A155592.P5195456742387795530.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A155592, Nat.add_sub_cancel, A155592.P9240190040801699458.a, A155592.P5195456742387795530.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A155592

/-! ## A155592.P13010975405878825922

`or(2^n-1, 8^n)`
-/

namespace A155592.P13010975405878825922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((2 ^ n : ℤ) - 1) (8 ^ n : ℤ)

end

end A155592.P13010975405878825922

namespace A155592

/-- `or(2^n-1, 8^n)` -/
def P13010975405878825922.Spec : Prop :=
  ∀ n, P13010975405878825922.a n = A155592 n

end A155592

/-! ## A155592.P6387317343540485859

`xor(2^n-1, 8^n)`
-/

namespace A155592.P6387317343540485859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((2 ^ n : ℤ) - 1) (8 ^ n : ℤ)

end

end A155592.P6387317343540485859

namespace A155592

/-- `xor(2^n-1, 8^n)` -/
def P6387317343540485859.Spec : Prop :=
  ∀ n, P6387317343540485859.a n = A155592 n

end A155592

/-! ## A155592.P9627901962549068125

`abs(1-A074603(n))`
-/

namespace A155592.P9627901962549068125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A074603 n|

end

end A155592.P9627901962549068125

namespace A155592

/-- `abs(1-A074603(n))` -/
def P9627901962549068125.Spec : Prop :=
  ∀ n, P9627901962549068125.a n = A155592 n

end A155592

/-! ## A155592.P2007312746327920662

`abs(2-A074504(n))`
-/

namespace A155592.P2007312746327920662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A074504 n|

end

end A155592.P2007312746327920662

namespace A155592

/-- `abs(2-A074504(n))` -/
def P2007312746327920662.Spec : Prop :=
  ∀ n, P2007312746327920662.a n = A155592 n

end A155592

/-! ## A155592.P13185304811575441038

`abs(5^n-2^n-A155635(n))`
-/

namespace A155592.P13185304811575441038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(5 ^ n : ℤ) - (2 ^ n : ℤ) - A155635 n|

end

end A155592.P13185304811575441038

namespace A155592

/-- `abs(5^n-2^n-A155635(n))` -/
def P13185304811575441038.Spec : Prop :=
  ∀ n, P13185304811575441038.a n = A155592 n

end A155592

/-! ## A155592.P5596521150613635443

`abs(A034472(n)-A074530(n))`
-/

namespace A155592.P5596521150613635443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A034472 n - A074530 n|

end

end A155592.P5596521150613635443

namespace A155592

/-- `abs(A034472(n)-A074530(n))` -/
def P5596521150613635443.Spec : Prop :=
  ∀ n, P5596521150613635443.a n = A155592 n

end A155592

/-! ## A155592.P9334398100915986930

`and(-A155599(n), A155619(n))`
-/

namespace A155592.P9334398100915986930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A155599 n) (A155619 n)

end

end A155592.P9334398100915986930

namespace A155592

/-- `and(-A155599(n), A155619(n))` -/
def P9334398100915986930.Spec : Prop :=
  ∀ n, P9334398100915986930.a n = A155592 n

end A155592

/-! ## A155592.P1630992338848214186

`∑[A131577(n)+A055274(n)]`
-/

namespace A155592.P1630992338848214186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n + A055274 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155592.P1630992338848214186

namespace A155592

/-- `∑[A131577(n)+A055274(n)]` -/
def P1630992338848214186.Spec : Prop :=
  ∀ n, P1630992338848214186.a n = A155592 n

end A155592

/-! ## A155592.P4167215604372653813

`Δ[A023001(n)+A000295(n)]`
-/

namespace A155592.P4167215604372653813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023001 n + A000295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155592.P4167215604372653813

namespace A155592

/-- `Δ[A023001(n)+A000295(n)]` -/
def P4167215604372653813.Spec : Prop :=
  ∀ n, P4167215604372653813.a n = A155592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4167215604372653813.correct : P4167215604372653813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155592] [A155592.P4167215604372653813.f1, A155592.P4167215604372653813.a, A155592.P5195456742387795530.a] [A000295, A000295.P9955939544913215267.a, A023001, A023001.P9482498461707251472.a]

end A155592

/-!
# A155593: a(n) = 9^n + 2^n - 1.

The programs for A155593, the canonical program `A155593.P1442951020438496343` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155593 has offset 0).

The definition of A155593 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9^n+2^n-1` (program `A155593.P1442951020438496343`, by `A155593.P1442951020438496343.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155593.P1442951020438496343

`9^n+2^n-1`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A155593

/-- `9^n+2^n-1` -/
def P1442951020438496343.Spec : Prop :=
  ∀ n, P1442951020438496343.a n = A155593 n

theorem P1442951020438496343.correct : P1442951020438496343.Spec := by
  intro n
  simp only [A155593]

end A155593

/-! ## A155593.P18037244030131084439

`ogf((1-2x-7x^2)/(1-12x+29x^2-18x^3))`
-/

namespace A155593.P18037244030131084439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -7] [1, -12, 29, -18] n

end

end A155593.P18037244030131084439

namespace A155593

/-- `ogf((1-2x-7x^2)/(1-12x+29x^2-18x^3))` -/
def P18037244030131084439.Spec : Prop :=
  ∀ n, P18037244030131084439.a n = A155593 n

/-- Found by the tactic `generating_function`. -/
theorem P18037244030131084439.correct : P18037244030131084439.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155593, Nat.add_sub_cancel, A155593.P18037244030131084439.a, A155593.P1442951020438496343.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155593

/-! ## A155593.P10402168637813551442

`11*a(n-1)-18*a(n-2)-8` with `a(0)=1, a(1)=10`
-/

namespace A155593.P10402168637813551442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  11 * a (n - 1) - 18 * a (n - 2) - 8

end

end A155593.P10402168637813551442

namespace A155593

/-- `11*a(n-1)-18*a(n-2)-8` -/
def P10402168637813551442.Spec : Prop :=
  ∀ n, P10402168637813551442.a n = A155593 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10402168637813551442.correct : P10402168637813551442.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A155593, Nat.add_sub_cancel, A155593.P10402168637813551442.a, A155593.P1442951020438496343.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A155593, Nat.add_sub_cancel, A155593.P10402168637813551442.a, A155593.P1442951020438496343.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A155593

/-! ## A155593.P2673805649450941843

`abs(1-A074604(n))`
-/

namespace A155593.P2673805649450941843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A074604 n|

end

end A155593.P2673805649450941843

namespace A155593

/-- `abs(1-A074604(n))` -/
def P2673805649450941843.Spec : Prop :=
  ∀ n, P2673805649450941843.a n = A155593 n

end A155593

/-! ## A155593.P15515615136311445308

`abs(2-A074505(n))`
-/

namespace A155593.P15515615136311445308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A074505 n|

end

end A155593.P15515615136311445308

namespace A155593

/-- `abs(2-A074505(n))` -/
def P15515615136311445308.Spec : Prop :=
  ∀ n, P15515615136311445308.a n = A155593 n

end A155593

/-! ## A155593.P10327391393844308870

`abs(1-2^n-A001019(n))`
-/

namespace A155593.P10327391393844308870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (2 ^ n : ℤ) - A001019 n|

end

end A155593.P10327391393844308870

namespace A155593

/-- `abs(1-2^n-A001019(n))` -/
def P10327391393844308870.Spec : Prop :=
  ∀ n, P10327391393844308870.a n = A155593 n

end A155593

/-! ## A155593.P12981366545119735828

`record[A074604(A025480(n))-1]`
-/

namespace A155593.P12981366545119735828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074604 (A025480 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155593.P12981366545119735828

namespace A155593

/-- `record[A074604(A025480(n))-1]` -/
def P12981366545119735828.Spec : Prop :=
  ∀ n, P12981366545119735828.a n = A155593 n

end A155593

/-! ## A155593.P18055909283584021617

`Δ[A002452(n)+A000295(n)]`
-/

namespace A155593.P18055909283584021617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002452 n + A000295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155593.P18055909283584021617

namespace A155593

/-- `Δ[A002452(n)+A000295(n)]` -/
def P18055909283584021617.Spec : Prop :=
  ∀ n, P18055909283584021617.a n = A155593 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18055909283584021617.correct : P18055909283584021617.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155593] [A155593.P18055909283584021617.f1, A155593.P18055909283584021617.a, A155593.P1442951020438496343.a] [A000295, A000295.P9955939544913215267.a, A002452, A002452.P5938841596421156250.a]

end A155593

/-! ## A155593.P1844936077888901317

`lcm(1-A074604(n), A000034(n))`
-/

namespace A155593.P1844936077888901317
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (1 - A074604 n) (A000034 n)

end

end A155593.P1844936077888901317

namespace A155593

/-- `lcm(1-A074604(n), A000034(n))` -/
def P1844936077888901317.Spec : Prop :=
  ∀ n, (P1844936077888901317.a n : ℤ) = A155593 n

end A155593

/-! ## A155593.P2763221262376329800

`record[A173787(n)+A140303(n)²]`
-/

namespace A155593.P2763221262376329800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173787 n + A140303 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155593.P2763221262376329800

namespace A155593

/-- `record[A173787(n)+A140303(n)²]` -/
def P2763221262376329800.Spec : Prop :=
  ∀ n, P2763221262376329800.a n = A155593 n

end A155593

/-! ## A155593.P9330373332797423895

`∑[A055275(n)+∑[A166444(n)]]`
-/

namespace A155593.P9330373332797423895
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166444 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055275 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155593.P9330373332797423895

namespace A155593

/-- `∑[A055275(n)+∑[A166444(n)]]` -/
def P9330373332797423895.Spec : Prop :=
  ∀ n, P9330373332797423895.a n = A155593 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9330373332797423895.correct : P9330373332797423895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155593] [A155593.P9330373332797423895.f2, A155593.P9330373332797423895.f1, A155593.P9330373332797423895.a, A155593.P1442951020438496343.a] [A055275, A055275.P11138119028232895077.a, A166444, A166444.P241271537979937135.a]

end A155593

/-!
# A155594: a(n) = 10^n+2^n-1.

The programs for A155594, the canonical program `A155594.P7210869866837828244` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155594 has offset 0).

The definition of A155594 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10^n+2^n-1` (program `A155594.P7210869866837828244`, by `A155594.P7210869866837828244.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155594.P7210869866837828244

`10^n+2^n-1`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A155594

/-- `10^n+2^n-1` -/
def P7210869866837828244.Spec : Prop :=
  ∀ n, P7210869866837828244.a n = A155594 n

theorem P7210869866837828244.correct : P7210869866837828244.Spec := by
  intro n
  simp only [A155594]

end A155594

/-! ## A155594.P10486041999109578450

`ogf((1-2x-8x^2)/(1-13x+32x^2-20x^3))`
-/

namespace A155594.P10486041999109578450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -8] [1, -13, 32, -20] n

end

end A155594.P10486041999109578450

namespace A155594

/-- `ogf((1-2x-8x^2)/(1-13x+32x^2-20x^3))` -/
def P10486041999109578450.Spec : Prop :=
  ∀ n, P10486041999109578450.a n = A155594 n

/-- Found by the tactic `generating_function`. -/
theorem P10486041999109578450.correct : P10486041999109578450.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155594, Nat.add_sub_cancel, A155594.P10486041999109578450.a, A155594.P7210869866837828244.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155594

/-! ## A155594.P931236586581749806

`12*a(n-1)-20*a(n-2)-9` with `a(0)=1, a(1)=11`
-/

namespace A155594.P931236586581749806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n a =>
  12 * a (n - 1) - 20 * a (n - 2) - 9

end

end A155594.P931236586581749806

namespace A155594

/-- `12*a(n-1)-20*a(n-2)-9` -/
def P931236586581749806.Spec : Prop :=
  ∀ n, P931236586581749806.a n = A155594 n

/-- Found by the tactic `recursion_induction`. -/
theorem P931236586581749806.correct : P931236586581749806.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A155594, Nat.add_sub_cancel, A155594.P931236586581749806.a, A155594.P7210869866837828244.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A155594, Nat.add_sub_cancel, A155594.P931236586581749806.a, A155594.P7210869866837828244.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A155594

/-! ## A155594.P15868726780773309920

`or(10^n, ∑[2^n])`
-/

namespace A155594.P15868726780773309920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (10 ^ n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A155594.P15868726780773309920

namespace A155594

/-- `or(10^n, ∑[2^n])` -/
def P15868726780773309920.Spec : Prop :=
  ∀ n, (P15868726780773309920.a n : ℤ) = A155594 n

end A155594

/-! ## A155594.P18276473935030038245

`xor(2^n-1, 10^n)`
-/

namespace A155594.P18276473935030038245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((2 ^ n : ℤ) - 1) (10 ^ n : ℤ)

end

end A155594.P18276473935030038245

namespace A155594

/-- `xor(2^n-1, 10^n)` -/
def P18276473935030038245.Spec : Prop :=
  ∀ n, P18276473935030038245.a n = A155594 n

end A155594

/-! ## A155594.P16355991444176878264

`abs(or(2^n-1, 10^n))`
-/

namespace A155594.P16355991444176878264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor ((2 ^ n : ℤ) - 1) (10 ^ n : ℤ)|

end

end A155594.P16355991444176878264

namespace A155594

/-- `abs(or(2^n-1, 10^n))` -/
def P16355991444176878264.Spec : Prop :=
  ∀ n, P16355991444176878264.a n = A155594 n

end A155594

/-! ## A155594.P5770716166212403143

`abs(1-A050621(n+1))`
-/

namespace A155594.P5770716166212403143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A050621 (n + 1)|

end

end A155594.P5770716166212403143

namespace A155594

/-- `abs(1-A050621(n+1))` -/
def P5770716166212403143.Spec : Prop :=
  ∀ n, P5770716166212403143.a n = A155594 n

end A155594

/-! ## A155594.P786535959467549633

`Δ[A002275(n)+A000295(n)]`
-/

namespace A155594.P786535959467549633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 n + A000295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155594.P786535959467549633

namespace A155594

/-- `Δ[A002275(n)+A000295(n)]` -/
def P786535959467549633.Spec : Prop :=
  ∀ n, P786535959467549633.a n = A155594 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P786535959467549633.correct : P786535959467549633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155594] [A155594.P786535959467549633.f1, A155594.P786535959467549633.a, A155594.P7210869866837828244.a] [A000295, A000295.P9955939544913215267.a, A002275, A002275.P11331712682657475845.a]

end A155594

/-! ## A155594.P15720728767243018159

`Δ[A002275(n)+A000325(n)]`
-/

namespace A155594.P15720728767243018159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 n + A000325 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155594.P15720728767243018159

namespace A155594

/-- `Δ[A002275(n)+A000325(n)]` -/
def P15720728767243018159.Spec : Prop :=
  ∀ n, P15720728767243018159.a n = A155594 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15720728767243018159.correct : P15720728767243018159.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155594] [A155594.P15720728767243018159.f1, A155594.P15720728767243018159.a, A155594.P7210869866837828244.a] [A000325, A000325.P17729744711211405807.a, A002275, A002275.P11331712682657475845.a]

end A155594

/-! ## A155594.P4528346941420359183

`Δ[A047855(n)+A000295(n)]`
-/

namespace A155594.P4528346941420359183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047855 n + A000295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155594.P4528346941420359183

namespace A155594

/-- `Δ[A047855(n)+A000295(n)]` -/
def P4528346941420359183.Spec : Prop :=
  ∀ n, P4528346941420359183.a n = A155594 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4528346941420359183.correct : P4528346941420359183.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155594] [A155594.P4528346941420359183.f1, A155594.P4528346941420359183.a, A155594.P7210869866837828244.a] [A000295, A000295.P9955939544913215267.a, A047855, A047855.P16954364043766656981.a]

end A155594

/-! ## A155594.P5864996538860529495

`record[A052551(n)+Δ[A289404(n)]]`
-/

namespace A155594.P5864996538860529495
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289404 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052551 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155594.P5864996538860529495

namespace A155594

/-- `record[A052551(n)+Δ[A289404(n)]]` -/
def P5864996538860529495.Spec : Prop :=
  ∀ n, P5864996538860529495.a n = A155594 n

end A155594

/-! ## A155594.P13894193876760525166

`record[A050621(A331181(n+1))-1]`
-/

namespace A155594.P13894193876760525166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050621 (A331181 (n + 1)).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155594.P13894193876760525166

namespace A155594

/-- `record[A050621(A331181(n+1))-1]` -/
def P13894193876760525166.Spec : Prop :=
  ∀ n, P13894193876760525166.a n = A155594 n

end A155594

/-! ## A155594.P2946760364272075720

`record[A050621(A331182(n+1))-1]`
-/

namespace A155594.P2946760364272075720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050621 (A331182 (n + 1)).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155594.P2946760364272075720

namespace A155594

/-- `record[A050621(A331182(n+1))-1]` -/
def P2946760364272075720.Spec : Prop :=
  ∀ n, P2946760364272075720.a n = A155594 n

end A155594

/-! ## A155594.P3710092856129774255

`record[A055237(n)*A055248(n)-1]`
-/

namespace A155594.P3710092856129774255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055237 n * A055248 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155594.P3710092856129774255

namespace A155594

/-- `record[A055237(n)*A055248(n)-1]` -/
def P3710092856129774255.Spec : Prop :=
  ∀ n, P3710092856129774255.a n = A155594 n

end A155594

/-!
# A155595: a(n) = 11^n + 2^n - 1.

The programs for A155595, the canonical program `A155595.P12468292112133480231` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155595 has offset 0).

The definition of A155595 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `11^n+2^n-1` (program `A155595.P12468292112133480231`, by `A155595.P12468292112133480231.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155595.P12468292112133480231

`11^n+2^n-1`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A155595

/-- `11^n+2^n-1` -/
def P12468292112133480231.Spec : Prop :=
  ∀ n, P12468292112133480231.a n = A155595 n

theorem P12468292112133480231.correct : P12468292112133480231.Spec := by
  intro n
  simp only [A155595]

end A155595

/-! ## A155595.P17927741483910753778

`ogf((1-2x-9x^2)/(1-14x+35x^2-22x^3))`
-/

namespace A155595.P17927741483910753778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -9] [1, -14, 35, -22] n

end

end A155595.P17927741483910753778

namespace A155595

/-- `ogf((1-2x-9x^2)/(1-14x+35x^2-22x^3))` -/
def P17927741483910753778.Spec : Prop :=
  ∀ n, P17927741483910753778.a n = A155595 n

/-- Found by the tactic `generating_function`. -/
theorem P17927741483910753778.correct : P17927741483910753778.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155595, Nat.add_sub_cancel, A155595.P17927741483910753778.a, A155595.P12468292112133480231.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155595

/-! ## A155595.P1515366208044066526

`13*a(n-1)-22*a(n-2)-10` with `a(0)=1, a(1)=12`
-/

namespace A155595.P1515366208044066526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  13 * a (n - 1) - 22 * a (n - 2) - 10

end

end A155595.P1515366208044066526

namespace A155595

/-- `13*a(n-1)-22*a(n-2)-10` -/
def P1515366208044066526.Spec : Prop :=
  ∀ n, P1515366208044066526.a n = A155595 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1515366208044066526.correct : P1515366208044066526.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A155595, Nat.add_sub_cancel, A155595.P1515366208044066526.a, A155595.P12468292112133480231.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A155595, Nat.add_sub_cancel, A155595.P1515366208044066526.a, A155595.P12468292112133480231.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A155595

/-! ## A155595.P11784042904700356707

`abs(1-A000079(n)-11^n)`
-/

namespace A155595.P11784042904700356707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A000079 n - (11 ^ n : ℤ)|

end

end A155595.P11784042904700356707

namespace A155595

/-- `abs(1-A000079(n)-11^n)` -/
def P11784042904700356707.Spec : Prop :=
  ∀ n, P11784042904700356707.a n = A155595 n

end A155595

/-! ## A155595.P4517362094803715375

`abs(3^n-2^n-A155623(n))`
-/

namespace A155595.P4517362094803715375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(3 ^ n : ℤ) - (2 ^ n : ℤ) - A155623 n|

end

end A155595.P4517362094803715375

namespace A155595

/-- `abs(3^n-2^n-A155623(n))` -/
def P4517362094803715375.Spec : Prop :=
  ∀ n, P4517362094803715375.a n = A155595 n

end A155595

/-! ## A155595.P9514191978227773490

`abs(5^n-2^n-A155638(n))`
-/

namespace A155595.P9514191978227773490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(5 ^ n : ℤ) - (2 ^ n : ℤ) - A155638 n|

end

end A155595.P9514191978227773490

namespace A155595

/-- `abs(5^n-2^n-A155638(n))` -/
def P9514191978227773490.Spec : Prop :=
  ∀ n, P9514191978227773490.a n = A155595 n

end A155595

/-! ## A155595.P15220982980742343170

`Δ[A047856(n)+A000295(n)]`
-/

namespace A155595.P15220982980742343170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047856 n + A000295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155595.P15220982980742343170

namespace A155595

/-- `Δ[A047856(n)+A000295(n)]` -/
def P15220982980742343170.Spec : Prop :=
  ∀ n, P15220982980742343170.a n = A155595 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15220982980742343170.correct : P15220982980742343170.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155595] [A155595.P15220982980742343170.f1, A155595.P15220982980742343170.a, A155595.P12468292112133480231.a] [A000295, A000295.P9955939544913215267.a, A047856, A047856.P2738960899938531195.a]

end A155595

/-!
# A155596: a(n) = 5^n - 2^n + 1^n.

The programs for A155596, the canonical program `A155596.P8688873619706975239` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155596 has offset 0).

The definition of A155596 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5^n-2^n+1` (program `A155596.P8688873619706975239`, by `A155596.P8688873619706975239.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155596.P8688873619706975239

`5^n-2^n+1`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A155596

/-- `5^n-2^n+1` -/
def P8688873619706975239.Spec : Prop :=
  ∀ n, P8688873619706975239.a n = A155596 n

theorem P8688873619706975239.correct : P8688873619706975239.Spec := by
  intro n
  simp only [A155596]

end A155596

/-! ## A155596.P17816246440538780266

`ogf((1-4x+7x^2)/(1-8x+17x^2-10x^3))`
-/

namespace A155596.P17816246440538780266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 7] [1, -8, 17, -10] n

end

end A155596.P17816246440538780266

namespace A155596

/-- `ogf((1-4x+7x^2)/(1-8x+17x^2-10x^3))` -/
def P17816246440538780266.Spec : Prop :=
  ∀ n, P17816246440538780266.a n = A155596 n

/-- Found by the tactic `generating_function`. -/
theorem P17816246440538780266.correct : P17816246440538780266.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155596, Nat.add_sub_cancel, A155596.P17816246440538780266.a, A155596.P8688873619706975239.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155596

/-! ## A155596.P13282195579446359097

`5^n-2^n+1^n`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A155596.P13282195579446359097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℤ) - (2 ^ n : ℤ) + (1 ^ n : ℤ)

end

end A155596.P13282195579446359097

namespace A155596

/-- `5^n-2^n+1^n` -/
def P13282195579446359097.Spec : Prop :=
  ∀ n, P13282195579446359097.a n = A155596 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13282195579446359097.correct : P13282195579446359097.Spec := by
  intro n
  simp only [A155596, Nat.add_sub_cancel, A155596.P13282195579446359097.a, A155596.P8688873619706975239.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A155596

/-! ## A155596.P839807258050064649

`7*a(n-1)-10*a(n-2)+4` with `a(0)=1, a(1)=4`
-/

namespace A155596.P839807258050064649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  7 * a (n - 1) - 10 * a (n - 2) + 4

end

end A155596.P839807258050064649

namespace A155596

/-- `7*a(n-1)-10*a(n-2)+4` -/
def P839807258050064649.Spec : Prop :=
  ∀ n, P839807258050064649.a n = A155596 n

/-- Found by the tactic `recursion_induction`. -/
theorem P839807258050064649.correct : P839807258050064649.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A155596, Nat.add_sub_cancel, A155596.P839807258050064649.a, A155596.P8688873619706975239.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A155596, Nat.add_sub_cancel, A155596.P839807258050064649.a, A155596.P8688873619706975239.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A155596

/-! ## A155596.P17535966199142031406

`∑[ogf((1-4x+7x^2)/(1-7x+10x^2))]`
-/

namespace A155596.P17535966199142031406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 7] [1, -7, 10] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155596.P17535966199142031406

namespace A155596

/-- `∑[ogf((1-4x+7x^2)/(1-7x+10x^2))]` -/
def P17535966199142031406.Spec : Prop :=
  ∀ n, P17535966199142031406.a n = A155596 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17535966199142031406.correct : P17535966199142031406.Spec := by
  sequence_tactic Tactics.keepers_merged [A155596] [A155596.P17535966199142031406.f1, A155596.P17535966199142031406.a, A155596.P8688873619706975239.a] []

end A155596

/-! ## A155596.P6516145236533433689

`-xor(5^n-2^n, -1)`
-/

namespace A155596.P6516145236533433689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor ((5 ^ n : ℤ) - (2 ^ n : ℤ)) (-1)

end

end A155596.P6516145236533433689

namespace A155596

/-- `-xor(5^n-2^n, -1)` -/
def P6516145236533433689.Spec : Prop :=
  ∀ n, P6516145236533433689.a n = A155596 n

end A155596

/-! ## A155596.P17157522115112199127

`5^n-∑[2*a(n-1)]` with `a(0)=0, a(1)=1`
-/

namespace A155596.P17157522115112199127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A155596.P17157522115112199127

namespace A155596

/-- `5^n-∑[2*a(n-1)]` -/
def P17157522115112199127.Spec : Prop :=
  ∀ n, P17157522115112199127.a n = A155596 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17157522115112199127.correct : P17157522115112199127.Spec := by
  sequence_tactic Tactics.keepers_merged [A155596] [A155596.P17157522115112199127.f1, A155596.P17157522115112199127.a, A155596.P8688873619706975239.a] []

end A155596

/-! ## A155596.P9993835262618885382

`abs(2^n-A034474(n))`
-/

namespace A155596.P9993835262618885382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 ^ n : ℤ) - A034474 n|

end

end A155596.P9993835262618885382

namespace A155596

/-- `abs(2^n-A034474(n))` -/
def P9993835262618885382.Spec : Prop :=
  ∀ n, P9993835262618885382.a n = A155596 n

end A155596

/-! ## A155596.P12156694334677833151

`∑{#}[n, C(n, #)*A103454(#)]`
-/

namespace A155596.P12156694334677833151
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A103454 k

end

end A155596.P12156694334677833151

namespace A155596

/-- `∑{#}[n, C(n, #)*A103454(#)]` -/
def P12156694334677833151.Spec : Prop :=
  ∀ n, P12156694334677833151.a n = A155596 n

end A155596

/-! ## A155596.P14358771198207708608

`abs(2^n-1-A000351(n))`
-/

namespace A155596.P14358771198207708608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 ^ n : ℤ) - 1 - A000351 n|

end

end A155596.P14358771198207708608

namespace A155596

/-- `abs(2^n-1-A000351(n))` -/
def P14358771198207708608.Spec : Prop :=
  ∀ n, P14358771198207708608.a n = A155596 n

end A155596

/-! ## A155596.P1442562911797124263

`abs(A171559(n)-1-5^n)`
-/

namespace A155596.P1442562911797124263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A171559 n - 1 - (5 ^ n : ℤ)|

end

end A155596.P1442562911797124263

namespace A155596

/-- `abs(A171559(n)-1-5^n)` -/
def P1442562911797124263.Spec : Prop :=
  ∀ n, P1442562911797124263.a n = A155596 n

end A155596

/-! ## A155596.P2194993626119197253

`∑[A005054(n)-A131577(n)]`
-/

namespace A155596.P2194993626119197253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005054 n - A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155596.P2194993626119197253

namespace A155596

/-- `∑[A005054(n)-A131577(n)]` -/
def P2194993626119197253.Spec : Prop :=
  ∀ n, P2194993626119197253.a n = A155596 n

end A155596

/-! ## A155596.P8817856669683740167

`Δ[A003463(n)-A000295(n)]`
-/

namespace A155596.P8817856669683740167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003463 n - A000295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155596.P8817856669683740167

namespace A155596

/-- `Δ[A003463(n)-A000295(n)]` -/
def P8817856669683740167.Spec : Prop :=
  ∀ n, P8817856669683740167.a n = A155596 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8817856669683740167.correct : P8817856669683740167.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155596] [A155596.P8817856669683740167.f1, A155596.P8817856669683740167.a, A155596.P8688873619706975239.a] [A000295, A000295.P9955939544913215267.a, A003463, A003463.P9179413395597355560.a]

end A155596

/-! ## A155596.P4279858924160512040

`record[A227076(n)-A023758(n+1)]`
-/

namespace A155596.P4279858924160512040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227076 n - A023758 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155596.P4279858924160512040

namespace A155596

/-- `record[A227076(n)-A023758(n+1)]` -/
def P4279858924160512040.Spec : Prop :=
  ∀ n, P4279858924160512040.a n = A155596 n

end A155596

/-! ## A155596.P995125529182292197

`record[A152568(n)+1-A152572(n)]`
-/

namespace A155596.P995125529182292197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152568 n + (1 - A152572 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155596.P995125529182292197

namespace A155596

/-- `record[A152568(n)+1-A152572(n)]` -/
def P995125529182292197.Spec : Prop :=
  ∀ n, P995125529182292197.a n = A155596 n

end A155596

/-! ## A155596.P9373203182229809522

`(10^n)%(5^n+1)`
-/

namespace A155596.P9373203182229809522
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n % (5 ^ n + 1)

end

end A155596.P9373203182229809522

namespace A155596

/-- `(10^n)%(5^n+1)` -/
def P9373203182229809522.Spec : Prop :=
  ∀ n, (P9373203182229809522.a n : ℤ) = A155596 n

end A155596

/-! ## A155596.P5455929523370666217

`(A248338(n)+A000079(n))/A000079(n)`
-/

namespace A155596.P5455929523370666217
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248338 n + A000079 n : ℚ) / (A000079 n : ℚ)

end

end A155596.P5455929523370666217

namespace A155596

/-- `(A248338(n)+A000079(n))/A000079(n)` -/
def P5455929523370666217.Spec : Prop :=
  ∀ n, P5455929523370666217.a n = (A155596 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5455929523370666217.correct : P5455929523370666217.Spec := by
  sequence_tactic Tactics.window7_closers_references [A155596] [A155596.P5455929523370666217.a, A155596.P8688873619706975239.a] [A000079, A000079.P10855139691139572931.a, A248338, A248338.P6443409204069801720.a]

end A155596

/-! ## A155596.P17276539405940825940

`record[A191702(n+1)-A230445(n)]`
-/

namespace A155596.P17276539405940825940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191702 (n + 1) - A230445 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155596.P17276539405940825940

namespace A155596

/-- `record[A191702(n+1)-A230445(n)]` -/
def P17276539405940825940.Spec : Prop :=
  ∀ n, P17276539405940825940.a n = A155596 n

end A155596

/-!
# A155597: a(n) = 6^n - 2^n + 1.

The programs for A155597, the canonical program `A155597.P8396953069529146360` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155597 has offset 0).

The definition of A155597 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6^n-2^n+1` (program `A155597.P8396953069529146360`, by `A155597.P8396953069529146360.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155597.P8396953069529146360

`6^n-2^n+1`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A155597

/-- `6^n-2^n+1` -/
def P8396953069529146360.Spec : Prop :=
  ∀ n, P8396953069529146360.a n = A155597 n

theorem P8396953069529146360.correct : P8396953069529146360.Spec := by
  intro n
  simp only [A155597]

end A155597

/-! ## A155597.P1272942401322308106

`ogf((1-4x+8x^2)/(1-9x+20x^2-12x^3))`
-/

namespace A155597.P1272942401322308106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 8] [1, -9, 20, -12] n

end

end A155597.P1272942401322308106

namespace A155597

/-- `ogf((1-4x+8x^2)/(1-9x+20x^2-12x^3))` -/
def P1272942401322308106.Spec : Prop :=
  ∀ n, P1272942401322308106.a n = A155597 n

/-- Found by the tactic `generating_function`. -/
theorem P1272942401322308106.correct : P1272942401322308106.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155597, Nat.add_sub_cancel, A155597.P1272942401322308106.a, A155597.P8396953069529146360.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155597

/-! ## A155597.P14607841187957977724

`8*a(n-1)-12*a(n-2)+5` with `a(0)=1, a(1)=5`
-/

namespace A155597.P14607841187957977724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  8 * a (n - 1) - 12 * a (n - 2) + 5

end

end A155597.P14607841187957977724

namespace A155597

/-- `8*a(n-1)-12*a(n-2)+5` -/
def P14607841187957977724.Spec : Prop :=
  ∀ n, P14607841187957977724.a n = A155597 n

/-- Found by the tactic `recursion_induction`. -/
theorem P14607841187957977724.correct : P14607841187957977724.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A155597, Nat.add_sub_cancel, A155597.P14607841187957977724.a, A155597.P8396953069529146360.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A155597, Nat.add_sub_cancel, A155597.P14607841187957977724.a, A155597.P8396953069529146360.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A155597

/-! ## A155597.P11680499645046576283

`or(1, 6^n-2^n)`
-/

namespace A155597.P11680499645046576283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((6 ^ n : ℤ) - (2 ^ n : ℤ))

end

end A155597.P11680499645046576283

namespace A155597

/-- `or(1, 6^n-2^n)` -/
def P11680499645046576283.Spec : Prop :=
  ∀ n, P11680499645046576283.a n = A155597 n

end A155597

/-! ## A155597.P16322021808241888203

`xor(1, 6^n-2^n)`
-/

namespace A155597.P16322021808241888203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((6 ^ n : ℤ) - (2 ^ n : ℤ))

end

end A155597.P16322021808241888203

namespace A155597

/-- `xor(1, 6^n-2^n)` -/
def P16322021808241888203.Spec : Prop :=
  ∀ n, P16322021808241888203.a n = A155597 n

end A155597

/-! ## A155597.P2432229902274965989

`∑[∑[a(n-1)/sqrt(1/9)]/2^-n]` with `a(0)=1, a(1)=1, a(2)=5`
-/

namespace A155597.P2432229902274965989
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.rec [1, 1, 5] fun n f2 =>
  f2 (n - 1) / Real.sqrt ((1 : ℚ) / 9 : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) / ((2 : ℚ) ^ (-(n : ℤ) : ℤ) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155597.P2432229902274965989

namespace A155597

/-- `∑[∑[a(n-1)/sqrt(1/9)]/2^-n]` -/
def P2432229902274965989.Spec : Prop :=
  ∀ n, P2432229902274965989.a n = (A155597 n : ℝ)

end A155597

/-! ## A155597.P3757658569372675103

`abs(2^n-A062394(n))`
-/

namespace A155597.P3757658569372675103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 ^ n : ℤ) - A062394 n|

end

end A155597.P3757658569372675103

namespace A155597

/-- `abs(2^n-A062394(n))` -/
def P3757658569372675103.Spec : Prop :=
  ∀ n, P3757658569372675103.a n = A155597 n

end A155597

/-! ## A155597.P13034756245612660243

`∑{#}[n, C(n, #)*A103455(#)]`
-/

namespace A155597.P13034756245612660243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A103455 k

end

end A155597.P13034756245612660243

namespace A155597

/-- `∑{#}[n, C(n, #)*A103455(#)]` -/
def P13034756245612660243.Spec : Prop :=
  ∀ n, P13034756245612660243.a n = A155597 n

end A155597

/-! ## A155597.P17740648219562975408

`∑[A052934(n)-floor(2^(n-1))]`
-/

namespace A155597.P17740648219562975408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052934 n - ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155597.P17740648219562975408

namespace A155597

/-- `∑[A052934(n)-floor(2^(n-1))]` -/
def P17740648219562975408.Spec : Prop :=
  ∀ n, P17740648219562975408.a n = A155597 n

end A155597

/-! ## A155597.P7942778157791519459

`Δ[A003464(n)-A000295(n)]`
-/

namespace A155597.P7942778157791519459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003464 n - A000295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155597.P7942778157791519459

namespace A155597

/-- `Δ[A003464(n)-A000295(n)]` -/
def P7942778157791519459.Spec : Prop :=
  ∀ n, P7942778157791519459.a n = A155597 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7942778157791519459.correct : P7942778157791519459.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155597] [A155597.P7942778157791519459.f1, A155597.P7942778157791519459.a, A155597.P8396953069529146360.a] [A000295, A000295.P9955939544913215267.a, A003464, A003464.P5796604965084250752.a]

end A155597

/-! ## A155597.P2080554313021952552

`∑[A000079(n)*A060816(n)]`
-/

namespace A155597.P2080554313021952552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A060816 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155597.P2080554313021952552

namespace A155597

/-- `∑[A000079(n)*A060816(n)]` -/
def P2080554313021952552.Spec : Prop :=
  ∀ n, P2080554313021952552.a n = A155597 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2080554313021952552.correct : P2080554313021952552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155597] [A155597.P2080554313021952552.f1, A155597.P2080554313021952552.a, A155597.P8396953069529146360.a] [A000079, A000079.P10855139691139572931.a, A060816, A060816.P7165518551279609164.a]

end A155597

/-! ## A155597.P14379246437312868941

`∑[∑[A011782(n)]*A060816(n)]`
-/

namespace A155597.P14379246437312868941
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A060816 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155597.P14379246437312868941

namespace A155597

/-- `∑[∑[A011782(n)]*A060816(n)]` -/
def P14379246437312868941.Spec : Prop :=
  ∀ n, P14379246437312868941.a n = A155597 n

end A155597

/-! ## A155597.P12570969733964164523

`ceil(A049294(n)/3)`
-/

namespace A155597.P12570969733964164523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A049294 n : ℚ) / 3⌉

end

end A155597.P12570969733964164523

namespace A155597

/-- `ceil(A049294(n)/3)` -/
def P12570969733964164523.Spec : Prop :=
  ∀ n, P12570969733964164523.a n = A155597 n

end A155597

/-! ## A155597.P6742648701885195155

`and(A155599(n), A155646(n))`
-/

namespace A155597.P6742648701885195155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A155599 n) (A155646 n)

end

end A155597.P6742648701885195155

namespace A155597

/-- `and(A155599(n), A155646(n))` -/
def P6742648701885195155.Spec : Prop :=
  ∀ n, P6742648701885195155.a n = A155597 n

end A155597

/-! ## A155597.P680727532113269780

`(A074620(n)+1)%A074603(n)`
-/

namespace A155597.P680727532113269780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A074620 n + 1) (A074603 n)

end

end A155597.P680727532113269780

namespace A155597

/-- `(A074620(n)+1)%A074603(n)` -/
def P680727532113269780.Spec : Prop :=
  ∀ n, P680727532113269780.a n = A155597 n

end A155597

/-!
# A155598: a(n) = 7^n-2^n+1.

The programs for A155598, the canonical program `A155598.P11403342762458531487` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155598 has offset 0).

The definition of A155598 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7^n-2^n+1` (program `A155598.P11403342762458531487`, by `A155598.P11403342762458531487.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155598.P11403342762458531487

`7^n-2^n+1`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A155598

/-- `7^n-2^n+1` -/
def P11403342762458531487.Spec : Prop :=
  ∀ n, P11403342762458531487.a n = A155598 n

theorem P11403342762458531487.correct : P11403342762458531487.Spec := by
  intro n
  simp only [A155598]

end A155598

/-! ## A155598.P17954321651903939303

`ogf((1-4x+9x^2)/(1-10x+23x^2-14x^3))`
-/

namespace A155598.P17954321651903939303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 9] [1, -10, 23, -14] n

end

end A155598.P17954321651903939303

namespace A155598

/-- `ogf((1-4x+9x^2)/(1-10x+23x^2-14x^3))` -/
def P17954321651903939303.Spec : Prop :=
  ∀ n, P17954321651903939303.a n = A155598 n

/-- Found by the tactic `generating_function`. -/
theorem P17954321651903939303.correct : P17954321651903939303.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155598, Nat.add_sub_cancel, A155598.P17954321651903939303.a, A155598.P11403342762458531487.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155598

/-! ## A155598.P15135766457256783151

`9*a(n-1)-14*a(n-2)+6` with `a(0)=1, a(1)=6`
-/

namespace A155598.P15135766457256783151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  9 * a (n - 1) - 14 * a (n - 2) + 6

end

end A155598.P15135766457256783151

namespace A155598

/-- `9*a(n-1)-14*a(n-2)+6` -/
def P15135766457256783151.Spec : Prop :=
  ∀ n, P15135766457256783151.a n = A155598 n

/-- Found by the tactic `recursion_induction`. -/
theorem P15135766457256783151.correct : P15135766457256783151.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A155598, Nat.add_sub_cancel, A155598.P15135766457256783151.a, A155598.P11403342762458531487.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A155598, Nat.add_sub_cancel, A155598.P15135766457256783151.a, A155598.P11403342762458531487.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A155598

/-! ## A155598.P14759048533683465144

`-xor(7^n-2^n, -1)`
-/

namespace A155598.P14759048533683465144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor ((7 ^ n : ℤ) - (2 ^ n : ℤ)) (-1)

end

end A155598.P14759048533683465144

namespace A155598

/-- `-xor(7^n-2^n, -1)` -/
def P14759048533683465144.Spec : Prop :=
  ∀ n, P14759048533683465144.a n = A155598 n

end A155598

/-! ## A155598.P14266860181780052380

`record[A190540(col(n))+1]`
-/

namespace A155598.P14266860181780052380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190540 (SequenceMachineLib.triCol n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155598.P14266860181780052380

namespace A155598

/-- `record[A190540(col(n))+1]` -/
def P14266860181780052380.Spec : Prop :=
  ∀ n, P14266860181780052380.a n = A155598 n

end A155598

/-! ## A155598.P15405608620722893150

`abs(2^n-A034491(n))`
-/

namespace A155598.P15405608620722893150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 ^ n : ℤ) - A034491 n|

end

end A155598.P15405608620722893150

namespace A155598

/-- `abs(2^n-A034491(n))` -/
def P15405608620722893150.Spec : Prop :=
  ∀ n, P15405608620722893150.a n = A155598 n

end A155598

/-! ## A155598.P14097753730813451008

`abs(2^n-1-A000420(n))`
-/

namespace A155598.P14097753730813451008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 ^ n : ℤ) - 1 - A000420 n|

end

end A155598.P14097753730813451008

namespace A155598

/-- `abs(2^n-1-A000420(n))` -/
def P14097753730813451008.Spec : Prop :=
  ∀ n, P14097753730813451008.a n = A155598 n

end A155598

/-! ## A155598.P17148640124544140977

`∑[A055272(n)-floor(2^(n-1))]`
-/

namespace A155598.P17148640124544140977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055272 n - ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155598.P17148640124544140977

namespace A155598

/-- `∑[A055272(n)-floor(2^(n-1))]` -/
def P17148640124544140977.Spec : Prop :=
  ∀ n, P17148640124544140977.a n = A155598 n

end A155598

/-! ## A155598.P12600371398427757396

`Δ[A023000(n)-A000295(n)]`
-/

namespace A155598.P12600371398427757396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023000 n - A000295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155598.P12600371398427757396

namespace A155598

/-- `Δ[A023000(n)-A000295(n)]` -/
def P12600371398427757396.Spec : Prop :=
  ∀ n, P12600371398427757396.a n = A155598 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12600371398427757396.correct : P12600371398427757396.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155598] [A155598.P12600371398427757396.f1, A155598.P12600371398427757396.a, A155598.P11403342762458531487.a] [A000295, A000295.P9955939544913215267.a, A023000, A023000.P211291010459174643.a]

end A155598

/-! ## A155598.P13680160077485516146

`Δ[A047852(n)-(A024000(n)+A000225(n))]`
-/

namespace A155598.P13680160077485516146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047852 n - (A024000 n + A000225 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155598.P13680160077485516146

namespace A155598

/-- `Δ[A047852(n)-(A024000(n)+A000225(n))]` -/
def P13680160077485516146.Spec : Prop :=
  ∀ n, P13680160077485516146.a n = A155598 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13680160077485516146.correct : P13680160077485516146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155598] [A155598.P13680160077485516146.f1, A155598.P13680160077485516146.a, A155598.P11403342762458531487.a] [A000225, A000225.P6535533121115206393.a, A024000, A024000.P8748414335487061084.a, A047852, A047852.P11940963155217222415.a]

end A155598

/-! ## A155598.P2607257763373355863

`A208704(n+1)%(A198647(n)+2^n)`
-/

namespace A155598.P2607257763373355863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A208704 (n + 1)) (A198647 n + (2 ^ n : ℤ))

end

end A155598.P2607257763373355863

namespace A155598

/-- `A208704(n+1)%(A198647(n)+2^n)` -/
def P2607257763373355863.Spec : Prop :=
  ∀ n, P2607257763373355863.a n = A155598 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2607257763373355863.correct : P2607257763373355863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155598] [A155598.P2607257763373355863.a, A155598.P11403342762458531487.a] [A198647, A198647.P10615548625283556023.a, A208704, A208704.P8210822804906090689.a]

end A155598

/-!
# A155599: a(n) = 8^n - 2^n + 1^n.

The programs for A155599, the canonical program `A155599.P14257603641218183126` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155599 has offset 0).

The definition of A155599 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8^n-2^n+1` (program `A155599.P14257603641218183126`, by `A155599.P14257603641218183126.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155599.P14257603641218183126

`8^n-2^n+1`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A155599

/-- `8^n-2^n+1` -/
def P14257603641218183126.Spec : Prop :=
  ∀ n, P14257603641218183126.a n = A155599 n

theorem P14257603641218183126.correct : P14257603641218183126.Spec := by
  intro n
  simp only [A155599]

end A155599

/-! ## A155599.P13403794638940483408

`ogf((1-4x+10x^2)/(1-11x+26x^2-16x^3))`
-/

namespace A155599.P13403794638940483408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 10] [1, -11, 26, -16] n

end

end A155599.P13403794638940483408

namespace A155599

/-- `ogf((1-4x+10x^2)/(1-11x+26x^2-16x^3))` -/
def P13403794638940483408.Spec : Prop :=
  ∀ n, P13403794638940483408.a n = A155599 n

/-- Found by the tactic `generating_function`. -/
theorem P13403794638940483408.correct : P13403794638940483408.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155599, Nat.add_sub_cancel, A155599.P13403794638940483408.a, A155599.P14257603641218183126.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155599

/-! ## A155599.P8280882543478463054

`8^n-2^n+1^n`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A155599.P8280882543478463054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 ^ n : ℤ) - (2 ^ n : ℤ) + (1 ^ n : ℤ)

end

end A155599.P8280882543478463054

namespace A155599

/-- `8^n-2^n+1^n` -/
def P8280882543478463054.Spec : Prop :=
  ∀ n, P8280882543478463054.a n = A155599 n

/-- Found by the tactic `unfold_ring`. -/
theorem P8280882543478463054.correct : P8280882543478463054.Spec := by
  intro n
  simp only [A155599, Nat.add_sub_cancel, A155599.P8280882543478463054.a, A155599.P14257603641218183126.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A155599

/-! ## A155599.P8613454079901387177

`10*a(n-1)-16*a(n-2)+7` with `a(0)=1, a(1)=7`
-/

namespace A155599.P8613454079901387177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n a =>
  10 * a (n - 1) - 16 * a (n - 2) + 7

end

end A155599.P8613454079901387177

namespace A155599

/-- `10*a(n-1)-16*a(n-2)+7` -/
def P8613454079901387177.Spec : Prop :=
  ∀ n, P8613454079901387177.a n = A155599 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8613454079901387177.correct : P8613454079901387177.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A155599, Nat.add_sub_cancel, A155599.P8613454079901387177.a, A155599.P14257603641218183126.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A155599, Nat.add_sub_cancel, A155599.P8613454079901387177.a, A155599.P14257603641218183126.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A155599

/-! ## A155599.P5251417904498793500

`or(1, 8^n-2^n)`
-/

namespace A155599.P5251417904498793500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((8 ^ n : ℤ) - (2 ^ n : ℤ))

end

end A155599.P5251417904498793500

namespace A155599

/-- `or(1, 8^n-2^n)` -/
def P5251417904498793500.Spec : Prop :=
  ∀ n, P5251417904498793500.a n = A155599 n

end A155599

/-! ## A155599.P18047547690076746280

`xor(1, 8^n-2^n)`
-/

namespace A155599.P18047547690076746280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((8 ^ n : ℤ) - (2 ^ n : ℤ))

end

end A155599.P18047547690076746280

namespace A155599

/-- `xor(1, 8^n-2^n)` -/
def P18047547690076746280.Spec : Prop :=
  ∀ n, P18047547690076746280.a n = A155599 n

end A155599

/-! ## A155599.P9977562223314809177

`abs(2^n-A062395(n))`
-/

namespace A155599.P9977562223314809177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 ^ n : ℤ) - A062395 n|

end

end A155599.P9977562223314809177

namespace A155599

/-- `abs(2^n-A062395(n))` -/
def P9977562223314809177.Spec : Prop :=
  ∀ n, P9977562223314809177.a n = A155599 n

end A155599

/-! ## A155599.P1378841283455961401

`abs(2^n-1-A001018(n))`
-/

namespace A155599.P1378841283455961401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 ^ n : ℤ) - 1 - A001018 n|

end

end A155599.P1378841283455961401

namespace A155599

/-- `abs(2^n-1-A001018(n))` -/
def P1378841283455961401.Spec : Prop :=
  ∀ n, P1378841283455961401.a n = A155599 n

end A155599

/-! ## A155599.P9191202751723611959

`∑[A055274(n)-A131577(n)]`
-/

namespace A155599.P9191202751723611959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055274 n - A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155599.P9191202751723611959

namespace A155599

/-- `∑[A055274(n)-A131577(n)]` -/
def P9191202751723611959.Spec : Prop :=
  ∀ n, P9191202751723611959.a n = A155599 n

end A155599

/-! ## A155599.P8755516505658912225

`Δ[A023001(n)-A000295(n)]`
-/

namespace A155599.P8755516505658912225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023001 n - A000295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155599.P8755516505658912225

namespace A155599

/-- `Δ[A023001(n)-A000295(n)]` -/
def P8755516505658912225.Spec : Prop :=
  ∀ n, P8755516505658912225.a n = A155599 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8755516505658912225.correct : P8755516505658912225.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155599] [A155599.P8755516505658912225.f1, A155599.P8755516505658912225.a, A155599.P14257603641218183126.a] [A000295, A000295.P9955939544913215267.a, A023001, A023001.P9482498461707251472.a]

end A155599

/-! ## A155599.P15418447986984928353

`record[1-(A137688(n)-A305561(A099375(n)))]`
-/

namespace A155599.P15418447986984928353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A137688 n - A305561 (A099375 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155599.P15418447986984928353

namespace A155599

/-- `record[1-(A137688(n)-A305561(A099375(n)))]` -/
def P15418447986984928353.Spec : Prop :=
  ∀ n, P15418447986984928353.a n = A155599 n

end A155599

