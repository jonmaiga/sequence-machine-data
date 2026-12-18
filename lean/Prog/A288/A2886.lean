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
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C001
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A288600: Fixed point of the mapping 00->0101, 10->1001, starting with 00.

The programs for A288600, the canonical program `A288600.P6950345829508358466` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288600 has offset 1).

The definition of A288600 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288600.P7213607779992738630

`char[A283794(1+n)]`
-/

namespace A288600.P7213607779992738630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283794 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288600.P7213607779992738630

namespace A288600

/-- `char[A283794(1+n)]` -/
def P7213607779992738630.Spec : Prop :=
  ∀ n, (P7213607779992738630.a n : ℤ) = A288600 (n + 1)

end A288600

/-! ## A288600.P13001622065356760258

`Δ[fp[A288602(n+1)]]`
-/

namespace A288600.P13001622065356760258
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288602 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288600.P13001622065356760258

namespace A288600

/-- `Δ[fp[A288602(n+1)]]` -/
def P13001622065356760258.Spec : Prop :=
  ∀ n, P13001622065356760258.a n = A288600 (n + 1)

end A288600

/-! ## A288600.P6950345829508358466

`A288375(abs(1-n)+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A288600

/-- `A288375(abs(1-n)+1)` -/
def P6950345829508358466.Spec : Prop :=
  ∀ n, P6950345829508358466.a n = A288600 (n + 1)

theorem P6950345829508358466.correct : P6950345829508358466.Spec := by
  intro n
  simp only [A288600, Nat.add_sub_cancel]

end A288600

/-! ## A288600.P4918533064972488521

`char[A288602(1+n)-1]`
-/

namespace A288600.P4918533064972488521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288602 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288600.P4918533064972488521

namespace A288600

/-- `char[A288602(1+n)-1]` -/
def P4918533064972488521.Spec : Prop :=
  ∀ n, (P4918533064972488521.a n : ℤ) = A288600 (n + 1)

end A288600

/-! ## A288600.P18289135786646705342

`char[comp[A288601(1+n)-1]]`
-/

namespace A288600.P18289135786646705342
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288601 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288600.P18289135786646705342

namespace A288600

/-- `char[comp[A288601(1+n)-1]]` -/
def P18289135786646705342.Spec : Prop :=
  ∀ n, (P18289135786646705342.a n : ℤ) = A288600 (n + 1)

end A288600

/-! ## A288600.P1588353369913323425

`char[eq[1, A288375(n+1)]+1]`
-/

namespace A288600.P1588353369913323425
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288375 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288600.P1588353369913323425

namespace A288600

/-- `char[eq[1, A288375(n+1)]+1]` -/
def P1588353369913323425.Spec : Prop :=
  ∀ n, (P1588353369913323425.a n : ℤ) = A288600 (n + 1)

end A288600

/-! ## A288600.P14866000615964263455

`char[A288931(2*n+1)-n]`
-/

namespace A288600.P14866000615964263455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (2 * n + 1) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288600.P14866000615964263455

namespace A288600

/-- `char[A288931(2*n+1)-n]` -/
def P14866000615964263455.Spec : Prop :=
  ∀ n, (P14866000615964263455.a n : ℤ) = A288600 (n + 1)

end A288600

/-! ## A288600.P6424555835355989552

`A057427(n*A288375(A028310(n)))`
-/

namespace A288600.P6424555835355989552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 ((n : ℤ) * A288375 (A028310 n).toNat).toNat

end

end A288600.P6424555835355989552

namespace A288600

/-- `A057427(n*A288375(A028310(n)))` -/
def P6424555835355989552.Spec : Prop :=
  ∀ n, P6424555835355989552.a n = A288600 (n + 1)

end A288600

/-! ## A288600.P7985007430046603255

`and(A180516(n+1), A288375(A028310(n)))`
-/

namespace A288600.P7985007430046603255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A180516 (n + 1)) (A288375 (A028310 n).toNat)

end

end A288600.P7985007430046603255

namespace A288600

/-- `and(A180516(n+1), A288375(A028310(n)))` -/
def P7985007430046603255.Spec : Prop :=
  ∀ n, P7985007430046603255.a n = A288600 (n + 1)

end A288600

/-!
# A288601: Positions of 0 in A288600; complement of A288602.

The programs for A288601, the canonical program `A288601.P8264782389311763790` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288601 has offset 1).

The definition of A288601 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288601.P17717327761325236708

`comp[A283794(1+n)]+1`
-/

namespace A288601.P17717327761325236708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283794 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288601.P17717327761325236708

namespace A288601

/-- `comp[A283794(1+n)]+1` -/
def P17717327761325236708.Spec : Prop :=
  ∀ n, (P17717327761325236708.a n : ℤ) = A288601 (n + 1)

end A288601

/-! ## A288601.P8199938917918420915

`comp[A288602(1+n)-1]+1`
-/

namespace A288601.P8199938917918420915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288602 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288601.P8199938917918420915

namespace A288601

/-- `comp[A288602(1+n)-1]+1` -/
def P8199938917918420915.Spec : Prop :=
  ∀ n, (P8199938917918420915.a n : ℤ) = A288601 (n + 1)

end A288601

/-! ## A288601.P8264782389311763790

`Δ[n²]-A007895(A028310(n)-1)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A288601

/-- `Δ[n²]-A007895(A028310(n)-1)` -/
def P8264782389311763790.Spec : Prop :=
  ∀ n, P8264782389311763790.a n = A288601 (n + 1)

theorem P8264782389311763790.correct : P8264782389311763790.Spec := by
  intro n
  simp only [A288601, Nat.add_sub_cancel]

end A288601

/-! ## A288601.P1425589878033957392

`lt[A288600(1+n), 1]+1`
-/

namespace A288601.P1425589878033957392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288601.P1425589878033957392

namespace A288601

/-- `lt[A288600(1+n), 1]+1` -/
def P1425589878033957392.Spec : Prop :=
  ∀ n, (P1425589878033957392.a n : ℤ) = A288601 (n + 1)

end A288601

/-! ## A288601.P12084238280770333683

`lt[n*A288600(A028310(n)), n]`
-/

namespace A288601.P12084238280770333683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A288600 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A288601.P12084238280770333683

namespace A288601

/-- `lt[n*A288600(A028310(n)), n]` -/
def P12084238280770333683.Spec : Prop :=
  ∀ n, (P12084238280770333683.a n : ℤ) = A288601 (n + 1)

end A288601

/-! ## A288601.P12403344707191266913

`record[n+1-A005843(n*A288600(n+1))]`
-/

namespace A288601.P12403344707191266913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A005843 ((n : ℤ) * A288600 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288601.P12403344707191266913

namespace A288601

/-- `record[n+1-A005843(n*A288600(n+1))]` -/
def P12403344707191266913.Spec : Prop :=
  ∀ n, P12403344707191266913.a n = A288601 (n + 1)

end A288601

/-! ## A288601.P3449786926433556370

`record[n+1-A133280(n*A288600(n+1))]`
-/

namespace A288601.P3449786926433556370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A133280 ((n : ℤ) * A288600 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288601.P3449786926433556370

namespace A288601

/-- `record[n+1-A133280(n*A288600(n+1))]` -/
def P3449786926433556370.Spec : Prop :=
  ∀ n, P3449786926433556370.a n = A288601 (n + 1)

end A288601

/-! ## A288601.P4689203993856454089

`record[n+1-A000203(n+1)*A288600(n+1)]`
-/

namespace A288601.P4689203993856454089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A000203 (n + 1) * A288600 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288601.P4689203993856454089

namespace A288601

/-- `record[n+1-A000203(n+1)*A288600(n+1)]` -/
def P4689203993856454089.Spec : Prop :=
  ∀ n, P4689203993856454089.a n = A288601 (n + 1)

end A288601

/-! ## A288601.P7923210587187208469

`eq[A000038(n), A288600(A000038(n)+n)]`
-/

namespace A288601.P7923210587187208469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288601.P7923210587187208469

namespace A288601

/-- `eq[A000038(n), A288600(A000038(n)+n)]` -/
def P7923210587187208469.Spec : Prop :=
  ∀ n, (P7923210587187208469.a n : ℤ) = A288601 (n + 1)

end A288601

/-! ## A288601.P5687784438097196271

`eq[A000007(n), A288600(A000007(n)+n)]`
-/

namespace A288601.P5687784438097196271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288601.P5687784438097196271

namespace A288601

/-- `eq[A000007(n), A288600(A000007(n)+n)]` -/
def P5687784438097196271.Spec : Prop :=
  ∀ n, (P5687784438097196271.a n : ℤ) = A288601 (n + 1)

end A288601

/-! ## A288601.P8866420907474348349

`A008619(record[(n+1)*(2-A288375(n+1))])`
-/

namespace A288601.P8866420907474348349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (2 - A288375 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A288601.P8866420907474348349

namespace A288601

/-- `A008619(record[(n+1)*(2-A288375(n+1))])` -/
def P8866420907474348349.Spec : Prop :=
  ∀ n, P8866420907474348349.a n = A288601 (n + 1)

end A288601

/-!
# A288602: Positions of 1 in A288600; complement of A288601.

The programs for A288602, the canonical program `A288602.P4961739272138677271` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288602 has offset 1).

The definition of A288602 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288602.P4961739272138677271

`A283794(1+n)+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A288602

/-- `A283794(1+n)+1` -/
def P4961739272138677271.Spec : Prop :=
  ∀ n, P4961739272138677271.a n = A288602 (n + 1)

theorem P4961739272138677271.correct : P4961739272138677271.Spec := by
  intro n
  simp only [A288602, Nat.add_sub_cancel]

end A288602

/-! ## A288602.P15275503121525265236

`comp[A288601(1+n)-1]+1`
-/

namespace A288602.P15275503121525265236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288601 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288602.P15275503121525265236

namespace A288602

/-- `comp[A288601(1+n)-1]+1` -/
def P15275503121525265236.Spec : Prop :=
  ∀ n, (P15275503121525265236.a n : ℤ) = A288602 (n + 1)

end A288602

/-! ## A288602.P6329787495956733010

`A288931(Δ[n²])+1-n`
-/

namespace A288602.P6329787495956733010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1 - (n : ℤ)

end

end A288602.P6329787495956733010

namespace A288602

/-- `A288931(Δ[n²])+1-n` -/
def P6329787495956733010.Spec : Prop :=
  ∀ n, P6329787495956733010.a n = A288602 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6329787495956733010.correct : P6329787495956733010.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288602] [A288602.P6329787495956733010.f1, A288602.P6329787495956733010.a, A288602.P4961739272138677271.a] [A283794, A283794.P5491480845354649629.f1, A283794.P5491480845354649629.a, A288931, A288931.P7227368664820079288.f1, A288931.P7227368664820079288.f2, A288931.P7227368664820079288.a, A288929, A288929.P9658926497667176175.f2, A288929.P9658926497667176175.f1, A288929.P9658926497667176175.a, A219641, A219641.P1602393212941527080.a, A007895, A007895.P12215982180762358004.a]

end A288602

/-! ## A288602.P18054781824603534485

`A288931(2*n+1)-(n-1)`
-/

namespace A288602.P18054781824603534485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (2 * n + 1) - ((n : ℤ) - 1)

end

end A288602.P18054781824603534485

namespace A288602

/-- `A288931(2*n+1)-(n-1)` -/
def P18054781824603534485.Spec : Prop :=
  ∀ n, P18054781824603534485.a n = A288602 (n + 1)

end A288602

/-! ## A288602.P2174722961744781843

`eq[1, A288375(n+1)]+2`
-/

namespace A288602.P2174722961744781843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288375 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A288602.P2174722961744781843

namespace A288602

/-- `eq[1, A288375(n+1)]+2` -/
def P2174722961744781843.Spec : Prop :=
  ∀ n, (P2174722961744781843.a n : ℤ) = A288602 (n + 1)

end A288602

/-! ## A288602.P13239210805050243639

`A020725(A283794(n+1))`
-/

namespace A288602.P13239210805050243639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A283794 (n + 1)).toNat

end

end A288602.P13239210805050243639

namespace A288602

/-- `A020725(A283794(n+1))` -/
def P13239210805050243639.Spec : Prop :=
  ∀ n, P13239210805050243639.a n = A288602 (n + 1)

end A288602

/-! ## A288602.P12874994728947500327

`lt[0, A288600(n+1)]+1`
-/

namespace A288602.P12874994728947500327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A288602.P12874994728947500327

namespace A288602

/-- `lt[0, A288600(n+1)]+1` -/
def P12874994728947500327.Spec : Prop :=
  ∀ n, (P12874994728947500327.a n : ℤ) = A288602 (n + 1)

end A288602

/-! ## A288602.P1030124720967144964

`lt[0, A288600(A028310(n))]`
-/

namespace A288602.P1030124720967144964
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A288602.P1030124720967144964

namespace A288602

/-- `lt[0, A288600(A028310(n))]` -/
def P1030124720967144964.Spec : Prop :=
  ∀ n, (P1030124720967144964.a n : ℤ) = A288602 (n + 1)

end A288602

/-! ## A288602.P12467649033978576266

`filter[A344180(n), A288600(#)]`
-/

namespace A288602.P12467649033978576266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288600 (f1 j).toNat = 1) n)

end

end A288602.P12467649033978576266

namespace A288602

/-- `filter[A344180(n), A288600(#)]` -/
def P12467649033978576266.Spec : Prop :=
  ∀ n, P12467649033978576266.a n = A288602 (n + 1)

end A288602

/-! ## A288602.P13215428815742863910

`eq[1, A288600(A000007(n)+n)]`
-/

namespace A288602.P13215428815742863910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288602.P13215428815742863910

namespace A288602

/-- `eq[1, A288600(A000007(n)+n)]` -/
def P13215428815742863910.Spec : Prop :=
  ∀ n, (P13215428815742863910.a n : ℤ) = A288602 (n + 1)

end A288602

/-! ## A288602.P6591819456954479136

`eq[1, A288600(A130706(n)+n)]`
-/

namespace A288602.P6591819456954479136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (A130706 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288602.P6591819456954479136

namespace A288602

/-- `eq[1, A288600(A130706(n)+n)]` -/
def P6591819456954479136.Spec : Prop :=
  ∀ n, (P6591819456954479136.a n : ℤ) = A288602 (n + 1)

end A288602

/-! ## A288602.P10688081552519553596

`eq[1, A288600(A169585(n)+n)]`
-/

namespace A288602.P10688081552519553596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (A169585 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288602.P10688081552519553596

namespace A288602

/-- `eq[1, A288600(A169585(n)+n)]` -/
def P10688081552519553596.Spec : Prop :=
  ∀ n, (P10688081552519553596.a n : ℤ) = A288602 (n + 1)

end A288602

/-! ## A288602.P10405802350358059747

`filter[A092942(n+1), A288600(#)]`
-/

namespace A288602.P10405802350358059747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288600 (f1 j).toNat = 1) n)

end

end A288602.P10405802350358059747

namespace A288602

/-- `filter[A092942(n+1), A288600(#)]` -/
def P10405802350358059747.Spec : Prop :=
  ∀ n, P10405802350358059747.a n = A288602 (n + 1)

end A288602

/-! ## A288602.P368128187547468895

`filter[A282738(n), A288600(#)]`
-/

namespace A288602.P368128187547468895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288600 (f1 j).toNat = 1) n)

end

end A288602.P368128187547468895

namespace A288602

/-- `filter[A282738(n), A288600(#)]` -/
def P368128187547468895.Spec : Prop :=
  ∀ n, P368128187547468895.a n = A288602 (n + 1)

end A288602

/-! ## A288602.P11838408497586354294

`filter[A152271(n), A288600(#)]`
-/

namespace A288602.P11838408497586354294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288600 (f1 j).toNat = 1) n)

end

end A288602.P11838408497586354294

namespace A288602

/-- `filter[A152271(n), A288600(#)]` -/
def P11838408497586354294.Spec : Prop :=
  ∀ n, P11838408497586354294.a n = A288602 (n + 1)

end A288602

/-! ## A288602.P7848022587324492891

`filter[A158416(n), A288600(#)]`
-/

namespace A288602.P7848022587324492891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288600 (f1 j).toNat = 1) n)

end

end A288602.P7848022587324492891

namespace A288602

/-- `filter[A158416(n), A288600(#)]` -/
def P7848022587324492891.Spec : Prop :=
  ∀ n, P7848022587324492891.a n = A288602 (n + 1)

end A288602

/-! ## A288602.P9764523024559246086

`filter[A038459(n+1), A288600(#)]`
-/

namespace A288602.P9764523024559246086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288600 (f1 j).toNat = 1) n)

end

end A288602.P9764523024559246086

namespace A288602

/-- `filter[A038459(n+1), A288600(#)]` -/
def P9764523024559246086.Spec : Prop :=
  ∀ n, P9764523024559246086.a n = A288602 (n + 1)

end A288602

/-! ## A288602.P12157141210522939062

`filter[A133622(n+1), A288600(#)]`
-/

namespace A288602.P12157141210522939062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288600 (f1 j).toNat = 1) n)

end

end A288602.P12157141210522939062

namespace A288602

/-- `filter[A133622(n+1), A288600(#)]` -/
def P12157141210522939062.Spec : Prop :=
  ∀ n, P12157141210522939062.a n = A288602 (n + 1)

end A288602

/-! ## A288602.P14729683471714761103

`filter[A174571(n+1), A288600(#)]`
-/

namespace A288602.P14729683471714761103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288600 (f1 j).toNat = 1) n)

end

end A288602.P14729683471714761103

namespace A288602

/-- `filter[A174571(n+1), A288600(#)]` -/
def P14729683471714761103.Spec : Prop :=
  ∀ n, P14729683471714761103.a n = A288602 (n + 1)

end A288602

/-!
# A288603: a(n) = 2*a(n-1) - a(n-3) for n >= 3, where a(0) = 2, a(1) = 4, a(2) = 6, a(3) = 8.

The programs for A288603, the canonical program `A288603.P6951966911550313138` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288603 has offset 0).

The definition of A288603 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)-a(n-3)` (program `A288603.P6951966911550313138`, by `A288603.P6951966911550313138.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288603.P1836672023263736646

`ogf((2-2x^2-2x^3)/(1-2x+x^3))`
-/

namespace A288603.P1836672023263736646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -2, -2] [1, -2, 0, 1] n

end

end A288603.P1836672023263736646

namespace A288603

/-- `ogf((2-2x^2-2x^3)/(1-2x+x^3))` -/
def P1836672023263736646.Spec : Prop :=
  ∀ n, P1836672023263736646.a n = A288603 n

/-- Found by the tactic `generating_function`. -/
theorem P1836672023263736646.correct : P1836672023263736646.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288603, Nat.add_sub_cancel, A288603.P1836672023263736646.a, A288603.P6951966911550313138.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288603

/-! ## A288603.P6951966911550313138

`2*a(n-1)-a(n-3)` with `a(0)=2, a(1)=4, a(2)=6, a(3)=8`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288603

/-- `2*a(n-1)-a(n-3)` -/
def P6951966911550313138.Spec : Prop :=
  ∀ n, P6951966911550313138.a n = A288603 n

theorem P6951966911550313138.correct : P6951966911550313138.Spec := by
  intro n
  simp only [A288603]

end A288603

/-! ## A288603.P646389846101216731

`∑[ogf((-2+2x^2+2x^3)/(-1+x+x^2))]`
-/

namespace A288603.P646389846101216731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -2, -2] [1, -1, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288603.P646389846101216731

namespace A288603

/-- `∑[ogf((-2+2x^2+2x^3)/(-1+x+x^2))]` -/
def P646389846101216731.Spec : Prop :=
  ∀ n, P646389846101216731.a n = A288603 n

/-- Found by the tactic `keepers_merged`. -/
theorem P646389846101216731.correct : P646389846101216731.Spec := by
  sequence_tactic Tactics.keepers_merged [A288603] [A288603.P646389846101216731.f1, A288603.P646389846101216731.a, A288603.P6951966911550313138.a] []

end A288603

/-! ## A288603.P1076318462464938599

`and(floor(a(n-1)*ϕ), -2)` with `a(0)=2, a(1)=4`
-/

namespace A288603.P1076318462464938599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  Int.land ⌊(a (n - 1) : ℝ) * Real.goldenRatio⌋ (-2)

end

end A288603.P1076318462464938599

namespace A288603

/-- `and(floor(a(n-1)*ϕ), -2)` -/
def P1076318462464938599.Spec : Prop :=
  ∀ n, P1076318462464938599.a n = A288603 n

end A288603

/-! ## A288603.P7543206039077696233

`a(n-1)-2+a(n-2)` with `a(0)=2, a(1)=4, a(2)=6`
-/

namespace A288603.P7543206039077696233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 6] fun n a =>
  a (n - 1) - 2 + a (n - 2)

end

end A288603.P7543206039077696233

namespace A288603

/-- `a(n-1)-2+a(n-2)` -/
def P7543206039077696233.Spec : Prop :=
  ∀ n, P7543206039077696233.a n = A288603 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7543206039077696233.correct : P7543206039077696233.Spec := by
  sequence_tactic Tactics.keepers_merged [A288603] [A288603.P7543206039077696233.a, A288603.P6951966911550313138.a] []

end A288603

/-! ## A288603.P16500050694582832849

`a(n-1)-(2-a(n-2))` with `a(0)=2, a(1)=4, a(2)=6`
-/

namespace A288603.P16500050694582832849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 6] fun n a =>
  a (n - 1) - (2 - a (n - 2))

end

end A288603.P16500050694582832849

namespace A288603

/-- `a(n-1)-(2-a(n-2))` -/
def P16500050694582832849.Spec : Prop :=
  ∀ n, P16500050694582832849.a n = A288603 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16500050694582832849.correct : P16500050694582832849.Spec := by
  sequence_tactic Tactics.keepers_merged [A288603] [A288603.P16500050694582832849.a, A288603.P6951966911550313138.a] []

end A288603

/-! ## A288603.P7025510301156226841

`record[2*(A053602(n)+1)]`
-/

namespace A288603.P7025510301156226841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A053602 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288603.P7025510301156226841

namespace A288603

/-- `record[2*(A053602(n)+1)]` -/
def P7025510301156226841.Spec : Prop :=
  ∀ n, P7025510301156226841.a n = A288603 n

end A288603

/-! ## A288603.P12876049696007360959

`or(1, A128588(n+1))+1`
-/

namespace A288603.P12876049696007360959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A128588 (n + 1)) + 1

end

end A288603.P12876049696007360959

namespace A288603

/-- `or(1, A128588(n+1))+1` -/
def P12876049696007360959.Spec : Prop :=
  ∀ n, P12876049696007360959.a n = A288603 n

end A288603

/-! ## A288603.P7765326159145223772

`∑[abs(A128587(n+1))+1]`
-/

namespace A288603.P7765326159145223772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A128587 (n + 1)| + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288603.P7765326159145223772

namespace A288603

/-- `∑[abs(A128587(n+1))+1]` -/
def P7765326159145223772.Spec : Prop :=
  ∀ n, P7765326159145223772.a n = A288603 n

end A288603

/-! ## A288603.P2686077259281193245

`A006355(n)+a(n-1)` with `a(0)=2, a(1)=4`
-/

namespace A288603.P2686077259281193245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  A006355 n + a (n - 1)

end

end A288603.P2686077259281193245

namespace A288603

/-- `A006355(n)+a(n-1)` -/
def P2686077259281193245.Spec : Prop :=
  ∀ n, P2686077259281193245.a n = A288603 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2686077259281193245.correct : P2686077259281193245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288603] [A288603.P2686077259281193245.a, A288603.P6951966911550313138.a] [A006355, A006355.P1385237304681338080.a]

end A288603

/-! ## A288603.P15948583017967625473

`A118658(n)+a(n-1)` with `a(0)=2, a(1)=4`
-/

namespace A288603.P15948583017967625473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  A118658 n + a (n - 1)

end

end A288603.P15948583017967625473

namespace A288603

/-- `A118658(n)+a(n-1)` -/
def P15948583017967625473.Spec : Prop :=
  ∀ n, P15948583017967625473.a n = A288603 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15948583017967625473.correct : P15948583017967625473.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288603] [A288603.P15948583017967625473.a, A288603.P6951966911550313138.a] [A118658, A118658.P8652943087803871292.a]

end A288603

/-! ## A288603.P6301928634681411372

`A055389(n)+a(n-2)` with `a(0)=2, a(1)=4, a(2)=6`
-/

namespace A288603.P6301928634681411372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 6] fun n a =>
  A055389 n + a (n - 2)

end

end A288603.P6301928634681411372

namespace A288603

/-- `A055389(n)+a(n-2)` -/
def P6301928634681411372.Spec : Prop :=
  ∀ n, P6301928634681411372.a n = A288603 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6301928634681411372.correct : P6301928634681411372.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288603] [A288603.P6301928634681411372.a, A288603.P6951966911550313138.a] [A055389, A055389.P6564026117531553464.a]

end A288603

/-! ## A288603.P11069092049470461325

`A128588(n)+a(n-2)` with `a(0)=2, a(1)=4, a(2)=6`
-/

namespace A288603.P11069092049470461325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 6] fun n a =>
  A128588 n + a (n - 2)

end

end A288603.P11069092049470461325

namespace A288603

/-- `A128588(n)+a(n-2)` -/
def P11069092049470461325.Spec : Prop :=
  ∀ n, P11069092049470461325.a n = A288603 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11069092049470461325.correct : P11069092049470461325.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288603] [A288603.P11069092049470461325.a, A288603.P6951966911550313138.a] [A128588, A128588.P3651552534347073619.a]

end A288603

/-! ## A288603.P11433540287067281814

`2*floor((A000045(n+2)+2)/ϕ)`
-/

namespace A288603.P11433540287067281814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊(A000045 (n + 2) + 2 : ℝ) / Real.goldenRatio⌋

end

end A288603.P11433540287067281814

namespace A288603

/-- `2*floor((A000045(n+2)+2)/ϕ)` -/
def P11433540287067281814.Spec : Prop :=
  ∀ n, P11433540287067281814.a n = A288603 n

end A288603

/-! ## A288603.P10252367604971421925

`2*∑[A000045(char[1]+abs(1-n))]`
-/

namespace A288603.P10252367604971421925
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) + |1 - (n : ℤ)|).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A288603.P10252367604971421925

namespace A288603

/-- `2*∑[A000045(char[1]+abs(1-n))]` -/
def P10252367604971421925.Spec : Prop :=
  ∀ n, P10252367604971421925.a n = A288603 n

end A288603

/-! ## A288603.P7963512400400831194

`∑[2*A000045(n-floor(atan(n-1)))]`
-/

namespace A288603.P7963512400400831194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 ((n : ℤ) - ⌊Real.arctan ((n : ℤ) - 1 : ℝ)⌋).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288603.P7963512400400831194

namespace A288603

/-- `∑[2*A000045(n-floor(atan(n-1)))]` -/
def P7963512400400831194.Spec : Prop :=
  ∀ n, P7963512400400831194.a n = A288603 n

end A288603

/-! ## A288603.P4814190073171918545

`a(n-1)+2*A000045(n-1)` with `a(0)=2, a(1)=4`
-/

namespace A288603.P4814190073171918545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  a (n - 1) + 2 * A000045 (n - 1)

end

end A288603.P4814190073171918545

namespace A288603

/-- `a(n-1)+2*A000045(n-1)` -/
def P4814190073171918545.Spec : Prop :=
  ∀ n, P4814190073171918545.a n = A288603 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4814190073171918545.correct : P4814190073171918545.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288603] [A288603.P4814190073171918545.a, A288603.P6951966911550313138.a] [A000045, A000045.P11838749114346432762.a]

end A288603

/-! ## A288603.P338579792538753664

`∑[2*A000045(C(2, n+1)+n-1)]`
-/

namespace A288603.P338579792538753664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 ((Nat.choose 2 (n + 1) : ℤ) + ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288603.P338579792538753664

namespace A288603

/-- `∑[2*A000045(C(2, n+1)+n-1)]` -/
def P338579792538753664.Spec : Prop :=
  ∀ n, P338579792538753664.a n = A288603 n

end A288603

/-! ## A288603.P1882589625017391752

`A122553(n)+A001595(n)`
-/

namespace A288603.P1882589625017391752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122553 n + A001595 n

end

end A288603.P1882589625017391752

namespace A288603

/-- `A122553(n)+A001595(n)` -/
def P1882589625017391752.Spec : Prop :=
  ∀ n, P1882589625017391752.a n = A288603 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1882589625017391752.correct : P1882589625017391752.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288603] [A288603.P1882589625017391752.a, A288603.P6951966911550313138.a] [A001595, A001595.P7415644279485961533.a, A122553, A122553.P3927573479016407879.a]

end A288603

/-! ## A288603.P2478433258305187463

`A040002(n)+A019274(n+1)`
-/

namespace A288603.P2478433258305187463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040002 n + A019274 (n + 1)

end

end A288603.P2478433258305187463

namespace A288603

/-- `A040002(n)+A019274(n+1)` -/
def P2478433258305187463.Spec : Prop :=
  ∀ n, P2478433258305187463.a n = A288603 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2478433258305187463.correct : P2478433258305187463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288603] [A288603.P2478433258305187463.a, A288603.P6951966911550313138.a] [A019274, A019274.P14139806031149399444.a, A040002, A040002.P1122124363744800785.a]

end A288603

/-!
# A288604: a(n) = (n^9 - n)/10.

The programs for A288604, the canonical program `A288604.P14789957343447714302` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288604 has offset 1).

The definition of A288604 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A288604.anchor (n : ℕ) : (A288604 (n + 1) : ℚ) = (((n + 1) ^ 9 : ℤ) - (n + 1 : ℤ) : ℚ) / 10` in `Proof.A288.A288604`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288604.P14789957343447714302

`((n+1)^9-(n+1))/10`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288604

/-- `((n+1)^9-(n+1))/10` -/
def P14789957343447714302.Spec : Prop :=
  ∀ n, P14789957343447714302.a n = (A288604 (n + 1) : ℚ)

end A288604

/-! ## A288604.P1477688107070251897

`∑[Δ[A196289(n)]/10]`
-/

namespace A288604.P1477688107070251897
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196289 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 10

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288604.P1477688107070251897

namespace A288604

/-- `∑[Δ[A196289(n)]/10]` -/
def P1477688107070251897.Spec : Prop :=
  ∀ n, P1477688107070251897.a n = (A288604 (n + 1) : ℚ)

end A288604

/-! ## A288604.P16188134654235473926

`∑[(Δ[A001017(n)]-1)/10]`
-/

namespace A288604.P16188134654235473926
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001017 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n - 1 : ℚ) / 10

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288604.P16188134654235473926

namespace A288604

/-- `∑[(Δ[A001017(n)]-1)/10]` -/
def P16188134654235473926.Spec : Prop :=
  ∀ n, P16188134654235473926.a n = (A288604 (n + 1) : ℚ)

end A288604

/-! ## A288604.P8057801348252608998

`((n+1)²²+1)*A164938(n+1)`
-/

namespace A288604.P8057801348252608998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2) ^ 2 + 1 : ℤ) * A164938 (n + 1)

end

end A288604.P8057801348252608998

namespace A288604

/-- `((n+1)²²+1)*A164938(n+1)` -/
def P8057801348252608998.Spec : Prop :=
  ∀ n, P8057801348252608998.a n = A288604 (n + 1)

end A288604

/-! ## A288604.P16534154685917563901

`A228292(n+1)/2*n/5`
-/

namespace A288604.P16534154685917563901
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228292 (n + 1) : ℚ) / 2 * ((n : ℚ) / 5)

end

end A288604.P16534154685917563901

namespace A288604

/-- `A228292(n+1)/2*n/5` -/
def P16534154685917563901.Spec : Prop :=
  ∀ n, P16534154685917563901.a n = (A288604 (n + 1) : ℚ)

end A288604

/-!
# A288605: Position of first appearance of each integer in A088568 (number of 1's minus number of 2's in first n terms of A000002).

The programs for A288605, there is no canonical definition to state claims against.
-/

/-! ## A288605.P8420742599366399407

`A274775(n+1)+A062157(A007918(n))`
-/

namespace A288605.P8420742599366399407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274775 (n + 1) + A062157 (A007918 n).toNat

end

end A288605.P8420742599366399407

/-! ## A288605.P17701771485738042675

`A274775(n+1)+A010815(A094497(n))`
-/

namespace A288605.P17701771485738042675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274775 (n + 1) + A010815 (A094497 n).toNat

end

end A288605.P17701771485738042675

/-! ## A288605.P7031639407192679885

`A274775(n+1)+A158388(A002264(n))`
-/

namespace A288605.P7031639407192679885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274775 (n + 1) + A158388 (A002264 n).toNat

end

end A288605.P7031639407192679885

/-! ## A288605.P8143834298799314166

`A274775(n+1)+A158388(A289207(n))`
-/

namespace A288605.P8143834298799314166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274775 (n + 1) + A158388 (A289207 n).toNat

end

end A288605.P8143834298799314166

/-! ## A288605.P7090458497601249039

`A274775(n+1)-A153881(A065033(n))`
-/

namespace A288605.P7090458497601249039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274775 (n + 1) - A153881 (A065033 n).toNat

end

end A288605.P7090458497601249039

/-!
# A288606: E.g.f. expansion of f(x) around x = 1, where f(x) is the coefficient from the tetration asymptotic: x^^n = x^^inf - f(x)*log(x^^inf)^n + O(log(x^^inf)^(2*n)).

The programs for A288606, there is no canonical definition to state claims against.
-/

/-! ## A288606.P15659389009483712286

`A226390(n^n+n)-1`
-/

namespace A288606.P15659389009483712286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226390 (n ^ n + n) - 1

end

end A288606.P15659389009483712286

/-! ## A288606.P6462997123467403533

`A360137(a(n-1)+1)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=6`
-/

namespace A288606.P6462997123467403533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2, 6] fun n a =>
  A360137 (a (n - 1) + 1).toNat

end

end A288606.P6462997123467403533

/-!
# A288607: Exponential reversion of A288606.

The programs for A288607, there is no canonical definition to state claims against.
-/

/-! ## A288607.P15645894989672747018

`A346482(A349310(n))-A293532(n)`
-/

namespace A288607.P15645894989672747018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346482 (A349310 n).toNat - A293532 n

end

end A288607.P15645894989672747018

/-!
# A288608: Primes of the form k!6+3, where k!6 is the sextuple factorial number (A085158).

The programs for A288608, there is no canonical definition to state claims against.
-/

/-! ## A288608.P6846229846762046453

`A085158(A287844(n+1))+3`
-/

namespace A288608.P6846229846762046453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A287844 (n + 1)).toNat + 3

end

end A288608.P6846229846762046453

/-! ## A288608.P10736346948039324548

`p?[A085158(n)+3]`
-/

namespace A288608.P10736346948039324548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288608.P10736346948039324548

/-! ## A288608.P9334526317712842684

`p?[A129116(A052905(n+2))+3]`
-/

namespace A288608.P9334526317712842684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129116 (A052905 (n + 2)).toNat + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288608.P9334526317712842684

/-!
# A288609: Primes of the form k!6+4, where k!6 is the sextuple factorial number (A085158).

The programs for A288609, there is no canonical definition to state claims against.
-/

/-! ## A288609.P6476308605920647147

`A085158(A287914(n+1))+4`
-/

namespace A288609.P6476308605920647147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A287914 (n + 1)).toNat + 4

end

end A288609.P6476308605920647147

/-! ## A288609.P10445948005471496920

`p?[A085158(n+1)+4]`
-/

namespace A288609.P10445948005471496920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (n + 1) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288609.P10445948005471496920

/-! ## A288609.P5355714731194983880

`record[∑{p}[A085158(n)+4, #]]`
-/

namespace A288609.P5355714731194983880
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 n + 4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288609.P5355714731194983880

/-! ## A288609.P11427676069215836708

`p?[A255176(n)+A085158(n)]`
-/

namespace A288609.P11427676069215836708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255176 n + A085158 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288609.P11427676069215836708

/-!
# A288610: Primes of the form k!6+6, where k!6 is the sextuple factorial number (A085158).

The programs for A288610, there is no canonical definition to state claims against.
-/

/-! ## A288610.P1002174385599399524

`A085158(A287956(n+1))+6`
-/

namespace A288610.P1002174385599399524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A287956 (n + 1)).toNat + 6

end

end A288610.P1002174385599399524

/-! ## A288610.P1281206295079469393

`record[A020639(A085158(n)+6)]`
-/

namespace A288610.P1281206295079469393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A085158 n + 6).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288610.P1281206295079469393

/-!
# A288611: Primes of the form k!6+8, where k!6 is the sextuple factorial number (A085158).

The programs for A288611, there is no canonical definition to state claims against.
-/

/-! ## A288611.P5438800647257833535

`A085158(A288152(n+1))+8`
-/

namespace A288611.P5438800647257833535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A288152 (n + 1)).toNat + 8

end

end A288611.P5438800647257833535

/-!
# A288612: Primes of the form k!6+12, where k!6 is the sextuple factorial number (A085158).

The programs for A288612, there is no canonical definition to state claims against.
-/

/-! ## A288612.P6677199042808176856

`p?[A085158(n+1)+12]`
-/

namespace A288612.P6677199042808176856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (n + 1) + 12

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288612.P6677199042808176856

/-! ## A288612.P17616263148317633855

`record[A020639(A085158(n)+12)]`
-/

namespace A288612.P17616263148317633855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A085158 n + 12).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288612.P17616263148317633855

/-! ## A288612.P9472327399113679660

`record[A014963(A085158(n)+12)]`
-/

namespace A288612.P9472327399113679660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A085158 n + 12).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288612.P9472327399113679660

/-!
# A288613: Primes of the form k!6+16, where k!6 is the sextuple factorial number (A085158).

The programs for A288613, there is no canonical definition to state claims against.
-/

/-! ## A288613.P2328884757154962515

`A085158(A288444(n+1))+16`
-/

namespace A288613.P2328884757154962515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A288444 (n + 1)).toNat + 16

end

end A288613.P2328884757154962515

/-! ## A288613.P15709365899815960987

`A085158(eq[A083382(n+4), A083912(n+1)])+16`
-/

namespace A288613.P15709365899815960987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083382 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083912 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n) + 16

end

end A288613.P15709365899815960987

/-! ## A288613.P6346034779544773741

`p?[A085158(n+1)+16]`
-/

namespace A288613.P6346034779544773741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (n + 1) + 16

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288613.P6346034779544773741

/-! ## A288613.P15895974548620945533

`record[A006530(A085158(n)+16)]`
-/

namespace A288613.P15895974548620945533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A085158 n + 16).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288613.P15895974548620945533

/-! ## A288613.P16485156492134580728

`record[A020639(A085158(n)+16)]`
-/

namespace A288613.P16485156492134580728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A085158 n + 16).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288613.P16485156492134580728

/-!
# A288614: Primes of the form k!6+18, where k!6 is the sextuple factorial number (A085158).

The programs for A288614, there is no canonical definition to state claims against.
-/

/-! ## A288614.P5556510751269649451

`A085158(A288445(n+1))+18`
-/

namespace A288614.P5556510751269649451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A288445 (n + 1)).toNat + 18

end

end A288614.P5556510751269649451

/-! ## A288614.P13172629735996928934

`p?[A288612(n+1)+6]`
-/

namespace A288614.P13172629735996928934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288612 (n + 1) + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288614.P13172629735996928934

/-! ## A288614.P14059298892497194326

`p?[A085158(n+1)+18]`
-/

namespace A288614.P14059298892497194326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (n + 1) + 18

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288614.P14059298892497194326

/-!
# A288615: Primes of the form k!6+24, where k!6 is the sextuple factorial number (A085158).

The programs for A288615, there is no canonical definition to state claims against.
-/

/-! ## A288615.P8835011727282741865

`A085158(A288446(n+1))+24`
-/

namespace A288615.P8835011727282741865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A288446 (n + 1)).toNat + 24

end

end A288615.P8835011727282741865

/-! ## A288615.P16298408223376435738

`p?[A085158(n)+24]`
-/

namespace A288615.P16298408223376435738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 n + 24

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288615.P16298408223376435738

/-!
# A288616: Primes of the form k!6+27, where k!6 is the sextuple factorial number (A085158).

The programs for A288616, there is no canonical definition to state claims against.
-/

/-! ## A288616.P5590436516199668495

`A085158(A288447(n+1))+27`
-/

namespace A288616.P5590436516199668495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A288447 (n + 1)).toNat + 27

end

end A288616.P5590436516199668495

/-! ## A288616.P10322647223649220355

`A085158(A014370(n+1)*A040000(3^n))+27`
-/

namespace A288616.P10322647223649220355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A014370 (n + 1) * A040000 (3 ^ n)).toNat + 27

end

end A288616.P10322647223649220355

/-! ## A288616.P16387941217312941217

`p?[A085158(n)+27]`
-/

namespace A288616.P16387941217312941217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 n + 27

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288616.P16387941217312941217

/-! ## A288616.P8949883340945973334

`p?[A288608(n+1)+24]`
-/

namespace A288616.P8949883340945973334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288608 (n + 1) + 24

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288616.P8949883340945973334

/-!
# A288617: Primes of the form k!6+32, where k!6 is the sextuple factorial number (A085158).

The programs for A288617, there is no canonical definition to state claims against.
-/

/-! ## A288617.P15766140592795909661

`A085158(A288448(n+1))+32`
-/

namespace A288617.P15766140592795909661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A288448 (n + 1)).toNat + 32

end

end A288617.P15766140592795909661

/-!
# A288618: Primes of the form k!6+36, where k!6 is the sextuple factorial number (A085158).

The programs for A288618, there is no canonical definition to state claims against.
-/

/-! ## A288618.P15811242181175772212

`A085158(A288449(n+1))+36`
-/

namespace A288618.P15811242181175772212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A288449 (n + 1)).toNat + 36

end

end A288618.P15811242181175772212

/-! ## A288618.P13067210515112851323

`p?[A085158(n+1)+36]`
-/

namespace A288618.P13067210515112851323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (n + 1) + 36

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288618.P13067210515112851323

/-!
# A288619: Primes of the form k!6+48, where k!6 is the sextuple factorial number (A085158).

The programs for A288619, there is no canonical definition to state claims against.
-/

/-! ## A288619.P7685056428055785066

`A085158(A288450(n+1))+48`
-/

namespace A288619.P7685056428055785066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A288450 (n + 1)).toNat + 48

end

end A288619.P7685056428055785066

/-!
# A288620: Triangle read by rows: T(n,k) = number of step shifted (decimated) sequence structures of length n using exactly k different symbols.

The programs for A288620, there is no canonical definition to state claims against.
-/

/-! ## A288620.P1673483487747986561

`A331953(A268436(n))`
-/

namespace A288620.P1673483487747986561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331953 (A268436 n).toNat

end

end A288620.P1673483487747986561

/-! ## A288620.P11281093402137593429

`A093684(A343804(n)²)`
-/

namespace A288620.P11281093402137593429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093684 (A343804 n ^ 2).toNat

end

end A288620.P11281093402137593429

/-! ## A288620.P15266025608161081896

`A114792(A142589(n))%9`
-/

namespace A288620.P15266025608161081896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A114792 (A142589 n).toNat) 9

end

end A288620.P15266025608161081896

/-! ## A288620.P3252221402133908028

`A227185((A039755(n)+2)²+1)`
-/

namespace A288620.P3252221402133908028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227185 ((A039755 n + 2) ^ 2 + 1).toNat

end

end A288620.P3252221402133908028

/-! ## A288620.P14632738141377644907

`A265745(C(n+1, A320796(n+1))-n)`
-/

namespace A288620.P14632738141377644907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265745 (Nat.choose (n + 1) (A320796 (n + 1)).toNat - n)

end

end A288620.P14632738141377644907

/-!
# A288621: Number of step shifted (decimated) sequence structures of length n using an infinite alphabet.

The programs for A288621, there is no canonical definition to state claims against.
-/

/-! ## A288621.P6189899560812314099

`A185284(n²+1)+A056395(n+1)`
-/

namespace A288621.P6189899560812314099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (n ^ 2 + 1) + A056395 (n + 1)

end

end A288621.P6189899560812314099

/-! ## A288621.P2688972627983857909

`A118685(A001519(n))+A056395(n+1)`
-/

namespace A288621.P2688972627983857909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118685 (A001519 n).toNat + A056395 (n + 1)

end

end A288621.P2688972627983857909

/-! ## A288621.P1522368756667102448

`A129251(A001861(n))+A056395(n+1)`
-/

namespace A288621.P1522368756667102448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129251 (A001861 n).toNat + A056395 (n + 1)

end

end A288621.P1522368756667102448

/-!
# A288622: 0-limiting word of the mapping 00->0110, 1->01, starting with 00.

The programs for A288622, there is no canonical definition to state claims against.
-/

/-! ## A288622.P4772414607888168336

`Δ[fp[A288624(n+1)]]`
-/

namespace A288622.P4772414607888168336
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288624 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288622.P4772414607888168336

/-! ## A288622.P5218326419369403557

`3%Δ[A288753(1+n)]`
-/

namespace A288622.P5218326419369403557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288753 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 3 (f1 (n + 1) - f1 n)

end

end A288622.P5218326419369403557

/-! ## A288622.P5234685432679455305

`ceil((-1)^Δ[A288753(n+1)]/5)`
-/

namespace A288622.P5234685432679455305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288753 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(-1 : ℚ) ^ (f1 (n + 1) - f1 n : ℤ) / 5⌉

end

end A288622.P5234685432679455305

/-! ## A288622.P9232794018498551795

`A007814(Δ[A288753(1+n)])`
-/

namespace A288622.P9232794018498551795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288753 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (f1 (n + 1) - f1 n).toNat

end

end A288622.P9232794018498551795

/-! ## A288622.P569718001271111908

`A059841(Δ[A288753(1+n)])`
-/

namespace A288622.P569718001271111908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288753 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (f1 (n + 1) - f1 n).toNat

end

end A288622.P569718001271111908

/-! ## A288622.P15552027153152851649

`A073429(Δ[A288753(n+1)])`
-/

namespace A288622.P15552027153152851649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288753 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073429 (f1 (n + 1) - f1 n).toNat

end

end A288622.P15552027153152851649

/-! ## A288622.P7482889800921101748

`A136590(Δ[A288753(n+1)])`
-/

namespace A288622.P7482889800921101748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288753 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136590 (f1 (n + 1) - f1 n).toNat

end

end A288622.P7482889800921101748

/-! ## A288622.P918157772503854209

`A138540(Δ[A288753(n+1)])`
-/

namespace A288622.P918157772503854209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288753 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138540 (f1 (n + 1) - f1 n).toNat

end

end A288622.P918157772503854209

/-! ## A288622.P3898854634333432474

`A244119(Δ[A288753(n+1)])`
-/

namespace A288622.P3898854634333432474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288753 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244119 (f1 (n + 1) - f1 n).toNat

end

end A288622.P3898854634333432474

/-! ## A288622.P3309269855673049200

`A275851(Δ[A288753(n+1)])`
-/

namespace A288622.P3309269855673049200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288753 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275851 (f1 (n + 1) - f1 n).toNat

end

end A288622.P3309269855673049200

/-!
# A288623: Positions of 0 in A288622; complement of A288624.

The programs for A288623, there is no canonical definition to state claims against.
-/

/-! ## A288623.P1769265596505377482

`comp[A288624(1+n)-1]+1`
-/

namespace A288623.P1769265596505377482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288624 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288623.P1769265596505377482

/-! ## A288623.P17597893623636605124

`comp[filter[A344180(n), A288622(#)]-1]+1`
-/

namespace A288623.P17597893623636605124
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => A288622 (f2 j).toNat = 1) n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288623.P17597893623636605124

/-! ## A288623.P1944364166003803339

`comp[(n+1)*A288622(n+1)]`
-/

namespace A288623.P1944364166003803339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A288622 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288623.P1944364166003803339

/-! ## A288623.P9597467348324607358

`A090106(2*n+1)-A105245(A016921(n))`
-/

namespace A288623.P9597467348324607358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090106 (2 * n + 1) - A105245 (A016921 n).toNat

end

end A288623.P9597467348324607358

/-! ## A288623.P7257308845163929134

`A113638(lt[A022604(n), A339645(2*(n+1))])`
-/

namespace A288623.P7257308845163929134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022604 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339645 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113638 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A288623.P7257308845163929134

/-!
# A288624: Positions of 1 in A288622; complement of A288623.

The programs for A288624, there is no canonical definition to state claims against.
-/

/-! ## A288624.P2299186048636720253

`comp[A288623(n+1)-1]+1`
-/

namespace A288624.P2299186048636720253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288623 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288624.P2299186048636720253

/-! ## A288624.P8411126755559977794

`record[(n+3)*A288622(n+3)]`
-/

namespace A288624.P8411126755559977794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * A288622 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288624.P8411126755559977794

/-! ## A288624.P18318379560761763576

`filter[A344180(n), A288622(#)]`
-/

namespace A288624.P18318379560761763576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288622 (f1 j).toNat = 1) n)

end

end A288624.P18318379560761763576

/-! ## A288624.P6279010713195530502

`filter[A063992(n+1), A288622(#)]`
-/

namespace A288624.P6279010713195530502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063992 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288622 (f1 j).toNat = 1) n)

end

end A288624.P6279010713195530502

/-! ## A288624.P17710495621964090892

`filter[A092942(n+1), A288622(#)]`
-/

namespace A288624.P17710495621964090892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288622 (f1 j).toNat = 1) n)

end

end A288624.P17710495621964090892

/-! ## A288624.P5043941082678502083

`filter[A152271(n), A288622(#)]`
-/

namespace A288624.P5043941082678502083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288622 (f1 j).toNat = 1) n)

end

end A288624.P5043941082678502083

/-! ## A288624.P15651005851602034063

`filter[A158416(n), A288622(#)]`
-/

namespace A288624.P15651005851602034063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288622 (f1 j).toNat = 1) n)

end

end A288624.P15651005851602034063

/-! ## A288624.P8571786352148866669

`filter[A133622(n+1), A288622(#)]`
-/

namespace A288624.P8571786352148866669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288622 (f1 j).toNat = 1) n)

end

end A288624.P8571786352148866669

/-! ## A288624.P8788272922401351978

`eq[1, A288622(A065033(A005843(n)))]`
-/

namespace A288624.P8788272922401351978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288622 (A065033 (A005843 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288624.P8788272922401351978

/-! ## A288624.P15114884217811658416

`filter[A100727(n), A288622(#)]`
-/

namespace A288624.P15114884217811658416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100727 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288622 (f1 j).toNat = 1) n)

end

end A288624.P15114884217811658416

/-! ## A288624.P15465597811920946088

`filter[A332864(n+1), A288622(#)]`
-/

namespace A288624.P15465597811920946088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288622 (f1 j).toNat = 1) n)

end

end A288624.P15465597811920946088

/-! ## A288624.P6870736517164434373

`filter[A115510(n+1), A288622(#)]`
-/

namespace A288624.P6870736517164434373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115510 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288622 (f1 j).toNat = 1) n)

end

end A288624.P6870736517164434373

/-! ## A288624.P11468972188445503281

`eq[1, A288622(A233583(n+1))]`
-/

namespace A288624.P11468972188445503281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288622 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288624.P11468972188445503281

/-! ## A288624.P7122966215874215903

`lt[A000007(n), n*A288622(A233583(n+1))]`
-/

namespace A288624.P7122966215874215903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A288622 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288624.P7122966215874215903

/-! ## A288624.P17751384656392618072

`lt[n/A115285(n), A288622(A233583(n+1))]`
-/

namespace A288624.P17751384656392618072
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A115285 n : ℚ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288622 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A288624.P17751384656392618072

/-!
# A288625: Positions of 0 in A288375; complement of A283794.

The programs for A288625, the canonical program `A288625.P5745602300368746224` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288625 has offset 1).

The definition of A288625 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288625.P8786935268405644576

`2+A219641(n)+n`
-/

namespace A288625.P8786935268405644576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A219641 n + (n : ℤ)

end

end A288625.P8786935268405644576

namespace A288625

/-- `2+A219641(n)+n` -/
def P8786935268405644576.Spec : Prop :=
  ∀ n, P8786935268405644576.a n = A288625 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8786935268405644576.correct : P8786935268405644576.Spec := by
  intro n
  simp only [A288625, Nat.add_sub_cancel, A288625.P8786935268405644576.a, A288625.P5745602300368746224.a, A143299, A143299.P12178535065792994724.a, A219641, A219641.P1602393212941527080.a, A007895, A007895.P12215982180762358004.a, A000120, A000120.P2816527436160941581.a, A003714, A003714.P565032106299634425.a, A003849, A003849.P15070805603138295355.a, A005187, A005187.P3874015513960485494.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288625

/-! ## A288625.P4666171821948052376

`2*(n+1)-A007895(n)`
-/

namespace A288625.P4666171821948052376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A007895 n

end

end A288625.P4666171821948052376

namespace A288625

/-- `2*(n+1)-A007895(n)` -/
def P4666171821948052376.Spec : Prop :=
  ∀ n, P4666171821948052376.a n = A288625 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4666171821948052376.correct : P4666171821948052376.Spec := by
  intro n
  simp only [A288625, Nat.add_sub_cancel, A288625.P4666171821948052376.a, A288625.P5745602300368746224.a, A007895, A007895.P12215982180762358004.a, A143299, A143299.P12178535065792994724.a, A000120, A000120.P2816527436160941581.a, A003714, A003714.P565032106299634425.a, A003849, A003849.P15070805603138295355.a, A005187, A005187.P3874015513960485494.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288625

/-! ## A288625.P9649656250099411388

`comp[A283794(n+1)-1]+1`
-/

namespace A288625.P9649656250099411388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283794 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288625.P9649656250099411388

namespace A288625

/-- `comp[A283794(n+1)-1]+1` -/
def P9649656250099411388.Spec : Prop :=
  ∀ n, (P9649656250099411388.a n : ℤ) = A288625 (n + 1)

end A288625

/-! ## A288625.P15362173712085596997

`comp[A288602(n+1)-2]+1`
-/

namespace A288625.P15362173712085596997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288602 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288625.P15362173712085596997

namespace A288625

/-- `comp[A288602(n+1)-2]+1` -/
def P15362173712085596997.Spec : Prop :=
  ∀ n, (P15362173712085596997.a n : ℤ) = A288625 (n + 1)

end A288625

/-! ## A288625.P7116945905251751934

`(A288930(n+1)+n+2)/2`
-/

namespace A288625.P7116945905251751934
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A288930 (n + 1) + (n + 2 : ℤ) : ℚ) / 2

end

end A288625.P7116945905251751934

namespace A288625

/-- `(A288930(n+1)+n+2)/2` -/
def P7116945905251751934.Spec : Prop :=
  ∀ n, P7116945905251751934.a n = (A288625 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7116945905251751934.correct : P7116945905251751934.Spec := by
  intro n
  simp only [A288625, Nat.add_sub_cancel, A288625.P7116945905251751934.a, A288625.P5745602300368746224.a, A143299, A143299.P12178535065792994724.a, A288930, A288930.P17252869167221688686.a, A007895, A007895.P12215982180762358004.a, A219641, A219641.P1602393212941527080.a, A000120, A000120.P2816527436160941581.a, A003714, A003714.P565032106299634425.a, A003849, A003849.P15070805603138295355.a, A005187, A005187.P3874015513960485494.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288625

/-! ## A288625.P5745602300368746224

`2*n+3-A143299(n+1)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A288625

/-- `2*n+3-A143299(n+1)` -/
def P5745602300368746224.Spec : Prop :=
  ∀ n, P5745602300368746224.a n = A288625 (n + 1)

theorem P5745602300368746224.correct : P5745602300368746224.Spec := by
  intro n
  simp only [A288625, Nat.add_sub_cancel]

end A288625

/-! ## A288625.P14094347095407322819

`A287659(n+1)-A213911(n)`
-/

namespace A288625.P14094347095407322819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287659 (n + 1) - A213911 n

end

end A288625.P14094347095407322819

namespace A288625

/-- `A287659(n+1)-A213911(n)` -/
def P14094347095407322819.Spec : Prop :=
  ∀ n, P14094347095407322819.a n = A288625 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14094347095407322819.correct : P14094347095407322819.Spec := by
  intro n
  simp only [A288625, Nat.add_sub_cancel, A288625.P14094347095407322819.a, A288625.P5745602300368746224.a, A143299, A143299.P12178535065792994724.a, A213911, A213911.P10704289243874186372.a, A287659, A287659.P10046964900207517982.a, A003849, A003849.P15070805603138295355.a, A007895, A007895.P12215982180762358004.a, A000120, A000120.P2816527436160941581.a, A003714, A003714.P565032106299634425.a, A005187, A005187.P3874015513960485494.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288625

/-! ## A288625.P14661720689776951809

`A003231(n+1)-(A007895(n)+A000201(n+1))`
-/

namespace A288625.P14661720689776951809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003231 (n + 1) - (A007895 n + A000201 (n + 1))

end

end A288625.P14661720689776951809

namespace A288625

/-- `A003231(n+1)-(A007895(n)+A000201(n+1))` -/
def P14661720689776951809.Spec : Prop :=
  ∀ n, P14661720689776951809.a n = A288625 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14661720689776951809.correct : P14661720689776951809.Spec := by
  intro n
  simp only [A288625, Nat.add_sub_cancel, A288625.P14661720689776951809.a, A288625.P5745602300368746224.a, A000201, A000201.P2935798382643029248.a, A003231, A003231.P12980204502534982762.a, A007895, A007895.P12215982180762358004.a, A143299, A143299.P12178535065792994724.a, A000120, A000120.P2816527436160941581.a, A003714, A003714.P565032106299634425.a, A003849, A003849.P15070805603138295355.a, A005187, A005187.P3874015513960485494.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288625

/-! ## A288625.P1295293081615655493

`A000120(n+1)+A005187(n+1)-A007895(n)`
-/

namespace A288625.P1295293081615655493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (n + 1) + (A005187 (n + 1) - A007895 n)

end

end A288625.P1295293081615655493

namespace A288625

/-- `A000120(n+1)+A005187(n+1)-A007895(n)` -/
def P1295293081615655493.Spec : Prop :=
  ∀ n, P1295293081615655493.a n = A288625 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1295293081615655493.correct : P1295293081615655493.Spec := by
  intro n
  simp only [A288625, Nat.add_sub_cancel, A288625.P1295293081615655493.a, A288625.P5745602300368746224.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, A007895, A007895.P12215982180762358004.a, A143299, A143299.P12178535065792994724.a, A003714, A003714.P565032106299634425.a, A003849, A003849.P15070805603138295355.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288625

/-! ## A288625.P5765897945072798058

`A288601(2+n)-1`
-/

namespace A288625.P5765897945072798058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288601 (2 + n) - 1

end

end A288625.P5765897945072798058

namespace A288625

/-- `A288601(2+n)-1` -/
def P5765897945072798058.Spec : Prop :=
  ∀ n, P5765897945072798058.a n = A288625 (n + 1)

end A288625

/-! ## A288625.P15350229279304253582

`∑[abs(Δ[A288601(n+1)])]`
-/

namespace A288625.P15350229279304253582
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288601 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288625.P15350229279304253582

namespace A288625

/-- `∑[abs(Δ[A288601(n+1)])]` -/
def P15350229279304253582.Spec : Prop :=
  ∀ n, P15350229279304253582.a n = A288625 (n + 1)

end A288625

/-! ## A288625.P9971049334749632429

`lt[A288375(n+1), 1]+1`
-/

namespace A288625.P9971049334749632429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288375 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288625.P9971049334749632429

namespace A288625

/-- `lt[A288375(n+1), 1]+1` -/
def P9971049334749632429.Spec : Prop :=
  ∀ n, (P9971049334749632429.a n : ℤ) = A288625 (n + 1)

end A288625

/-! ## A288625.P8989752617078250931

`lt[A288600(2+n), 1]+1`
-/

namespace A288625.P8989752617078250931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (2 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288625.P8989752617078250931

namespace A288625

/-- `lt[A288600(2+n), 1]+1` -/
def P8989752617078250931.Spec : Prop :=
  ∀ n, (P8989752617078250931.a n : ℤ) = A288625 (n + 1)

end A288625

/-! ## A288625.P3062717839842595545

`lt[A288600(A028310(n)+1), 1]`
-/

namespace A288625.P3062717839842595545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (A028310 n + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A288625.P3062717839842595545

namespace A288625

/-- `lt[A288600(A028310(n)+1), 1]` -/
def P3062717839842595545.Spec : Prop :=
  ∀ n, (P3062717839842595545.a n : ℤ) = A288625 (n + 1)

end A288625

/-! ## A288625.P16855362319495820919

`eq[A000007(n), A288600(n+1)]`
-/

namespace A288625.P16855362319495820919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288625.P16855362319495820919

namespace A288625

/-- `eq[A000007(n), A288600(n+1)]` -/
def P16855362319495820919.Spec : Prop :=
  ∀ n, (P16855362319495820919.a n : ℤ) = A288625 (n + 1)

end A288625

/-! ## A288625.P3021327692302294849

`eq[A000038(n), A288600(n+1)]`
-/

namespace A288625.P3021327692302294849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288625.P3021327692302294849

namespace A288625

/-- `eq[A000038(n), A288600(n+1)]` -/
def P3021327692302294849.Spec : Prop :=
  ∀ n, (P3021327692302294849.a n : ℤ) = A288625 (n + 1)

end A288625

/-! ## A288625.P17117077732825667622

`eq[A130706(n), A288600(n+1)]`
-/

namespace A288625.P17117077732825667622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288625.P17117077732825667622

namespace A288625

/-- `eq[A130706(n), A288600(n+1)]` -/
def P17117077732825667622.Spec : Prop :=
  ∀ n, (P17117077732825667622.a n : ℤ) = A288625 (n + 1)

end A288625

/-! ## A288625.P12619869209671153089

`eq[A169585(n), A288600(n+1)]`
-/

namespace A288625.P12619869209671153089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169585 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288625.P12619869209671153089

namespace A288625

/-- `eq[A169585(n), A288600(n+1)]` -/
def P12619869209671153089.Spec : Prop :=
  ∀ n, (P12619869209671153089.a n : ℤ) = A288625 (n + 1)

end A288625

/-! ## A288625.P16639988255532732209

`eq[1, A288600(n+1)+A054977(n)]`
-/

namespace A288625.P16639988255532732209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (n + 1) + A054977 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288625.P16639988255532732209

namespace A288625

/-- `eq[1, A288600(n+1)+A054977(n)]` -/
def P16639988255532732209.Spec : Prop :=
  ∀ n, (P16639988255532732209.a n : ℤ) = A288625 (n + 1)

end A288625

/-! ## A288625.P17130351904217084803

`eq[A154955(n+1), A288600(n+1)]`
-/

namespace A288625.P17130351904217084803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288625.P17130351904217084803

namespace A288625

/-- `eq[A154955(n+1), A288600(n+1)]` -/
def P17130351904217084803.Spec : Prop :=
  ∀ n, (P17130351904217084803.a n : ℤ) = A288625 (n + 1)

end A288625

/-!
# A288626: Numbers n such that n * (x-1)/x produces a rotation of the digits in n for some value of x.

The programs for A288626, there is no canonical definition to state claims against.
-/

/-! ## A288626.P4329714967651637261

`54*A130241(A336903(2*n+1))`
-/

namespace A288626.P4329714967651637261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  54 * A130241 (A336903 (2 * n + 1)).toNat

end

end A288626.P4329714967651637261

/-!
# A288628: Number of step cyclic shifted sequence structures of length n using an infinite alphabet.

The programs for A288628, there is no canonical definition to state claims against.
-/

/-! ## A288628.P15896717875373302894

`or(A056433(n+1), A084558(A056419(n+1)))`
-/

namespace A288628.P15896717875373302894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A056433 (n + 1)) (A084558 (A056419 (n + 1)).toNat)

end

end A288628.P15896717875373302894

/-! ## A288628.P4851541336852826816

`or(A056433(n+1), A084558(A056428(n+1)))`
-/

namespace A288628.P4851541336852826816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A056433 (n + 1)) (A084558 (A056428 (n + 1)).toNat)

end

end A288628.P4851541336852826816

/-! ## A288628.P13652823430161176249

`or(A056433(n+1), A185284(A272861(n+1)))`
-/

namespace A288628.P13652823430161176249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A056433 (n + 1)) (A185284 (A272861 (n + 1)).toNat)

end

end A288628.P13652823430161176249

/-!
# A288630: McKay-Thompson series of class 6A for the Monster group with a(0) = 10.

The programs for A288630, there is no canonical definition to state claims against.
-/

/-! ## A288630.P2027644039776006699

`∑{#}[n, A058490(#)*A058490(n-#)]`
-/

namespace A288630.P2027644039776006699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A058490 k * A058490 (n - k)

end

end A288630.P2027644039776006699

/-!
# A288631: Numbers that are the sum of two nonzero square pyramidal numbers (A000330).

The programs for A288631, there is no canonical definition to state claims against.
-/

/-! ## A288631.P54921067559883883

`eq[2, A338493(n+1)]+1`
-/

namespace A288631.P54921067559883883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338493 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288631.P54921067559883883

/-! ## A288631.P3574531255851813623

`eq[2, A338493(A028310(n))]`
-/

namespace A288631.P3574531255851813623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338493 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288631.P3574531255851813623

/-! ## A288631.P16931483421806542581

`A020725(eq[2, A338493(n+1)])`
-/

namespace A288631.P16931483421806542581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338493 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288631.P16931483421806542581

/-! ## A288631.P10788928824233582126

`eq[2, A338493(A065033(2*n))]`
-/

namespace A288631.P10788928824233582126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338493 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288631.P10788928824233582126

/-! ## A288631.P6593059077870349380

`eq[2, A338493(A000007(n)+n)]`
-/

namespace A288631.P6593059077870349380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338493 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288631.P6593059077870349380

/-!
# A288632: Primes p such that (p+q)/6 is prime, q is the next prime after p.

The programs for A288632, there is no canonical definition to state claims against.
-/

/-! ## A288632.P13233460692502333587

`A151799(3*A163487(1+n))`
-/

namespace A288632.P13233460692502333587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (3 * A163487 (1 + n)).toNat

end

end A288632.P13233460692502333587

/-! ## A288632.P6700638978888481390

`A000040(A000720(3*A163487(n+1)))`
-/

namespace A288632.P6700638978888481390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A000720 (3 * A163487 (n + 1)).toNat).toNat

end

end A288632.P6700638978888481390

/-! ## A288632.P16860151082742939117

`A078587(3*A163487(n+1))`
-/

namespace A288632.P16860151082742939117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078587 (3 * A163487 (n + 1)).toNat

end

end A288632.P16860151082742939117

/-! ## A288632.P10236612831250499778

`A081259(A163487(n+1))`
-/

namespace A288632.P10236612831250499778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081259 (A163487 (n + 1)).toNat

end

end A288632.P10236612831250499778

/-! ## A288632.P9503176360994044370

`A002374(A075278(n+1))`
-/

namespace A288632.P9503176360994044370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002374 (A075278 (n + 1)).toNat

end

end A288632.P9503176360994044370

/-! ## A288632.P7945608156799532128

`A007917(3*A163487(n+1))`
-/

namespace A288632.P7945608156799532128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007917 (3 * A163487 (n + 1)).toNat

end

end A288632.P7945608156799532128

/-! ## A288632.P6373120519938844037

`A254862(3*A163487(n+1))`
-/

namespace A288632.P6373120519938844037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254862 (3 * A163487 (n + 1)).toNat

end

end A288632.P6373120519938844037

/-!
# A288633: Fixed point of the mapping 00->0110, 1->10, starting with 00.

The programs for A288633, there is no canonical definition to state claims against.
-/

/-! ## A288633.P701450858369432871

`Δ[fp[A288635(n+1)]]`
-/

namespace A288633.P701450858369432871
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288635 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288633.P701450858369432871

/-! ## A288633.P15159014382016362082

`char[comp[A288634(1+n)-1]]`
-/

namespace A288633.P15159014382016362082
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288634 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288633.P15159014382016362082

/-! ## A288633.P11356159133315611008

`3%Δ[comp[A288635(1+n)]]`
-/

namespace A288633.P11356159133315611008
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288635 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 3 ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A288633.P11356159133315611008

/-! ## A288633.P7245313283220552557

`1-char[A288634(n+1)-1]`
-/

namespace A288633.P7245313283220552557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288634 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288633.P7245313283220552557

/-! ## A288633.P10650387135043661298

`A035327(Δ[comp[A288635(n+1)]])`
-/

namespace A288633.P10650387135043661298
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288635 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035327 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A288633.P10650387135043661298

/-! ## A288633.P1030543099985038230

`A124210(Δ[comp[A288635(n+1)]])`
-/

namespace A288633.P1030543099985038230
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288635 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124210 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A288633.P1030543099985038230

/-! ## A288633.P13652337672270892909

`A288462(Δ[comp[A288635(n+1)]])`
-/

namespace A288633.P13652337672270892909
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288635 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288462 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A288633.P13652337672270892909

/-! ## A288633.P16168808679252233929

`A288596(Δ[comp[A288635(n+1)]])`
-/

namespace A288633.P16168808679252233929
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288635 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288596 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A288633.P16168808679252233929

/-! ## A288633.P1311007979685955047

`A288600(Δ[comp[A288635(n+1)]])`
-/

namespace A288633.P1311007979685955047
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288635 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A288633.P1311007979685955047

/-! ## A288633.P6886589728159372720

`A288640(Δ[comp[A288635(n+1)]])`
-/

namespace A288633.P6886589728159372720
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288635 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288640 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A288633.P6886589728159372720

/-! ## A288633.P9510727311279075248

`A288673(Δ[comp[A288635(n+1)]])`
-/

namespace A288633.P9510727311279075248
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288635 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288673 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A288633.P9510727311279075248

/-! ## A288633.P3208355295210829691

`A316863(Δ[A288634(A028310(n))])`
-/

namespace A288633.P3208355295210829691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288634 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316863 (f1 (n + 1) - f1 n).toNat

end

end A288633.P3208355295210829691

/-!
# A288634: Positions of 0 in A288633; complement of A288635.

The programs for A288634, there is no canonical definition to state claims against.
-/

/-! ## A288634.P18090845765842524428

`comp[A288635(n+1)-1]+1`
-/

namespace A288634.P18090845765842524428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288635 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288634.P18090845765842524428

/-! ## A288634.P11502364586045602471

`eq[0, A288633(1+n)]+1`
-/

namespace A288634.P11502364586045602471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288633 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288634.P11502364586045602471

/-! ## A288634.P5410036215066433061

`lt[A288633(n+1), 1]+1`
-/

namespace A288634.P5410036215066433061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288633 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288634.P5410036215066433061

/-! ## A288634.P5251186494157834482

`record[n+1-A238863(n)*A288633(n+1)]`
-/

namespace A288634.P5251186494157834482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A238863 n * A288633 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288634.P5251186494157834482

/-! ## A288634.P4833395669560122084

`record[n+1-A004442(n+1)*A288633(n+1)]`
-/

namespace A288634.P4833395669560122084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A004442 (n + 1) * A288633 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288634.P4833395669560122084

/-! ## A288634.P13841751479871913798

`record[(n+1)/A004442((n+1)*A288633(n+1))]`
-/

namespace A288634.P13841751479871913798
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A004442 ((n + 1 : ℤ) * A288633 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288634.P13841751479871913798

/-! ## A288634.P7752088537775645284

`record[(n+1)/A238863((n+1)*A288633(n+1))]`
-/

namespace A288634.P7752088537775645284
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A238863 ((n + 1 : ℤ) * A288633 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288634.P7752088537775645284

/-! ## A288634.P15839542677671210460

`eq[A028310(n)-n, A288633(A028310(n))]`
-/

namespace A288634.P15839542677671210460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288633 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288634.P15839542677671210460

/-!
# A288635: Positions of 1 in A288633; complement of A288634.

The programs for A288635, there is no canonical definition to state claims against.
-/

/-! ## A288635.P6744719614208396378

`comp[A288634(1+n)-1]+1`
-/

namespace A288635.P6744719614208396378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288634 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288635.P6744719614208396378

/-! ## A288635.P14673054450846174520

`eq[1, A288633(1+n)]+1`
-/

namespace A288635.P14673054450846174520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288633 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288635.P14673054450846174520

/-! ## A288635.P14579576523935653241

`record[2*A288633(2+n)+n]`
-/

namespace A288635.P14579576523935653241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A288633 (2 + n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288635.P14579576523935653241

/-! ## A288635.P9942074849532787876

`eq[1, A288633(A028310(n))]`
-/

namespace A288635.P9942074849532787876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288633 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288635.P9942074849532787876

/-! ## A288635.P13250993820356802999

`filter[A344180(n), A288633(#)]`
-/

namespace A288635.P13250993820356802999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288633 (f1 j).toNat = 1) n)

end

end A288635.P13250993820356802999

/-! ## A288635.P13077969770791442267

`A344180(eq[1, A288633(A344180(n))])`
-/

namespace A288635.P13077969770791442267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288633 (A344180 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288635.P13077969770791442267

/-! ## A288635.P7309652997273756059

`filter[A092942(n+1), A288633(#)]`
-/

namespace A288635.P7309652997273756059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288633 (f1 j).toNat = 1) n)

end

end A288635.P7309652997273756059

/-! ## A288635.P10492458051282952070

`filter[A282738(n), A288633(#)]`
-/

namespace A288635.P10492458051282952070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288633 (f1 j).toNat = 1) n)

end

end A288635.P10492458051282952070

/-! ## A288635.P13405152453127735079

`filter[A152271(n), A288633(#)]`
-/

namespace A288635.P13405152453127735079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288633 (f1 j).toNat = 1) n)

end

end A288635.P13405152453127735079

/-! ## A288635.P6210089956634667136

`filter[A158416(n), A288633(#)]`
-/

namespace A288635.P6210089956634667136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288633 (f1 j).toNat = 1) n)

end

end A288635.P6210089956634667136

/-! ## A288635.P3831418330685200501

`filter[A038459(n+1), A288633(#)]`
-/

namespace A288635.P3831418330685200501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288633 (f1 j).toNat = 1) n)

end

end A288635.P3831418330685200501

/-! ## A288635.P17591557733105032722

`filter[A133622(n+1), A288633(#)]`
-/

namespace A288635.P17591557733105032722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288633 (f1 j).toNat = 1) n)

end

end A288635.P17591557733105032722

/-! ## A288635.P17570396053747492963

`eq[1, A288633(A008619(A004273(n)))]`
-/

namespace A288635.P17570396053747492963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288633 (A008619 (A004273 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288635.P17570396053747492963

/-! ## A288635.P8839515214033378989

`eq[1, A288633(A065033(2*n))]`
-/

namespace A288635.P8839515214033378989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288633 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288635.P8839515214033378989

/-! ## A288635.P2157653983644356143

`filter[A174571(n+1), A288633(#)]`
-/

namespace A288635.P2157653983644356143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288633 (f1 j).toNat = 1) n)

end

end A288635.P2157653983644356143

/-! ## A288635.P4707223386601711290

`filter[A332864(n+1), A288633(#)]`
-/

namespace A288635.P4707223386601711290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288633 (f1 j).toNat = 1) n)

end

end A288635.P4707223386601711290

/-! ## A288635.P2335832609829140439

`filter[A105427(n+1), A288633(#)]`
-/

namespace A288635.P2335832609829140439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105427 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288633 (f1 j).toNat = 1) n)

end

end A288635.P2335832609829140439

/-!
# A288636: Height of power-tower factorization of n. Row lengths of A278028.

The programs for A288636, the canonical program `A288636.P6828430376458433623` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288636 has offset 1).

The definition of A288636 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288636.P6828430376458433623

`1+a(A052409(n+1)-1)` with `a(0)=0`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A288636

/-- `1+a(A052409(n+1)-1)` -/
def P6828430376458433623.Spec : Prop :=
  ∀ n, (P6828430376458433623.a n : ℤ) = A288636 (n + 1)

theorem P6828430376458433623.correct : P6828430376458433623.Spec := by
  intro n
  simp only [A288636, Nat.add_sub_cancel]

end A288636

/-! ## A288636.P6157594715195763273

`1+a(A158378(n+1)-1)` with `a(0)=0`
-/

namespace A288636.P6157594715195763273
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a (A158378 (n + 1) - 1).toNat

end

end A288636.P6157594715195763273

namespace A288636

/-- `1+a(A158378(n+1)-1)` -/
def P6157594715195763273.Spec : Prop :=
  ∀ n, (P6157594715195763273.a n : ℤ) = A288636 (n + 1)

end A288636

/-! ## A288636.P6563898784740911190

`1+a(A253641(1+n)-1)` with `a(0)=0`
-/

namespace A288636.P6563898784740911190
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a (A253641 (1 + n) - 1).toNat

end

end A288636.P6563898784740911190

namespace A288636

/-- `1+a(A253641(1+n)-1)` -/
def P6563898784740911190.Spec : Prop :=
  ∀ n, (P6563898784740911190.a n : ℤ) = A288636 (n + 1)

end A288636

/-! ## A288636.P5446624443108761954

`a(A023443(A253641(n+1)))+1` with `a(0)=0`
-/

namespace A288636.P5446624443108761954
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (A023443 (A253641 (n + 1)).toNat).toNat + 1

end

end A288636.P5446624443108761954

namespace A288636

/-- `a(A023443(A253641(n+1)))+1` -/
def P5446624443108761954.Spec : Prop :=
  ∀ n, (P5446624443108761954.a n : ℤ) = A288636 (n + 1)

end A288636

/-! ## A288636.P10937039393063385685

`A007097(a(A158378(n+1)-1))` with `a(0)=0`
-/

namespace A288636.P10937039393063385685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A007097 (a (A158378 (n + 1) - 1).toNat).toNat

end

end A288636.P10937039393063385685

namespace A288636

/-- `A007097(a(A158378(n+1)-1))` -/
def P10937039393063385685.Spec : Prop :=
  ∀ n, P10937039393063385685.a n = A288636 (n + 1)

end A288636

/-! ## A288636.P12218436989908093058

`A092386(a(A158378(n+1)-1))` with `a(0)=0`
-/

namespace A288636.P12218436989908093058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A092386 (a (A158378 (n + 1) - 1).toNat).toNat

end

end A288636.P12218436989908093058

namespace A288636

/-- `A092386(a(A158378(n+1)-1))` -/
def P12218436989908093058.Spec : Prop :=
  ∀ n, P12218436989908093058.a n = A288636 (n + 1)

end A288636

/-! ## A288636.P4629045848910585995

`a(A086520(A052409(n+1)²))+1` with `a(0)=0`
-/

namespace A288636.P4629045848910585995
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (A086520 (A052409 (n + 1) ^ 2).toNat).toNat + 1

end

end A288636.P4629045848910585995

namespace A288636

/-- `a(A086520(A052409(n+1)²))+1` -/
def P4629045848910585995.Spec : Prop :=
  ∀ n, (P4629045848910585995.a n : ℤ) = A288636 (n + 1)

end A288636

/-! ## A288636.P15944491911866799195

`A362611(A295931(n+1))+A057427(n)`
-/

namespace A288636.P15944491911866799195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362611 (A295931 (n + 1)).toNat + A057427 n

end

end A288636.P15944491911866799195

namespace A288636

/-- `A362611(A295931(n+1))+A057427(n)` -/
def P15944491911866799195.Spec : Prop :=
  ∀ n, P15944491911866799195.a n = A288636 (n + 1)

end A288636

/-! ## A288636.P7174638901479371657

`A362611(A295931(n+1))+A005171(2*(n+1))`
-/

namespace A288636.P7174638901479371657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362611 (A295931 (n + 1)).toNat + A005171 (2 * (n + 1))

end

end A288636.P7174638901479371657

namespace A288636

/-- `A362611(A295931(n+1))+A005171(2*(n+1))` -/
def P7174638901479371657.Spec : Prop :=
  ∀ n, P7174638901479371657.a n = A288636 (n + 1)

end A288636

/-! ## A288636.P12892170723874165761

`A000005(A000005(A295931(n+1)))*A052409(n²+1)`
-/

namespace A288636.P12892170723874165761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A000005 (A295931 (n + 1)).toNat).toNat * A052409 (n ^ 2 + 1)

end

end A288636.P12892170723874165761

namespace A288636

/-- `A000005(A000005(A295931(n+1)))*A052409(n²+1)` -/
def P12892170723874165761.Spec : Prop :=
  ∀ n, P12892170723874165761.a n = A288636 (n + 1)

end A288636

/-! ## A288636.P15641368961443710522

`A001221(A276717(n+2)*A295931(n+1))`
-/

namespace A288636.P15641368961443710522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A276717 (n + 2) * A295931 (n + 1)).toNat

end

end A288636.P15641368961443710522

namespace A288636

/-- `A001221(A276717(n+2)*A295931(n+1))` -/
def P15641368961443710522.Spec : Prop :=
  ∀ n, P15641368961443710522.a n = A288636 (n + 1)

end A288636

/-!
# A288637: Number of cycles in the grid graph P_4 X P_{n+1}.

The programs for A288637, the canonical program `A288637.P15314190241638535830` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288637 has offset 1).

The definition of A288637 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288637.P15314190241638535830

`ogf((6-14x+15x^2-16x^3-2x^4+x^5)/(1-9x+27x^2-38x^3+29x^4-11x^5-x^6+2x^7))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288637

/-- `ogf((6-14x+15x^2-16x^3-2x^4+x^5)/(1-9x+27x^2-38x^3+29x^4-11x^5-x^6+2x^7))` -/
def P15314190241638535830.Spec : Prop :=
  ∀ n, P15314190241638535830.a n = A288637 (n + 1)

theorem P15314190241638535830.correct : P15314190241638535830.Spec := by
  intro n
  simp only [A288637, Nat.add_sub_cancel]

end A288637

/-! ## A288637.P13818052322289528752

`A231829(∑[n+3]+1)`
-/

namespace A288637.P13818052322289528752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231829 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A288637.P13818052322289528752

namespace A288637

/-- `A231829(∑[n+3]+1)` -/
def P13818052322289528752.Spec : Prop :=
  ∀ n, P13818052322289528752.a n = A288637 (n + 1)

end A288637

/-!
# A288638: Number A(n,k) of n-digit biquanimous strings using digits {0,1,...,k}; square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A288638, there is no canonical definition to state claims against.
-/

/-! ## A288638.P12876153786733838228

`A238628(A107027(n)+1)`
-/

namespace A288638.P12876153786733838228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238628 (A107027 n + 1).toNat

end

end A288638.P12876153786733838228

/-! ## A288638.P9909176981763007425

`A340008(lcm(2, A107027(n)))`
-/

namespace A288638.P9909176981763007425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340008 (Int.lcm 2 (A107027 n))

end

end A288638.P9909176981763007425

/-!
# A288639: Products of two distinct numbers that are the average of a pair of twin primes.

The programs for A288639, there is no canonical definition to state claims against.
-/

/-! ## A288639.P4982359896179116393

`A141766(lt[10, A160185(3*n+2)])`
-/

namespace A288639.P4982359896179116393
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160185 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141766 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A288639.P4982359896179116393

/-! ## A288639.P3805716623994654374

`∩[A286195(n+1), A361169(n+1)]`
-/

namespace A288639.P3805716623994654374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286195 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361169 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288639.P3805716623994654374

/-! ## A288639.P14446114340432736066

`∩[A229488(n+1), A286195(n+1)]`
-/

namespace A288639.P14446114340432736066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229488 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286195 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288639.P14446114340432736066

/-!
# A288640: a(n) = (1 + sign(Im(ZetaZero(n)) - 2*Pi*e*exp(LambertW((n - 11/8)/e))))/2.

The programs for A288640, there is no canonical definition to state claims against.
-/

/-! ## A288640.P3115771691355505513

`Δ[fp[A282896(n+1)]]`
-/

namespace A288640.P3115771691355505513
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282896 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288640.P3115771691355505513

/-! ## A288640.P13825925073883311295

`char[A282896(1+n)-1]`
-/

namespace A288640.P13825925073883311295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282896 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288640.P13825925073883311295

/-! ## A288640.P5268751126134971239

`char[comp[A282897(1+n)-1]]`
-/

namespace A288640.P5268751126134971239
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282897 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288640.P5268751126134971239

/-! ## A288640.P11995329600987564944

`1-char[A282897(n+1)-1]`
-/

namespace A288640.P11995329600987564944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282897 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288640.P11995329600987564944

/-! ## A288640.P5567622058415404126

`A000007(A100060(n+1)*A180240(n+4))`
-/

namespace A288640.P5567622058415404126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A100060 (n + 1) * A180240 (n + 4)).toNat

end

end A288640.P5567622058415404126

/-!
# A288642: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 486", based on the 5-celled von Neumann neighborhood.

The programs for A288642, there is no canonical definition to state claims against.
-/

/-! ## A288642.P5361881447652035433

`A000042(n+1)%A289929(A028310(n))`
-/

namespace A288642.P5361881447652035433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000042 (n + 1)) (A289929 (A028310 n).toNat)

end

end A288642.P5361881447652035433

/-! ## A288642.P12178737865951198898

`A288394(n)+A289964(n)-A289929(n)`
-/

namespace A288642.P12178737865951198898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288394 n + (A289964 n - A289929 n)

end

end A288642.P12178737865951198898

/-! ## A288642.P18395467051415228715

`A288643(n)+A289930(n)-A289929(n)`
-/

namespace A288642.P18395467051415228715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288643 n + (A289930 n - A289929 n)

end

end A288642.P18395467051415228715

/-! ## A288642.P12247020600140840685

`A007088(A288644(n))`
-/

namespace A288642.P12247020600140840685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288644 n).toNat

end

end A288642.P12247020600140840685

/-! ## A288642.P578174080657160575

`A185544(2*A288644(n))`
-/

namespace A288642.P578174080657160575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288644 n).toNat

end

end A288642.P578174080657160575

/-!
# A288643: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 486", based on the 5-celled von Neumann neighborhood.

The programs for A288643, there is no canonical definition to state claims against.
-/

/-! ## A288643.P767815930220001667

`record[1+10*T(n-1,k)]-A289930(n)` with `a(0)=2, a(1)=1, a(2)=1, a(3)=11, a(4)=10, a(5)=0`
-/

namespace A288643.P767815930220001667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 1, 11, 10, 0] fun n f1 =>
  1 + 10 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - A289930 n

end

end A288643.P767815930220001667

/-! ## A288643.P9125230613247143862

`A283065(n)+A281756(n)-A289930(n)`
-/

namespace A288643.P9125230613247143862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283065 n + A281756 n - A289930 n

end

end A288643.P9125230613247143862

/-! ## A288643.P3842235875855722197

`A290229(n)+A285772(n)-A289930(n)`
-/

namespace A288643.P3842235875855722197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290229 n + A285772 n - A289930 n

end

end A288643.P3842235875855722197

/-! ## A288643.P3816819664699302828

`A289038(n)+A288050(n)-A289930(n)`
-/

namespace A288643.P3816819664699302828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289038 n + A288050 n - A289930 n

end

end A288643.P3816819664699302828

/-! ## A288643.P511298190828034796

`A289406(n)+A288012(n)-A289930(n)`
-/

namespace A288643.P511298190828034796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289406 n + A288012 n - A289930 n

end

end A288643.P511298190828034796

/-! ## A288643.P8171164484797879411

`A289527(n)+A288300(n)-A289930(n)`
-/

namespace A288643.P8171164484797879411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289527 n + A288300 n - A289930 n

end

end A288643.P8171164484797879411

/-! ## A288643.P1150670630364889652

`A289528(n)+A288301(n)-A289930(n)`
-/

namespace A288643.P1150670630364889652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289528 n + A288301 n - A289930 n

end

end A288643.P1150670630364889652

/-! ## A288643.P1202282080092007415

`A289577(n)+A288494(n)-A289930(n)`
-/

namespace A288643.P1202282080092007415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289577 n + A288494 n - A289930 n

end

end A288643.P1202282080092007415

/-! ## A288643.P1573200918118731849

`A288394(n)+A289964(n)-A289930(n)`
-/

namespace A288643.P1573200918118731849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288394 n + (A289964 n - A289930 n)

end

end A288643.P1573200918118731849

/-! ## A288643.P16339653928696580068

`A288642(n)+A289929(n)-A289930(n)`
-/

namespace A288643.P16339653928696580068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288642 n + (A289929 n - A289930 n)

end

end A288643.P16339653928696580068

/-! ## A288643.P9448773242160739147

`A000042(n+1)+A057428(n)*A289930(n)`
-/

namespace A288643.P9448773242160739147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) + A057428 n * A289930 n

end

end A288643.P9448773242160739147

/-!
# A288644: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 486", based on the 5-celled von Neumann neighborhood.

The programs for A288644, there is no canonical definition to state claims against.
-/

/-! ## A288644.P9296570524049301917

`A126646(n)%A289931(A028310(n))`
-/

namespace A288644.P9296570524049301917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A126646 n) (A289931 (A028310 n).toNat)

end

end A288644.P9296570524049301917

/-! ## A288644.P16297646833588803152

`A288395(n)+A289965(n)-A289931(n)`
-/

namespace A288644.P16297646833588803152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288395 n + (A289965 n - A289931 n)

end

end A288644.P16297646833588803152

/-! ## A288644.P11351466098683852596

`A288645(n)+A289932(n)-A289931(n)`
-/

namespace A288644.P11351466098683852596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288645 n + (A289932 n - A289931 n)

end

end A288644.P11351466098683852596

/-! ## A288644.P12743971942887215009

`A126646(n)-A289931(n)%A126646(2*n)`
-/

namespace A288644.P12743971942887215009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A289931 n) (A126646 (2 * n))

end

end A288644.P12743971942887215009

/-! ## A288644.P11956363042232298270

`A126646(n)-A289931(n)%A289929(n)`
-/

namespace A288644.P11956363042232298270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A289931 n) (A289929 n)

end

end A288644.P11956363042232298270

/-!
# A288645: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 486", based on the 5-celled von Neumann neighborhood.

The programs for A288645, there is no canonical definition to state claims against.
-/

/-! ## A288645.P17226494439657873503

`and(-A289932(n), A095121(n))`
-/

namespace A288645.P17226494439657873503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A289932 n) (A095121 n)

end

end A288645.P17226494439657873503

/-! ## A288645.P17508850542365868428

`xor(record[A324821(n+1)], A289932(n))`
-/

namespace A288645.P17508850542365868428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A289932 n)

end

end A288645.P17508850542365868428

/-! ## A288645.P3147747852372479157

`A052955(A004277(n))-A289932(n)`
-/

namespace A288645.P3147747852372479157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A004277 n).toNat - A289932 n

end

end A288645.P3147747852372479157

/-! ## A288645.P10174876772166079745

`A288905(n)+A288505(n)-A289932(n)`
-/

namespace A288645.P10174876772166079745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288905 n + A288505 n - A289932 n

end

end A288645.P10174876772166079745

/-! ## A288645.P5545392758523639053

`A288906(n)+A288506(n)-A289932(n)`
-/

namespace A288645.P5545392758523639053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288906 n + A288506 n - A289932 n

end

end A288645.P5545392758523639053

/-! ## A288645.P16381181833072084939

`A289377(n)+A288437(n)-A289932(n)`
-/

namespace A288645.P16381181833072084939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289377 n + A288437 n - A289932 n

end

end A288645.P16381181833072084939

/-! ## A288645.P5789816042186003705

`A289775(n)+A288045(n)-A289932(n)`
-/

namespace A288645.P5789816042186003705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289775 n + A288045 n - A289932 n

end

end A288645.P5789816042186003705

/-! ## A288645.P13789260532597076746

`A290065(n)+A287982(n)-A289932(n)`
-/

namespace A288645.P13789260532597076746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290065 n + A287982 n - A289932 n

end

end A288645.P13789260532597076746

/-! ## A288645.P7506694424054318543

`A289940(n)+A288125(n)-A289932(n)`
-/

namespace A288645.P7506694424054318543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289940 n + A288125 n - A289932 n

end

end A288645.P7506694424054318543

/-! ## A288645.P16591502559810870288

`A288395(n)+A289965(n)-A289932(n)`
-/

namespace A288645.P16591502559810870288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288395 n + (A289965 n - A289932 n)

end

end A288645.P16591502559810870288

/-! ## A288645.P15359845461625262579

`A288396(n)+A289966(n)-A289932(n)`
-/

namespace A288645.P15359845461625262579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288396 n + (A289966 n - A289932 n)

end

end A288645.P15359845461625262579

/-! ## A288645.P4229962852357896245

`A288644(n)+A289931(n)-A289932(n)`
-/

namespace A288645.P4229962852357896245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288644 n + (A289931 n - A289932 n)

end

end A288645.P4229962852357896245

/-! ## A288645.P17630091004569801130

`A287981(n)-(A289932(n)-A290064(n))`
-/

namespace A288645.P17630091004569801130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287981 n - (A289932 n - A290064 n)

end

end A288645.P17630091004569801130

/-! ## A288645.P26251353939892042

`A126646(n)-A289932(n)%A289929(n)`
-/

namespace A288645.P26251353939892042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A289932 n) (A289929 n)

end

end A288645.P26251353939892042

/-!
# A288646: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 489", based on the 5-celled von Neumann neighborhood.

The programs for A288646, there is no canonical definition to state claims against.
-/

/-! ## A288646.P238769516523961019

`A007088(A288648(n))`
-/

namespace A288646.P238769516523961019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288648 n).toNat

end

end A288646.P238769516523961019

/-! ## A288646.P9852763409422008996

`A185544(2*A288648(n))`
-/

namespace A288646.P9852763409422008996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288648 n).toNat

end

end A288646.P9852763409422008996

/-! ## A288646.P14372313895653817221

`A287910(n)-A185255(A047406(n+1))`
-/

namespace A288646.P14372313895653817221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287910 n - A185255 (A047406 (n + 1)).toNat

end

end A288646.P14372313895653817221

/-! ## A288646.P7716866029650417707

`A287910(n)-A185255(A060735(n+1))`
-/

namespace A288646.P7716866029650417707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287910 n - A185255 (A060735 (n + 1)).toNat

end

end A288646.P7716866029650417707

/-!
# A288647: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 489", based on the 5-celled von Neumann neighborhood.

The programs for A288647, there is no canonical definition to state claims against.
-/

/-! ## A288647.P14315363300006401389

`A007088(A288649(n))`
-/

namespace A288647.P14315363300006401389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288649 n).toNat

end

end A288647.P14315363300006401389

/-! ## A288647.P2952956614664604902

`A185544(2*A288649(n))`
-/

namespace A288647.P2952956614664604902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288649 n).toNat

end

end A288647.P2952956614664604902

/-!
# A288648: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 489", based on the 5-celled von Neumann neighborhood.

The programs for A288648, there is no canonical definition to state claims against.
-/

/-! ## A288648.P13510719002264348936

`A285818(n)+A037818(A012134(n))`
-/

namespace A288648.P13510719002264348936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285818 n + A037818 (A012134 n).toNat

end

end A288648.P13510719002264348936

/-! ## A288648.P4259662236117348428

`A287759(n)+A037818(A012134(n))`
-/

namespace A288648.P4259662236117348428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287759 n + A037818 (A012134 n).toNat

end

end A288648.P4259662236117348428

/-! ## A288648.P7290751888703008506

`A285818(n)+A065040(A099488(n))`
-/

namespace A288648.P7290751888703008506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285818 n + A065040 (A099488 n).toNat

end

end A288648.P7290751888703008506

/-! ## A288648.P18433220080630766958

`A287759(n)+A065040(A099488(n))`
-/

namespace A288648.P18433220080630766958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287759 n + A065040 (A099488 n).toNat

end

end A288648.P18433220080630766958

/-!
# A288649: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 489", based on the 5-celled von Neumann neighborhood.

The programs for A288649, there is no canonical definition to state claims against.
-/

/-! ## A288649.P15304101872906981248

`or(A263415(A267699(3*n+1)), A286963(n))`
-/

namespace A288649.P15304101872906981248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A263415 (A267699 (3 * n + 1)).toNat) (A286963 n)

end

end A288649.P15304101872906981248

/-!
# A288650: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 491", based on the 5-celled von Neumann neighborhood.

The programs for A288650, there is no canonical definition to state claims against.
-/

/-! ## A288650.P15999499079351529653

`A007088(A288652(n))`
-/

namespace A288650.P15999499079351529653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288652 n).toNat

end

end A288650.P15999499079351529653

/-! ## A288650.P5188191011519426175

`A185544(2*A288652(n))`
-/

namespace A288650.P5188191011519426175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288652 n).toNat

end

end A288650.P5188191011519426175

/-! ## A288650.P12776425245901156591

`A178569(A288652(n)%A072888(n+2))`
-/

namespace A288650.P12776425245901156591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178569 (Int.tmod (A288652 n) (A072888 (n + 2))).toNat

end

end A288650.P12776425245901156591

/-!
# A288651: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 491", based on the 5-celled von Neumann neighborhood.

The programs for A288651, there is no canonical definition to state claims against.
-/

/-! ## A288651.P10338903776745653017

`A007088(A288653(n))`
-/

namespace A288651.P10338903776745653017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288653 n).toNat

end

end A288651.P10338903776745653017

/-! ## A288651.P8459569158103329373

`A185544(2*A288653(n))`
-/

namespace A288651.P8459569158103329373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288653 n).toNat

end

end A288651.P8459569158103329373

/-! ## A288651.P11893104907895119565

`A178569(A288653(n*A288972(n)))`
-/

namespace A288651.P11893104907895119565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178569 (A288653 ((n : ℤ) * A288972 n).toNat).toNat

end

end A288651.P11893104907895119565

/-!
# A288652: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 491", based on the 5-celled von Neumann neighborhood.

The programs for A288652, there is no canonical definition to state claims against.
-/

/-! ## A288652.P1739746422126058752

`or(record[A359902(n+2)], A284041(n))`
-/

namespace A288652.P1739746422126058752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359902 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A284041 n)

end

end A288652.P1739746422126058752

/-! ## A288652.P11902836655962836068

`A287904(n)+A137579(A008324(n))`
-/

namespace A288652.P11902836655962836068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287904 n + A137579 (A008324 n).toNat

end

end A288652.P11902836655962836068

/-! ## A288652.P9136474013178743274

`A287904(n)+A001222(A255985(n))`
-/

namespace A288652.P9136474013178743274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287904 n + A001222 (A255985 n).toNat

end

end A288652.P9136474013178743274

/-! ## A288652.P15161817497200368386

`A287946(n)+A001221(A255985(n))`
-/

namespace A288652.P15161817497200368386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287946 n + A001221 (A255985 n).toNat

end

end A288652.P15161817497200368386

/-!
# A288653: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 491", based on the 5-celled von Neumann neighborhood.

The programs for A288653, there is no canonical definition to state claims against.
-/

/-! ## A288653.P17406568991896064137

`or(A000005(A001803(n)), A285559(n))`
-/

namespace A288653.P17406568991896064137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000005 (A001803 n).toNat) (A285559 n)

end

end A288653.P17406568991896064137

/-! ## A288653.P6006552508331373876

`or(A000005(A001803(n)), A286414(n))`
-/

namespace A288653.P6006552508331373876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000005 (A001803 n).toNat) (A286414 n)

end

end A288653.P6006552508331373876

/-! ## A288653.P12211928474367542539

`or(A285559(n), A322483(A000984(n)))`
-/

namespace A288653.P12211928474367542539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A285559 n) (A322483 (A000984 n).toNat)

end

end A288653.P12211928474367542539

/-! ## A288653.P1484276073466708691

`or(A000005(A128687(n+1)), A287760(n))`
-/

namespace A288653.P1484276073466708691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000005 (A128687 (n + 1)).toNat) (A287760 n)

end

end A288653.P1484276073466708691

/-!
# A288654: a(n) = (sigma(n)-n-1)*(3-omega(n)).

The programs for A288654, the canonical program `A288654.P16011546022855144532` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288654 has offset 1).

The definition of A288654 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A000203(n+1)-(n+1)-1)*(3-A001221(n+1))` (program `A288654.P16011546022855144532`, by `A288654.P16011546022855144532.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288654.P16011546022855144532

`(A000203(n+1)-(n+1)-1)*(3-A001221(n+1))`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288654

/-- `(A000203(n+1)-(n+1)-1)*(3-A001221(n+1))` -/
def P16011546022855144532.Spec : Prop :=
  ∀ n, P16011546022855144532.a n = A288654 (n + 1)

theorem P16011546022855144532.correct : P16011546022855144532.Spec := by
  intro n
  simp only [A288654, Nat.add_sub_cancel]

end A288654

/-! ## A288654.P6836431773425416179

`(1-A001065(n+1))*(A001221(n+1)-3)`
-/

namespace A288654.P6836431773425416179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A001065 (n + 1)) * (A001221 (n + 1) - 3)

end

end A288654.P6836431773425416179

namespace A288654

/-- `(1-A001065(n+1))*(A001221(n+1)-3)` -/
def P6836431773425416179.Spec : Prop :=
  ∀ n, P6836431773425416179.a n = A288654 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6836431773425416179.correct : P6836431773425416179.Spec := by
  intro n
  simp only [A288654, Nat.add_sub_cancel, A288654.P6836431773425416179.a, A288654.P16011546022855144532.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288654

/-!
# A288656: a(n) = Sum_{k=1..n} Sum_{i=floor((k-1)/2)..k-1} i * c(i), where c is the prime characteristic (A010051).

The programs for A288656, there is no canonical definition to state claims against.
-/

/-! ## A288656.P14964355628217655533

`∑[A288726(n)]`
-/

namespace A288656.P14964355628217655533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288726 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288656.P14964355628217655533

/-! ## A288656.P6623717301831285339

`A288726(char[1]+n)+a(n-1)` with `a(0)=0`
-/

namespace A288656.P6623717301831285339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A288726 ((if ∃ j, f1 j = n then 1 else 0) + n) + a (n - 1)

end

end A288656.P6623717301831285339

/-! ## A288656.P4239814354486092402

`∑[A139365(∑[A061355(n)])]`
-/

namespace A288656.P4239814354486092402
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139365 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288656.P4239814354486092402

/-! ## A288656.P16387294795076052149

`A018252(A159741(n+3)+1)%A060023(2*(n+2))`
-/

namespace A288656.P16387294795076052149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A018252 (A159741 (n + 3) + 1).toNat) (A060023 (2 * (n + 2)))

end

end A288656.P16387294795076052149

/-!
# A288657: Numbers whose squares have an odd number of digits.

The programs for A288657, there is no canonical definition to state claims against.
-/

/-! ## A288657.P18425787300005396591

`comp[A288658(n+1)]`
-/

namespace A288657.P18425787300005396591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288658 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288657.P18425787300005396591

/-! ## A288657.P9278058976544236264

`lt[A154443(A062383(n)), A061601(n)]`
-/

namespace A288657.P9278058976544236264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154443 (A062383 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288657.P9278058976544236264

/-! ## A288657.P5525668848665589734

`lt[A319867(1+n), A211637(A061601(n))]`
-/

namespace A288657.P5525668848665589734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319867 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211637 (A061601 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288657.P5525668848665589734

/-! ## A288657.P2526955437852719313

`lt[A030141(3*n+5), A262393(A143473(n))]`
-/

namespace A288657.P2526955437852719313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030141 (3 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262393 (A143473 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288657.P2526955437852719313

/-! ## A288657.P4453406365386160449

`lt[A008620(A114273(n+1)), A061601(n)]`
-/

namespace A288657.P4453406365386160449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A114273 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288657.P4453406365386160449

/-! ## A288657.P18009213096101474141

`lt[A008762(n), A008758(A061601(n))]`
-/

namespace A288657.P18009213096101474141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008762 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008758 (A061601 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288657.P18009213096101474141

/-! ## A288657.P17052929873968101423

`lt[A000030(n), A000030(A250043(n+4))]`
-/

namespace A288657.P17052929873968101423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000030 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000030 (A250043 (n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288657.P17052929873968101423

/-! ## A288657.P7386355127950419048

`lt[A134465(n+1), A134479(A061601(n))]`
-/

namespace A288657.P7386355127950419048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134465 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134479 (A061601 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288657.P7386355127950419048

/-! ## A288657.P8476033590882545993

`lt[A000124(A000720(n+1)), A061601(n)]`
-/

namespace A288657.P8476033590882545993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A000720 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288657.P8476033590882545993

/-! ## A288657.P6143216336961471079

`lt[A007092(A052406(n+1)), A061601(n)]`
-/

namespace A288657.P6143216336961471079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007092 (A052406 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288657.P6143216336961471079

/-! ## A288657.P10105697649731079562

`lt[A004525(A037463(n)), A061601(n)]`
-/

namespace A288657.P10105697649731079562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A037463 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288657.P10105697649731079562

/-!
# A288658: Numbers whose squares have an even number of digits.

The programs for A288658, there is no canonical definition to state claims against.
-/

/-! ## A288658.P9289508814920739136

`A000196(record[A020703(A296130(n+1))])`
-/

namespace A288658.P9289508814920739136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020703 (A296130 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A288658.P9289508814920739136

/-! ## A288658.P2132399436902977158

`A018091(C(n, A114585(n+1)))+a(n-1)` with `a(0)=4`
-/

namespace A288658.P2132399436902977158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A018091 (Nat.choose n (A114585 (n + 1)).toNat) + a (n - 1)

end

end A288658.P2132399436902977158

/-! ## A288658.P11086287415090933061

`A018091(floor(n/A114585(n+1)))+a(n-1)` with `a(0)=4`
-/

namespace A288658.P11086287415090933061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A018091 ⌊(n : ℚ) / (A114585 (n + 1) : ℚ)⌋.toNat + a (n - 1)

end

end A288658.P11086287415090933061

/-! ## A288658.P15815637449061842523

`∑[A131821(∑[A351096(3*n+4)])]`
-/

namespace A288658.P15815637449061842523
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351096 (3 * n + 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131821 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288658.P15815637449061842523

/-! ## A288658.P2652265341056280410

`∑[A348947(A038284(n)+1)]+3`
-/

namespace A288658.P2652265341056280410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348947 (A038284 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A288658.P2652265341056280410

/-!
# A288659: Numbers whose cubes have an odd number of digits.

The programs for A288659, the canonical program `A288659.P7293671446859665430` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288659 has offset 1).

The definition of A288659 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288659.P7293671446859665430

`comp[A288660(1+n)]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A288659

/-- `comp[A288660(1+n)]` -/
def P7293671446859665430.Spec : Prop :=
  ∀ n, (P7293671446859665430.a n : ℤ) = A288659 (n + 1)

theorem P7293671446859665430.correct : P7293671446859665430.Spec := by
  intro n
  simp only [A288659, Nat.add_sub_cancel]

end A288659

/-! ## A288659.P9330178049434064190

`eq[0, char[A288660(n+1)]/A000040(n+1)]`
-/

namespace A288659.P9330178049434064190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288660 (n + 1)

open Classical in
def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℚ) / (A000040 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A288659.P9330178049434064190

namespace A288659

/-- `eq[0, char[A288660(n+1)]/A000040(n+1)]` -/
def P9330178049434064190.Spec : Prop :=
  ∀ n, (P9330178049434064190.a n : ℤ) = A288659 (n + 1)

end A288659

/-! ## A288659.P15441932812723952764

`eq[0, char[A288660(n+1)]/A016861(2*n)]`
-/

namespace A288659.P15441932812723952764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288660 (n + 1)

open Classical in
def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℚ) / (A016861 (2 * n) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A288659.P15441932812723952764

namespace A288659

/-- `eq[0, char[A288660(n+1)]/A016861(2*n)]` -/
def P15441932812723952764.Spec : Prop :=
  ∀ n, (P15441932812723952764.a n : ℤ) = A288659 (n + 1)

end A288659

/-!
# A288660: Numbers whose cubes have an even number of digits.

The programs for A288660, the canonical program `A288660.P16979688566341528985` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288660 has offset 1).

The definition of A288660 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6829 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288660.P13729966759656566284

`comp[A288659(1+n)]`
-/

namespace A288660.P13729966759656566284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288659 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288660.P13729966759656566284

namespace A288660

/-- `comp[A288659(1+n)]` -/
def P13729966759656566284.Spec : Prop :=
  ∀ n, (P13729966759656566284.a n : ℤ) = A288660 (n + 1)

end A288660

/-! ## A288660.P16979688566341528985

`eq[2, gcd(2, A111393(n+1))]+1`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288660

/-- `eq[2, gcd(2, A111393(n+1))]+1` -/
def P16979688566341528985.Spec : Prop :=
  ∀ n, (P16979688566341528985.a n : ℤ) = A288660 (n + 1)

theorem P16979688566341528985.correct : P16979688566341528985.Spec := by
  intro n
  simp only [A288660, Nat.add_sub_cancel]

end A288660

/-! ## A288660.P16084406029651204162

`lt[char[A288659(n+1)], 1/A007318(n)]`
-/

namespace A288660.P16084406029651204162
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288659 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A007318 n : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f3 j) n

end

end A288660.P16084406029651204162

namespace A288660

/-- `lt[char[A288659(n+1)], 1/A007318(n)]` -/
def P16084406029651204162.Spec : Prop :=
  ∀ n, (P16084406029651204162.a n : ℤ) = A288660 (n + 1)

end A288660

/-! ## A288660.P2638650146448534524

`lt[char[A288659(n+1)]*A056109(n), n]`
-/

namespace A288660.P2638650146448534524
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288659 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A056109 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A288660.P2638650146448534524

namespace A288660

/-- `lt[char[A288659(n+1)]*A056109(n), n]` -/
def P2638650146448534524.Spec : Prop :=
  ∀ n, (P2638650146448534524.a n : ℤ) = A288660 (n + 1)

end A288660

/-! ## A288660.P9480036335216657570

`lt[(A000007(n)+n)*char[A288659(n+1)], n]`
-/

namespace A288660.P9480036335216657570
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288659 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000007 n + (n : ℤ)) * ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A288660.P9480036335216657570

namespace A288660

/-- `lt[(A000007(n)+n)*char[A288659(n+1)], n]` -/
def P9480036335216657570.Spec : Prop :=
  ∀ n, (P9480036335216657570.a n : ℤ) = A288660 (n + 1)

end A288660

/-! ## A288660.P13515694295574234722

`lt[((n+2)*char[A288659(n+1)])², A000040(n+1)]`
-/

namespace A288660.P13515694295574234722
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288659 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 2) * (if ∃ j, f2 j = (n : ℤ) then 1 else 0)) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n

end

end A288660.P13515694295574234722

namespace A288660

/-- `lt[((n+2)*char[A288659(n+1)])², A000040(n+1)]` -/
def P13515694295574234722.Spec : Prop :=
  ∀ n, (P13515694295574234722.a n : ℤ) = A288660 (n + 1)

end A288660

/-! ## A288660.P12320009169684022607

`lt[(A052905(n+7)-4)*char[A288659(n+1)], 2]`
-/

namespace A288660.P12320009169684022607
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288659 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A052905 (n + 7) - 4) * ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A288660.P12320009169684022607

namespace A288660

/-- `lt[(A052905(n+7)-4)*char[A288659(n+1)], 2]` -/
def P12320009169684022607.Spec : Prop :=
  ∀ n, (P12320009169684022607.a n : ℤ) = A288660 (n + 1)

end A288660

/-!
# A288661: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 493", based on the 5-celled von Neumann neighborhood.

The programs for A288661, the canonical program `A288661.P15032499298438258468` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288661 has offset 0).

The definition of A288661 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288661.P15032499298438258468

`A282415(A022998(n)%(n+2))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A288661

/-- `A282415(A022998(n)%(n+2))` -/
def P15032499298438258468.Spec : Prop :=
  ∀ n, P15032499298438258468.a n = A288661 n

theorem P15032499298438258468.correct : P15032499298438258468.Spec := by
  intro n
  simp only [A288661]

end A288661

/-! ## A288661.P3172294170404158983

`A290232(n)%(2*A282415(n))`
-/

namespace A288661.P3172294170404158983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A290232 n) (2 * A282415 n)

end

end A288661.P3172294170404158983

namespace A288661

/-- `A290232(n)%(2*A282415(n))` -/
def P3172294170404158983.Spec : Prop :=
  ∀ n, P3172294170404158983.a n = A288661 n

end A288661

/-! ## A288661.P10879751644953371074

`A000042(n+1)-A282416(n)%A000042(n+1)`
-/

namespace A288661.P10879751644953371074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) - Int.tmod (A282416 n) (A000042 (n + 1))

end

end A288661.P10879751644953371074

namespace A288661

/-- `A000042(n+1)-A282416(n)%A000042(n+1)` -/
def P10879751644953371074.Spec : Prop :=
  ∀ n, P10879751644953371074.a n = A288661 n

end A288661

/-! ## A288661.P16354214331957897428

`A007088(A288663(n))`
-/

namespace A288661.P16354214331957897428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288663 n).toNat

end

end A288661.P16354214331957897428

namespace A288661

/-- `A007088(A288663(n))` -/
def P16354214331957897428.Spec : Prop :=
  ∀ n, P16354214331957897428.a n = A288661 n

end A288661

/-!
# A288662: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 493", based on the 5-celled von Neumann neighborhood.

The programs for A288662, the canonical program `A288662.P8103200714732986102` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288662 has offset 0).

The definition of A288662 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288662.P12792924597231857585

`gcd(A285613(1+n), A285648(n))`
-/

namespace A288662.P12792924597231857585
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A285613 (1 + n)) (A285648 n)

end

end A288662.P12792924597231857585

namespace A288662

/-- `gcd(A285613(1+n), A285648(n))` -/
def P12792924597231857585.Spec : Prop :=
  ∀ n, (P12792924597231857585.a n : ℤ) = A288662 n

end A288662

/-! ## A288662.P8103200714732986102

`A285613(1+n)%Δ[A288661(n)]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A288662

/-- `A285613(1+n)%Δ[A288661(n)]` -/
def P8103200714732986102.Spec : Prop :=
  ∀ n, P8103200714732986102.a n = A288662 n

theorem P8103200714732986102.correct : P8103200714732986102.Spec := by
  intro n
  simp only [A288662]

end A288662

/-! ## A288662.P3037859794915023377

`A282916(n)+A282483(n)-A282415(n)`
-/

namespace A288662.P3037859794915023377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282916 n + A282483 n - A282415 n

end

end A288662.P3037859794915023377

namespace A288662

/-- `A282916(n)+A282483(n)-A282415(n)` -/
def P3037859794915023377.Spec : Prop :=
  ∀ n, P3037859794915023377.a n = A288662 n

end A288662

/-! ## A288662.P366151307530573365

`A288903(n)+A288503(n)-A282415(n)`
-/

namespace A288662.P366151307530573365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288903 n + A288503 n - A282415 n

end

end A288662.P366151307530573365

namespace A288662

/-- `A288903(n)+A288503(n)-A282415(n)` -/
def P366151307530573365.Spec : Prop :=
  ∀ n, P366151307530573365.a n = A288662 n

end A288662

/-! ## A288662.P1126628532720482788

`A289461(n)+A288764(n)-A282415(n)`
-/

namespace A288662.P1126628532720482788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289461 n + A288764 n - A282415 n

end

end A288662.P1126628532720482788

namespace A288662

/-- `A289461(n)+A288764(n)-A282415(n)` -/
def P1126628532720482788.Spec : Prop :=
  ∀ n, P1126628532720482788.a n = A288662 n

end A288662

/-! ## A288662.P14553027124302464341

`A000042(n+1)*A054977(n)-A282415(n)`
-/

namespace A288662.P14553027124302464341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) * A054977 n - A282415 n

end

end A288662.P14553027124302464341

namespace A288662

/-- `A000042(n+1)*A054977(n)-A282415(n)` -/
def P14553027124302464341.Spec : Prop :=
  ∀ n, P14553027124302464341.a n = A288662 n

end A288662

/-!
# A288663: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 493", based on the 5-celled von Neumann neighborhood.

The programs for A288663, the canonical program `A288663.P17279355229953542695` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288663 has offset 0).

The definition of A288663 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288663.P15395928875916716979

`ogf((1+2x-6x^2-2x^3+10x^4-8x^6)/(1-7x^2+14x^4-8x^6))`
-/

namespace A288663.P15395928875916716979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -6, -2, 10, 0, -8] [1, 0, -7, 0, 14, 0, -8] n

end

end A288663.P15395928875916716979

namespace A288663

/-- `ogf((1+2x-6x^2-2x^3+10x^4-8x^6)/(1-7x^2+14x^4-8x^6))` -/
def P15395928875916716979.Spec : Prop :=
  ∀ n, P15395928875916716979.a n = A288663 n

/-- Found by the tactic `generating_function`. -/
theorem P15395928875916716979.correct : P15395928875916716979.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288663, Nat.add_sub_cancel, A288663.P15395928875916716979.a, A288663.P17279355229953542695.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288663

/-! ## A288663.P17279355229953542695

`7*a(n-2)-14*a(n-4)+8*a(n-6)` with `a(0)=1, a(1)=2, a(2)=1, a(3)=12, a(4)=3, a(5)=56, a(6)=7`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288663

/-- `7*a(n-2)-14*a(n-4)+8*a(n-6)` -/
def P17279355229953542695.Spec : Prop :=
  ∀ n, P17279355229953542695.a n = A288663 n

theorem P17279355229953542695.correct : P17279355229953542695.Spec := by
  intro n
  simp only [A288663]

end A288663

/-! ## A288663.P11215453504963575293

`floor(A282417(n)/A040001(n))`
-/

namespace A288663.P11215453504963575293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A282417 n : ℚ) / (A040001 n : ℚ)⌋

end

end A288663.P11215453504963575293

namespace A288663

/-- `floor(A282417(n)/A040001(n))` -/
def P11215453504963575293.Spec : Prop :=
  ∀ n, P11215453504963575293.a n = A288663 n

end A288663

/-! ## A288663.P9433142235399980501

`A000225(A065033(n))*A072345(n)`
-/

namespace A288663.P9433142235399980501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (A065033 n).toNat * A072345 n

end

end A288663.P9433142235399980501

namespace A288663

/-- `A000225(A065033(n))*A072345(n)` -/
def P9433142235399980501.Spec : Prop :=
  ∀ n, P9433142235399980501.a n = A288663 n

end A288663

/-! ## A288663.P13267979562209184635

`xor(A000225(A110654(n)), A277936(n))`
-/

namespace A288663.P13267979562209184635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000225 (A110654 n).toNat) (A277936 n)

end

end A288663.P13267979562209184635

namespace A288663

/-- `xor(A000225(A110654(n)), A277936(n))` -/
def P13267979562209184635.Spec : Prop :=
  ∀ n, P13267979562209184635.a n = A288663 n

end A288663

/-! ## A288663.P12249188809835894023

`and(A282417(n), A288827(n))`
-/

namespace A288663.P12249188809835894023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A282417 n) (A288827 n)

end

end A288663.P12249188809835894023

namespace A288663

/-- `and(A282417(n), A288827(n))` -/
def P12249188809835894023.Spec : Prop :=
  ∀ n, P12249188809835894023.a n = A288663 n

end A288663

/-! ## A288663.P10840147108058171857

`and(A282417(n), A289882(n))`
-/

namespace A288663.P10840147108058171857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A282417 n) (A289882 n)

end

end A288663.P10840147108058171857

namespace A288663

/-- `and(A282417(n), A289882(n))` -/
def P10840147108058171857.Spec : Prop :=
  ∀ n, P10840147108058171857.a n = A288663 n

end A288663

/-! ## A288663.P6770448567549886195

`and(A282417(n), A290231(n))`
-/

namespace A288663.P6770448567549886195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A282417 n) (A290231 n)

end

end A288663.P6770448567549886195

namespace A288663

/-- `and(A282417(n), A290231(n))` -/
def P6770448567549886195.Spec : Prop :=
  ∀ n, P6770448567549886195.a n = A288663 n

end A288663

/-! ## A288663.P10825737815083325318

`and(A282417(n), A290297(n))`
-/

namespace A288663.P10825737815083325318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A282417 n) (A290297 n)

end

end A288663.P10825737815083325318

namespace A288663

/-- `and(A282417(n), A290297(n))` -/
def P10825737815083325318.Spec : Prop :=
  ∀ n, P10825737815083325318.a n = A288663 n

end A288663

/-! ## A288663.P6543451917324985336

`A282417(n-and(2, A085903(n+1)))`
-/

namespace A288663.P6543451917324985336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282417 ((n : ℤ) - Int.land 2 (A085903 (n + 1))).toNat

end

end A288663.P6543451917324985336

namespace A288663

/-- `A282417(n-and(2, A085903(n+1)))` -/
def P6543451917324985336.Spec : Prop :=
  ∀ n, P6543451917324985336.a n = A288663 n

end A288663

/-! ## A288663.P12497056225890159455

`A290234(n)%(A290235(n+1)+A290235(n+1))`
-/

namespace A288663.P12497056225890159455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A290234 n) (A290235 (n + 1) + A290235 (n + 1))

end

end A288663.P12497056225890159455

namespace A288663

/-- `A290234(n)%(A290235(n+1)+A290235(n+1))` -/
def P12497056225890159455.Spec : Prop :=
  ∀ n, P12497056225890159455.a n = A288663 n

end A288663

/-! ## A288663.P10795394931192287979

`xor(A131572(2*n+1), A278756(n+1))-A131572(2*n)`
-/

namespace A288663.P10795394931192287979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A131572 (2 * n + 1)) (A278756 (n + 1)) - A131572 (2 * n)

end

end A288663.P10795394931192287979

namespace A288663

/-- `xor(A131572(2*n+1), A278756(n+1))-A131572(2*n)` -/
def P10795394931192287979.Spec : Prop :=
  ∀ n, P10795394931192287979.a n = A288663 n

end A288663

/-!
# A288664: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 493", based on the 5-celled von Neumann neighborhood.

The programs for A288664, the canonical program `A288664.P1303306221405636160` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288664 has offset 0).

The definition of A288664 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288664.P1303306221405636160

`7*a(n-2)-14*a(n-4)+8*a(n-6)` with `a(0)=1, a(1)=1, a(2)=4, a(3)=3, a(4)=24, a(5)=7, a(6)=112`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288664

/-- `7*a(n-2)-14*a(n-4)+8*a(n-6)` -/
def P1303306221405636160.Spec : Prop :=
  ∀ n, P1303306221405636160.a n = A288664 n

theorem P1303306221405636160.correct : P1303306221405636160.Spec := by
  intro n
  simp only [A288664]

end A288664

/-! ## A288664.P2120282338162610640

`ogf((1+x-3x^2-4x^3+10x^4-8x^6)/(1-7x^2+14x^4-8x^6))`
-/

namespace A288664.P2120282338162610640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -3, -4, 10, 0, -8] [1, 0, -7, 0, 14, 0, -8] n

end

end A288664.P2120282338162610640

namespace A288664

/-- `ogf((1+x-3x^2-4x^3+10x^4-8x^6)/(1-7x^2+14x^4-8x^6))` -/
def P2120282338162610640.Spec : Prop :=
  ∀ n, P2120282338162610640.a n = A288664 n

/-- Found by the tactic `generating_function`. -/
theorem P2120282338162610640.correct : P2120282338162610640.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288664, Nat.add_sub_cancel, A288664.P2120282338162610640.a, A288664.P1303306221405636160.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288664

/-! ## A288664.P16655968706810099175

`A059222(n+1)+2*a(n-2)` with `a(0)=1, a(1)=1, a(2)=4`
-/

namespace A288664.P16655968706810099175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4] fun n a =>
  A059222 (n + 1) + 2 * a (n - 2)

end

end A288664.P16655968706810099175

namespace A288664

/-- `A059222(n+1)+2*a(n-2)` -/
def P16655968706810099175.Spec : Prop :=
  ∀ n, P16655968706810099175.a n = A288664 n

end A288664

/-! ## A288664.P7941193874004789563

`and(A282418(n), A288828(n))`
-/

namespace A288664.P7941193874004789563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A282418 n) (A288828 n)

end

end A288664.P7941193874004789563

namespace A288664

/-- `and(A282418(n), A288828(n))` -/
def P7941193874004789563.Spec : Prop :=
  ∀ n, P7941193874004789563.a n = A288664 n

end A288664

/-! ## A288664.P13757634690257897261

`and(A282418(n), A289881(n))`
-/

namespace A288664.P13757634690257897261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A282418 n) (A289881 n)

end

end A288664.P13757634690257897261

namespace A288664

/-- `and(A282418(n), A289881(n))` -/
def P13757634690257897261.Spec : Prop :=
  ∀ n, P13757634690257897261.a n = A288664 n

end A288664

/-! ## A288664.P6009293779827720541

`and(A282418(n), A290230(n))`
-/

namespace A288664.P6009293779827720541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A282418 n) (A290230 n)

end

end A288664.P6009293779827720541

namespace A288664

/-- `and(A282418(n), A290230(n))` -/
def P6009293779827720541.Spec : Prop :=
  ∀ n, P6009293779827720541.a n = A288664 n

end A288664

/-! ## A288664.P14901592600716655658

`and(A282418(n), A290296(n))`
-/

namespace A288664.P14901592600716655658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A282418 n) (A290296 n)

end

end A288664.P14901592600716655658

namespace A288664

/-- `and(A282418(n), A290296(n))` -/
def P14901592600716655658.Spec : Prop :=
  ∀ n, P14901592600716655658.a n = A288664 n

end A288664

/-! ## A288664.P11225947473713437504

`xor(A131572(n), A278756(n))`
-/

namespace A288664.P11225947473713437504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A131572 n) (A278756 n)

end

end A288664.P11225947473713437504

namespace A288664

/-- `xor(A131572(n), A278756(n))` -/
def P11225947473713437504.Spec : Prop :=
  ∀ n, P11225947473713437504.a n = A288664 n

end A288664

/-! ## A288664.P7989047658506560650

`(A000225(n)-a(n-1))*A000034(n+1)` with `a(0)=1, a(1)=1`
-/

namespace A288664.P7989047658506560650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (A000225 n - a (n - 1)) * A000034 (n + 1)

end

end A288664.P7989047658506560650

namespace A288664

/-- `(A000225(n)-a(n-1))*A000034(n+1)` -/
def P7989047658506560650.Spec : Prop :=
  ∀ n, P7989047658506560650.a n = A288664 n

end A288664

/-!
# A288665: 0-limiting word of the mapping 00->0110, 10->000, starting with 00.

The programs for A288665, there is no canonical definition to state claims against.
-/

/-! ## A288665.P8027968979563310523

`Δ[fp[A288667(n+1)]]`
-/

namespace A288665.P8027968979563310523
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288667 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288665.P8027968979563310523

/-! ## A288665.P6930077256145085933

`char[A288667(1+n)-1]`
-/

namespace A288665.P6930077256145085933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288667 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288665.P6930077256145085933

/-! ## A288665.P15508613938886633467

`char[comp[A288666(1+n)-1]]`
-/

namespace A288665.P15508613938886633467
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288666 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288665.P15508613938886633467

/-! ## A288665.P9416969528222368850

`1-char[A288666(n+1)-1]`
-/

namespace A288665.P9416969528222368850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288666 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288665.P9416969528222368850

/-! ## A288665.P7640738704609467553

`char[A023443(A288667(1+n))]`
-/

namespace A288665.P7640738704609467553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A288667 (1 + n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288665.P7640738704609467553

/-! ## A288665.P3561455863566688140

`char[A023443(comp[A288666(n+1)])]`
-/

namespace A288665.P3561455863566688140
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288666 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288665.P3561455863566688140

/-!
# A288666: Positions of 0 in A288665; complement of A288667.

The programs for A288666, there is no canonical definition to state claims against.
-/

/-! ## A288666.P1641000200683903457

`comp[A288667(1+n)-1]+1`
-/

namespace A288666.P1641000200683903457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288667 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288666.P1641000200683903457

/-! ## A288666.P11351034235282128144

`eq[0, A288665(1+n)]+1`
-/

namespace A288666.P11351034235282128144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288665 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288666.P11351034235282128144

/-! ## A288666.P16587113817107917265

`eq[C(n, 2*n), A288665(A028310(n))]`
-/

namespace A288666.P16587113817107917265
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288665 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288666.P16587113817107917265

/-! ## A288666.P1259883397598302378

`eq[A000038(n), A288665(A028310(n))]`
-/

namespace A288666.P1259883397598302378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288665 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288666.P1259883397598302378

/-! ## A288666.P1999466986631520795

`eq[char[A288667(n+1)], A000007(n)]`
-/

namespace A288666.P1999466986631520795
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288667 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288666.P1999466986631520795

/-! ## A288666.P10524423577761340565

`eq[char[A288667(n+1)], A000038(n)]`
-/

namespace A288666.P10524423577761340565
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288667 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288666.P10524423577761340565

/-! ## A288666.P2018004345833872087

`eq[A000007(n), A288665(A028310(n))]`
-/

namespace A288666.P2018004345833872087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288665 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288666.P2018004345833872087

/-! ## A288666.P11557258406005285004

`comp[lt[0, A288665(n+1)]]+1`
-/

namespace A288666.P11557258406005285004
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288665 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A288666.P11557258406005285004

/-! ## A288666.P9767850302749123903

`record[A007318(A288665(n+1)+A034856(n+1))]`
-/

namespace A288666.P9767850302749123903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A288665 (n + 1) + A034856 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288666.P9767850302749123903

/-!
# A288667: Positions of 1 in A288665; complement of A288666.

The programs for A288667, there is no canonical definition to state claims against.
-/

/-! ## A288667.P14988943121361467220

`comp[A288666(1+n)-1]+1`
-/

namespace A288667.P14988943121361467220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288666 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288667.P14988943121361467220

/-! ## A288667.P8228377531743901231

`lt[0, A288665(1+n)]+1`
-/

namespace A288667.P8228377531743901231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288665 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A288667.P8228377531743901231

/-! ## A288667.P15050741966280180189

`eq[1, A288665(n+1)]+1`
-/

namespace A288667.P15050741966280180189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288665 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288667.P15050741966280180189

/-! ## A288667.P1328811930052686194

`record[(n+6)*A288665(n+6)]`
-/

namespace A288667.P1328811930052686194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 6 : ℤ) * A288665 (n + 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288667.P1328811930052686194

/-! ## A288667.P18268423804853997942

`eq[1, A288665(A028310(n))]`
-/

namespace A288667.P18268423804853997942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288665 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288667.P18268423804853997942

/-! ## A288667.P4278512365379159672

`filter[A344180(n), A288665(#)]`
-/

namespace A288667.P4278512365379159672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288665 (f1 j).toNat = 1) n)

end

end A288667.P4278512365379159672

/-! ## A288667.P16134556638620783415

`eq[1, A288665(A000007(n)+n)]`
-/

namespace A288667.P16134556638620783415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288665 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288667.P16134556638620783415

/-! ## A288667.P633240746477721699

`eq[1, A288665(A000038(n)+n)]`
-/

namespace A288667.P633240746477721699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288665 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288667.P633240746477721699

/-! ## A288667.P2770482190038515061

`filter[A092942(n+1), A288665(#)]`
-/

namespace A288667.P2770482190038515061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288665 (f1 j).toNat = 1) n)

end

end A288667.P2770482190038515061

/-! ## A288667.P16660816788449048756

`filter[A079947(n+1), A288665(#)]`
-/

namespace A288667.P16660816788449048756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079947 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288665 (f1 j).toNat = 1) n)

end

end A288667.P16660816788449048756

/-! ## A288667.P8198649090593484718

`filter[A019303(n), A288665(#)]`
-/

namespace A288667.P8198649090593484718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288665 (f1 j).toNat = 1) n)

end

end A288667.P8198649090593484718

/-! ## A288667.P34418789730972929

`filter[A152271(n), A288665(#)]`
-/

namespace A288667.P34418789730972929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288665 (f1 j).toNat = 1) n)

end

end A288667.P34418789730972929

/-! ## A288667.P8332501002882956822

`filter[A158416(n), A288665(#)]`
-/

namespace A288667.P8332501002882956822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288665 (f1 j).toNat = 1) n)

end

end A288667.P8332501002882956822

/-! ## A288667.P5571827155739064580

`filter[A282738(n), A288665(#)]`
-/

namespace A288667.P5571827155739064580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288665 (f1 j).toNat = 1) n)

end

end A288667.P5571827155739064580

/-! ## A288667.P17943734169267199243

`eq[1, A288665(A123108(2*n))]`
-/

namespace A288667.P17943734169267199243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288665 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288667.P17943734169267199243

/-! ## A288667.P15442783599314837660

`filter[A038459(n+1), A288665(#)]`
-/

namespace A288667.P15442783599314837660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288665 (f1 j).toNat = 1) n)

end

end A288667.P15442783599314837660

/-! ## A288667.P4541455703081230760

`filter[A133622(n+1), A288665(#)]`
-/

namespace A288667.P4541455703081230760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288665 (f1 j).toNat = 1) n)

end

end A288667.P4541455703081230760

/-! ## A288667.P6049593045028873567

`filter[A179820(n+1), A288665(#)]`
-/

namespace A288667.P6049593045028873567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179820 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288665 (f1 j).toNat = 1) n)

end

end A288667.P6049593045028873567

/-! ## A288667.P13458875180582257130

`filter[A174571(n+1), A288665(#)]`
-/

namespace A288667.P13458875180582257130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288665 (f1 j).toNat = 1) n)

end

end A288667.P13458875180582257130

/-! ## A288667.P2188877251826314028

`filter[A100727(n), A288665(#)]`
-/

namespace A288667.P2188877251826314028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100727 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288665 (f1 j).toNat = 1) n)

end

end A288667.P2188877251826314028

/-!
# A288668: a(n) = a(n-2) + 2*a(n-3) for n >= 3, where a(0) = 2, a(2) = 4, a(3) = 5.

The programs for A288668, the canonical program `A288668.P16825343268764099599` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288668 has offset 0).

The definition of A288668 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-2)+2*a(n-3)` (program `A288668.P16825343268764099599`, by `A288668.P16825343268764099599.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288668.P17709252692422938360

`ogf((2+4x+3x^2)/(1-x^2-2x^3))`
-/

namespace A288668.P17709252692422938360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 4, 3] [1, 0, -1, -2] n

end

end A288668.P17709252692422938360

namespace A288668

/-- `ogf((2+4x+3x^2)/(1-x^2-2x^3))` -/
def P17709252692422938360.Spec : Prop :=
  ∀ n, P17709252692422938360.a n = A288668 n

/-- Found by the tactic `generating_function`. -/
theorem P17709252692422938360.correct : P17709252692422938360.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288668, Nat.add_sub_cancel, A288668.P17709252692422938360.a, A288668.P16825343268764099599.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288668

/-! ## A288668.P16825343268764099599

`a(n-2)+2*a(n-3)` with `a(0)=2, a(1)=4, a(2)=5`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288668

/-- `a(n-2)+2*a(n-3)` -/
def P16825343268764099599.Spec : Prop :=
  ∀ n, (P16825343268764099599.a n : ℤ) = A288668 n

theorem P16825343268764099599.correct : P16825343268764099599.Spec := by
  intro n
  simp only [A288668]

end A288668

/-! ## A288668.P15839582412559057042

`a(n-2)+a(n-3)+a(n-3)` with `a(0)=2, a(1)=4, a(2)=5`
-/

namespace A288668.P15839582412559057042
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4, 5] fun n a =>
  a (n - 2) + a (n - 3) + a (n - 3)

end

end A288668.P15839582412559057042

namespace A288668

/-- `a(n-2)+a(n-3)+a(n-3)` -/
def P15839582412559057042.Spec : Prop :=
  ∀ n, (P15839582412559057042.a n : ℤ) = A288668 n

/-- Found by the tactic `unfold_ring`. -/
theorem P15839582412559057042.correct : P15839582412559057042.Spec := by
  intro n
  simp only [A288668, Nat.add_sub_cancel, A288668.P15839582412559057042.a, A288668.P16825343268764099599.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A288668

/-! ## A288668.P3501474471838791849

`3*a(n-3)-(a(n-3)-a(n-2))` with `a(0)=2, a(1)=4, a(2)=5`
-/

namespace A288668.P3501474471838791849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 5] fun n a =>
  3 * a (n - 3) - (a (n - 3) - a (n - 2))

end

end A288668.P3501474471838791849

namespace A288668

/-- `3*a(n-3)-(a(n-3)-a(n-2))` -/
def P3501474471838791849.Spec : Prop :=
  ∀ n, P3501474471838791849.a n = A288668 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3501474471838791849.correct : P3501474471838791849.Spec := by
  sequence_tactic Tactics.keepers_merged [A288668] [A288668.P3501474471838791849.a, A288668.P16825343268764099599.a] []

end A288668

/-! ## A288668.P2950754820309180521

`A159288(n+2)+A159284(n)`
-/

namespace A288668.P2950754820309180521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159288 (n + 2) + A159284 n

end

end A288668.P2950754820309180521

namespace A288668

/-- `A159288(n+2)+A159284(n)` -/
def P2950754820309180521.Spec : Prop :=
  ∀ n, P2950754820309180521.a n = A288668 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2950754820309180521.correct : P2950754820309180521.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288668] [A288668.P2950754820309180521.a, A288668.P16825343268764099599.a] [A159284, A159284.P2807081445144999103.a, A159288, A159288.P10953740065741326280.a]

end A288668

/-! ## A288668.P7427627827223252475

`A239851(n+2)-A159287(n)`
-/

namespace A288668.P7427627827223252475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239851 (n + 2) - A159287 n

end

end A288668.P7427627827223252475

namespace A288668

/-- `A239851(n+2)-A159287(n)` -/
def P7427627827223252475.Spec : Prop :=
  ∀ n, P7427627827223252475.a n = A288668 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7427627827223252475.correct : P7427627827223252475.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288668] [A288668.P7427627827223252475.a, A288668.P16825343268764099599.a] [A159287, A159287.P14179672360523166998.a, A239851, A239851.P18317621940561289716.a]

end A288668

/-! ## A288668.P3365752371749767985

`A368430(n)+2-A052947(n)`
-/

namespace A288668.P3365752371749767985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368430 n + (2 - A052947 n)

end

end A288668.P3365752371749767985

namespace A288668

/-- `A368430(n)+2-A052947(n)` -/
def P3365752371749767985.Spec : Prop :=
  ∀ n, P3365752371749767985.a n = A288668 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3365752371749767985.correct : P3365752371749767985.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288668] [A288668.P3365752371749767985.a, A288668.P16825343268764099599.a] [A052947, A052947.P463279837859997399.a, A368430, A368430.P10998706655070685880.a]

end A288668

/-! ## A288668.P7591920094220242936

`A159287(n+1)+A159288(n+1)+A159288(n)`
-/

namespace A288668.P7591920094220242936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159287 (n + 1) + (A159288 (n + 1) + A159288 n)

end

end A288668.P7591920094220242936

namespace A288668

/-- `A159287(n+1)+A159288(n+1)+A159288(n)` -/
def P7591920094220242936.Spec : Prop :=
  ∀ n, P7591920094220242936.a n = A288668 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7591920094220242936.correct : P7591920094220242936.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288668] [A288668.P7591920094220242936.a, A288668.P16825343268764099599.a] [A159287, A159287.P14179672360523166998.a, A159288, A159288.P10953740065741326280.a]

end A288668

/-! ## A288668.P16029512764062668557

`A159287(n+1)+A239851(n+1)+A159284(n)`
-/

namespace A288668.P16029512764062668557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159287 (n + 1) + (A239851 (n + 1) + A159284 n)

end

end A288668.P16029512764062668557

namespace A288668

/-- `A159287(n+1)+A239851(n+1)+A159284(n)` -/
def P16029512764062668557.Spec : Prop :=
  ∀ n, P16029512764062668557.a n = A288668 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16029512764062668557.correct : P16029512764062668557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288668] [A288668.P16029512764062668557.a, A288668.P16825343268764099599.a] [A159284, A159284.P2807081445144999103.a, A159287, A159287.P14179672360523166998.a, A239851, A239851.P18317621940561289716.a]

end A288668

/-! ## A288668.P4628872400044662317

`A052947(n+1)+A159285(n+1)-A159286(n)`
-/

namespace A288668.P4628872400044662317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052947 (n + 1) + (A159285 (n + 1) - A159286 n)

end

end A288668.P4628872400044662317

namespace A288668

/-- `A052947(n+1)+A159285(n+1)-A159286(n)` -/
def P4628872400044662317.Spec : Prop :=
  ∀ n, P4628872400044662317.a n = A288668 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4628872400044662317.correct : P4628872400044662317.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288668] [A288668.P4628872400044662317.a, A288668.P16825343268764099599.a] [A052947, A052947.P463279837859997399.a, A159285, A159285.P11372436055761556826.a, A159286, A159286.P13616221186090484577.a]

end A288668

/-!
# A288670: 1-limiting word of the mapping 00->0110, 10->000, starting with 00.

The programs for A288670, there is no canonical definition to state claims against.
-/

/-! ## A288670.P15572439002025210879

`Δ[fp[A288672(n+1)]]`
-/

namespace A288670.P15572439002025210879
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288672 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288670.P15572439002025210879

/-! ## A288670.P4941515631612748335

`char[A288672(1+n)-1]`
-/

namespace A288670.P4941515631612748335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288672 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288670.P4941515631612748335

/-! ## A288670.P17354066650998225495

`char[comp[A288671(1+n)-1]]`
-/

namespace A288670.P17354066650998225495
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288671 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288670.P17354066650998225495

/-! ## A288670.P6288483520513976108

`char[comp[A023443(A288671(1+n))]]`
-/

namespace A288670.P6288483520513976108
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A288671 (1 + n)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288670.P6288483520513976108

/-! ## A288670.P9949627360483526270

`A144599(∑[∑[n+14]])`
-/

namespace A288670.P9949627360483526270
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 14

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144599 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A288670.P9949627360483526270

/-!
# A288671: Positions of 0 in A288670; complement of A288672.

The programs for A288671, there is no canonical definition to state claims against.
-/

/-! ## A288671.P6009171174675415957

`comp[A288672(1+n)-1]+1`
-/

namespace A288671.P6009171174675415957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288672 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288671.P6009171174675415957

/-! ## A288671.P2890289242977174138

`eq[0, A288670(1+n)]+1`
-/

namespace A288671.P2890289242977174138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288670 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288671.P2890289242977174138

/-! ## A288671.P315173028719354847

`record[n+1-A288467(n+1)*A288670(n+1)]`
-/

namespace A288671.P315173028719354847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A288467 (n + 1) * A288670 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288671.P315173028719354847

/-! ## A288671.P9429253940494932440

`record[n+1-A288666(n+1)*A288670(n+1)]`
-/

namespace A288671.P9429253940494932440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A288666 (n + 1) * A288670 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288671.P9429253940494932440

/-! ## A288671.P13733409004260800371

`record[n+1-A288670(n+1)*A288674(n+1)]`
-/

namespace A288671.P13733409004260800371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A288670 (n + 1) * A288674 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288671.P13733409004260800371

/-! ## A288671.P12596320293215449186

`record[n+1-A288670(n+1)*A288675(n+1)]`
-/

namespace A288671.P12596320293215449186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A288670 (n + 1) * A288675 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288671.P12596320293215449186

/-! ## A288671.P2065821847727599615

`eq[A028310(n)-n, A288670(A028310(n))]`
-/

namespace A288671.P2065821847727599615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288670 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288671.P2065821847727599615

/-!
# A288672: Positions of 1 in A288670; complement of A288671.

The programs for A288672, there is no canonical definition to state claims against.
-/

/-! ## A288672.P14913144832329003797

`comp[A288671(1+n)-1]+1`
-/

namespace A288672.P14913144832329003797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288671 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288672.P14913144832329003797

/-! ## A288672.P7986250138544787361

`lt[0, A288670(n+1)]+1`
-/

namespace A288672.P7986250138544787361
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288670 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A288672.P7986250138544787361

/-! ## A288672.P9877941607582341955

`eq[1, A288670(1+n)]+1`
-/

namespace A288672.P9877941607582341955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288670 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288672.P9877941607582341955

/-! ## A288672.P12253105614979191644

`record[(2+n)*A288670(n+2)]`
-/

namespace A288672.P12253105614979191644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 + n : ℤ) * A288670 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288672.P12253105614979191644

/-! ## A288672.P4957253241318135021

`eq[1, A288670(A028310(n))]`
-/

namespace A288672.P4957253241318135021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288670 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288672.P4957253241318135021

/-! ## A288672.P11821247593234778021

`filter[A344180(n), A288670(#)]`
-/

namespace A288672.P11821247593234778021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288670 (f1 j).toNat = 1) n)

end

end A288672.P11821247593234778021

/-! ## A288672.P5634125302498993605

`eq[1, A288670(A000007(n)+n)]`
-/

namespace A288672.P5634125302498993605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288670 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288672.P5634125302498993605

/-! ## A288672.P12499391278967453839

`filter[A092942(n+1), A288670(#)]`
-/

namespace A288672.P12499391278967453839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288670 (f1 j).toNat = 1) n)

end

end A288672.P12499391278967453839

/-! ## A288672.P6425840611357664822

`filter[A152271(n), A288670(#)]`
-/

namespace A288672.P6425840611357664822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288670 (f1 j).toNat = 1) n)

end

end A288672.P6425840611357664822

/-! ## A288672.P3456044301043782933

`filter[A158416(n), A288670(#)]`
-/

namespace A288672.P3456044301043782933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288670 (f1 j).toNat = 1) n)

end

end A288672.P3456044301043782933

/-! ## A288672.P2182575734385789770

`filter[A133622(n+1), A288670(#)]`
-/

namespace A288672.P2182575734385789770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288670 (f1 j).toNat = 1) n)

end

end A288672.P2182575734385789770

/-! ## A288672.P4166907127786099041

`eq[1, A288670(A065033(2*n))]`
-/

namespace A288672.P4166907127786099041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288670 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288672.P4166907127786099041

/-! ## A288672.P16024843443566928492

`filter[A174571(n+1), A288670(#)]`
-/

namespace A288672.P16024843443566928492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288670 (f1 j).toNat = 1) n)

end

end A288672.P16024843443566928492

/-! ## A288672.P17837771907931943906

`filter[A332864(n+1), A288670(#)]`
-/

namespace A288672.P17837771907931943906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288670 (f1 j).toNat = 1) n)

end

end A288672.P17837771907931943906

/-!
# A288673: 2-limiting word of the mapping 00->0110, 10->000, starting with 00.

The programs for A288673, there is no canonical definition to state claims against.
-/

/-! ## A288673.P11263246857730793407

`Δ[fp[A288675(n+1)]]`
-/

namespace A288673.P11263246857730793407
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288675 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288673.P11263246857730793407

/-! ## A288673.P16580016278634079455

`char[A288675(1+n)-1]`
-/

namespace A288673.P16580016278634079455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288675 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288673.P16580016278634079455

/-! ## A288673.P959042431282880267

`char[comp[A288674(n+1)-1]]`
-/

namespace A288673.P959042431282880267
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288674 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288673.P959042431282880267

/-! ## A288673.P7267674063968558493

`char[abs(A288675(Δ[n²]-n)-1)]`
-/

namespace A288673.P7267674063968558493
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A288675 ((f2 (n + 1) : ℤ) - (f2 n : ℤ) - (n : ℤ)).toNat - 1|

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288673.P7267674063968558493

/-! ## A288673.P12636588139861173464

`A294448(Δ[comp[A288674(n+1)+n]]+2)`
-/

namespace A288673.P12636588139861173464
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288674 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294448 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 2).toNat

end

end A288673.P12636588139861173464

/-! ## A288673.P16892795894574248961

`char[A023443(comp[A288674(n+1)])]`
-/

namespace A288673.P16892795894574248961
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288674 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288673.P16892795894574248961

/-!
# A288674: Positions of 0 in A288673; complement of A288675.

The programs for A288674, there is no canonical definition to state claims against.
-/

/-! ## A288674.P8267207573861909419

`comp[A288675(n+1)-1]+1`
-/

namespace A288674.P8267207573861909419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288675 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288674.P8267207573861909419

/-! ## A288674.P610475626700762672

`eq[0, A288673(1+n)]+1`
-/

namespace A288674.P610475626700762672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288673 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288674.P610475626700762672

/-! ## A288674.P1616537045669599182

`eq[round((1/((3*n)²-1))^4), A288673(A028310(n))]`
-/

namespace A288674.P1616537045669599182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((1 / (((3 * n) ^ 2 : ℤ) - 1 : ℚ)) ^ 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288673 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288674.P1616537045669599182

/-! ## A288674.P17452408748456464996

`eq[char[A288675(n+1)], A000007(n)]`
-/

namespace A288674.P17452408748456464996
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288675 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288674.P17452408748456464996

/-! ## A288674.P4245354519241690080

`eq[char[A288675(n+1)], A000038(n)]`
-/

namespace A288674.P4245354519241690080
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288675 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288674.P4245354519241690080

/-! ## A288674.P8306135280385833224

`lt[A288673(A028310(n)), A057427(n)]`
-/

namespace A288674.P8306135280385833224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288673 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288674.P8306135280385833224

/-! ## A288674.P1093403510508697023

`eq[A000007(n), A288673(A065033(2*n))]`
-/

namespace A288674.P1093403510508697023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288673 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288674.P1093403510508697023

/-! ## A288674.P13889162453628839418

`eq[A000038(n), A288673(A065033(2*n))]`
-/

namespace A288674.P13889162453628839418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288673 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288674.P13889162453628839418

/-!
# A288675: Positions of 1 in A288673; complement of A288674.

The programs for A288675, there is no canonical definition to state claims against.
-/

/-! ## A288675.P13416544896148657338

`comp[A288674(1+n)-1]+1`
-/

namespace A288675.P13416544896148657338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288674 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288675.P13416544896148657338

/-! ## A288675.P7179214403375427286

`eq[1, A288673(1+n)]+1`
-/

namespace A288675.P7179214403375427286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288673 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288675.P7179214403375427286

/-! ## A288675.P13660072019586569234

`record[(2+n)*A288673(n+2)]`
-/

namespace A288675.P13660072019586569234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 + n : ℤ) * A288673 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288675.P13660072019586569234

/-! ## A288675.P4688123704924250408

`lt[1, 2*n*A288673(n+1)]+1`
-/

namespace A288675.P4688123704924250408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * A288673 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A288675.P4688123704924250408

/-! ## A288675.P17966269958321400280

`eq[1, A288673(A028310(n))]`
-/

namespace A288675.P17966269958321400280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288673 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288675.P17966269958321400280

/-! ## A288675.P10116237441258227898

`filter[A344180(n), A288673(#)]`
-/

namespace A288675.P10116237441258227898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288673 (f1 j).toNat = 1) n)

end

end A288675.P10116237441258227898

/-! ## A288675.P4404165670274125311

`filter[A132999(n+1), A288673(#)]`
-/

namespace A288675.P4404165670274125311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288673 (f1 j).toNat = 1) n)

end

end A288675.P4404165670274125311

/-! ## A288675.P593843655949603932

`eq[1, A288673(A000007(n)+n)]`
-/

namespace A288675.P593843655949603932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288673 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288675.P593843655949603932

/-! ## A288675.P11405873902667774340

`lt[1, A288673(A028310(n))+A057427(n)]`
-/

namespace A288675.P11405873902667774340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288673 (A028310 n).toNat + A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A288675.P11405873902667774340

/-! ## A288675.P11761378004154527246

`filter[A092942(n+1), A288673(#)]`
-/

namespace A288675.P11761378004154527246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288673 (f1 j).toNat = 1) n)

end

end A288675.P11761378004154527246

/-! ## A288675.P4244668655212158433

`filter[A282738(n), A288673(#)]`
-/

namespace A288675.P4244668655212158433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288673 (f1 j).toNat = 1) n)

end

end A288675.P4244668655212158433

/-! ## A288675.P10999252740978076500

`filter[A133622(n+1), A288673(#)]`
-/

namespace A288675.P10999252740978076500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288673 (f1 j).toNat = 1) n)

end

end A288675.P10999252740978076500

/-! ## A288675.P1863605860257843977

`filter[A152271(n), A288673(#)]`
-/

namespace A288675.P1863605860257843977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288673 (f1 j).toNat = 1) n)

end

end A288675.P1863605860257843977

/-! ## A288675.P9072904470622804353

`filter[A158416(n), A288673(#)]`
-/

namespace A288675.P9072904470622804353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288673 (f1 j).toNat = 1) n)

end

end A288675.P9072904470622804353

/-! ## A288675.P9275443913746865035

`eq[1, A288673(A065033(2*n))]`
-/

namespace A288675.P9275443913746865035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288673 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288675.P9275443913746865035

/-! ## A288675.P1280959417504457182

`filter[A038459(n+1), A288673(#)]`
-/

namespace A288675.P1280959417504457182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288673 (f1 j).toNat = 1) n)

end

end A288675.P1280959417504457182

/-! ## A288675.P8311319382021875597

`filter[A174571(n+1), A288673(#)]`
-/

namespace A288675.P8311319382021875597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288673 (f1 j).toNat = 1) n)

end

end A288675.P8311319382021875597

/-! ## A288675.P12862392497259554290

`filter[A065681(n+1), A288673(#)]`
-/

namespace A288675.P12862392497259554290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288673 (f1 j).toNat = 1) n)

end

end A288675.P12862392497259554290

/-! ## A288675.P5847841306912744685

`filter[A065682(n+2), A288673(#)]`
-/

namespace A288675.P5847841306912744685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065682 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288673 (f1 j).toNat = 1) n)

end

end A288675.P5847841306912744685

/-! ## A288675.P9739845338619835446

`filter[A332864(n+1), A288673(#)]`
-/

namespace A288675.P9739845338619835446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288673 (f1 j).toNat = 1) n)

end

end A288675.P9739845338619835446

/-!
# A288677: Every element of Z/nZ can be expressed as a sum of no more than a(n) squares.

The programs for A288677, there is no canonical definition to state claims against.
-/

/-! ## A288677.P12737574138031299885

`A188318(A001248(n+1))+A005361(n+2)`
-/

namespace A288677.P12737574138031299885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188318 (A001248 (n + 1)).toNat + A005361 (n + 2)

end

end A288677.P12737574138031299885

/-! ## A288677.P14269113036586153824

`A185102(A286514(n+1))+A185102(n+2)`
-/

namespace A288677.P14269113036586153824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185102 (A286514 (n + 1)).toNat + A185102 (n + 2)

end

end A288677.P14269113036586153824

/-! ## A288677.P3158057711291030089

`A304118(A341031(n+1))+A095691(n+2)`
-/

namespace A288677.P3158057711291030089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304118 (A341031 (n + 1)).toNat + A095691 (n + 2)

end

end A288677.P3158057711291030089

/-! ## A288677.P16546321287299705599

`A375428(n+2)-A057428(A011379(n))`
-/

namespace A288677.P16546321287299705599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375428 (n + 2) - A057428 (A011379 n).toNat

end

end A288677.P16546321287299705599

/-! ## A288677.P10265226278595073176

`A095691(n+2)+A005171(A007749(n+1))`
-/

namespace A288677.P10265226278595073176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095691 (n + 2) + A005171 (A007749 (n + 1)).toNat

end

end A288677.P10265226278595073176

/-!
# A288678: Number of Dyck paths of semilength n such that no positive level has fewer than two peaks.

The programs for A288678, there is no canonical definition to state claims against.
-/

/-! ## A288678.P10050542674350719605

`A287901(n)-A288387(A000124(n))`
-/

namespace A288678.P10050542674350719605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287901 n - A288387 (A000124 n).toNat

end

end A288678.P10050542674350719605

/-! ## A288678.P16343957442019916319

`A060576(n)*A288386(A133263(n))`
-/

namespace A288678.P16343957442019916319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 n * A288386 (A133263 n).toNat

end

end A288678.P16343957442019916319

/-! ## A288678.P4451923364510467374

`A288386(A133263(n))%A007054(n)`
-/

namespace A288678.P4451923364510467374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A288386 (A133263 n).toNat) (A007054 n)

end

end A288678.P4451923364510467374

/-! ## A288678.P4905282162096392952

`and(A260196(n), A288386(A133263(n)))`
-/

namespace A288678.P4905282162096392952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A260196 n) (A288386 (A133263 n).toNat)

end

end A288678.P4905282162096392952

/-! ## A288678.P17642540646001112214

`A288386(A133263(n))-A077957(A008578(n+1))`
-/

namespace A288678.P17642540646001112214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288386 (A133263 n).toNat - A077957 (A008578 (n + 1)).toNat

end

end A288678.P17642540646001112214

/-!
# A288679: Number of Dyck paths of semilength n such that no positive level has fewer than three peaks.

The programs for A288679, there is no canonical definition to state claims against.
-/

/-! ## A288679.P7080136320401768350

`A065710(A321467(n)+A147995(n))`
-/

namespace A288679.P7080136320401768350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065710 (A321467 n + A147995 n).toNat

end

end A288679.P7080136320401768350

/-!
# A288680: Number of Dyck paths of semilength n such that no positive level has fewer than four peaks.

The programs for A288680, there is no canonical definition to state claims against.
-/

/-! ## A288680.P12575067828945967350

`A239871(A239863(n+1)%A008864(n+1))`
-/

namespace A288680.P12575067828945967350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239871 (Int.tmod (A239863 (n + 1)) (A008864 (n + 1))).toNat

end

end A288680.P12575067828945967350

/-!
# A288681: Number of Dyck paths of semilength n such that no positive level has fewer than five peaks.

The programs for A288681, there is no canonical definition to state claims against.
-/

/-! ## A288681.P599912371967500486

`A319797(A035682(n+1)^n+8)`
-/

namespace A288681.P599912371967500486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319797 (A035682 (n + 1) ^ n + 8).toNat

end

end A288681.P599912371967500486

/-!
# A288687: Number of n-digit biquanimous strings using digits {0,1,2,3}.

The programs for A288687, the canonical program `A288687.P15114323429951312993` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288687 has offset 0).

The definition of A288687 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288687.P15114323429951312993

`ogf((1-9x+31x^2-48x^3+38x^4-16x^5)/(1-10x+37x^2-64x^3+52x^4-16x^5))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288687

/-- `ogf((1-9x+31x^2-48x^3+38x^4-16x^5)/(1-10x+37x^2-64x^3+52x^4-16x^5))` -/
def P15114323429951312993.Spec : Prop :=
  ∀ n, P15114323429951312993.a n = A288687 n

theorem P15114323429951312993.correct : P15114323429951312993.Spec := by
  intro n
  simp only [A288687]

end A288687

/-! ## A288687.P16613430475094977435

`A064671(round(sqrt(n²+1)))+1`
-/

namespace A288687.P16613430475094977435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064671 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat + 1

end

end A288687.P16613430475094977435

namespace A288687

/-- `A064671(round(sqrt(n²+1)))+1` -/
def P16613430475094977435.Spec : Prop :=
  ∀ n, P16613430475094977435.a n = A288687 n

end A288687

/-! ## A288687.P8053639448927944927

`A000431(n+1)+round(sqrt(n²+1))`
-/

namespace A288687.P8053639448927944927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000431 (n + 1) + SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))

end

end A288687.P8053639448927944927

namespace A288687

/-- `A000431(n+1)+round(sqrt(n²+1))` -/
def P8053639448927944927.Spec : Prop :=
  ∀ n, P8053639448927944927.a n = A288687 n

end A288687

/-! ## A288687.P14402893457171725233

`A028310(n)+A000431(n+1)`
-/

namespace A288687.P14402893457171725233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n + A000431 (n + 1)

end

end A288687.P14402893457171725233

namespace A288687

/-- `A028310(n)+A000431(n+1)` -/
def P14402893457171725233.Spec : Prop :=
  ∀ n, P14402893457171725233.a n = A288687 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14402893457171725233.correct : P14402893457171725233.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288687, Nat.add_sub_cancel, A288687.P14402893457171725233.a, A288687.P15114323429951312993.a, A000431, A000431.P11286682523906021.a, A028310, A028310.P18130301328277559831.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -9, 31, -48, 38, -16] [1, -10, 37, -64, 52, -16] [1] [1, -10, 37, -64, 52, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 0, 2] [1, -8, 20, -16] [1, -2, 1] [1, -10, 37, -64, 52, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, 1] [1, -2, 1] [1, -8, 20, -16] [1, -10, 37, -64, 52, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A288687

/-! ## A288687.P17253839946660603919

`A336103(2*n)-A049610(n+1)+n`
-/

namespace A288687.P17253839946660603919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336103 (2 * n) - A049610 (n + 1) + (n : ℤ)

end

end A288687.P17253839946660603919

namespace A288687

/-- `A336103(2*n)-A049610(n+1)+n` -/
def P17253839946660603919.Spec : Prop :=
  ∀ n, P17253839946660603919.a n = A288687 n

end A288687

/-! ## A288687.P4142520382669811381

`A336103(2*n)-A336102(2*n)+n`
-/

namespace A288687.P4142520382669811381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336103 (2 * n) - A336102 (2 * n) + (n : ℤ)

end

end A288687.P4142520382669811381

namespace A288687

/-- `A336103(2*n)-A336102(2*n)+n` -/
def P4142520382669811381.Spec : Prop :=
  ∀ n, P4142520382669811381.a n = A288687 n

end A288687

/-! ## A288687.P1123708394764686684

`A003013(n)+A002662(n)*A011782(n)`
-/

namespace A288687.P1123708394764686684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003013 n + A002662 n * A011782 n

end

end A288687.P1123708394764686684

namespace A288687

/-- `A003013(n)+A002662(n)*A011782(n)` -/
def P1123708394764686684.Spec : Prop :=
  ∀ n, P1123708394764686684.a n = A288687 n

end A288687

/-! ## A288687.P16480731701037613297

`A028310(n)+A000295(n)*A011782(n)`
-/

namespace A288687.P16480731701037613297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n + A000295 n * A011782 n

end

end A288687.P16480731701037613297

namespace A288687

/-- `A028310(n)+A000295(n)*A011782(n)` -/
def P16480731701037613297.Spec : Prop :=
  ∀ n, P16480731701037613297.a n = A288687 n

end A288687

/-! ## A288687.P1280752946330228342

`A000051(n)*A011782(n)+n-A001792(n)`
-/

namespace A288687.P1280752946330228342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n * A011782 n + ((n : ℤ) - A001792 n)

end

end A288687.P1280752946330228342

namespace A288687

/-- `A000051(n)*A011782(n)+n-A001792(n)` -/
def P1280752946330228342.Spec : Prop :=
  ∀ n, P1280752946330228342.a n = A288687 n

end A288687

/-!
# A288688: Number of n-digit biquanimous strings using digits {0,1,...,4}.

The programs for A288688, there is no canonical definition to state claims against.
-/

/-! ## A288688.P10854356700639248902

`A288638(eq[4, A025581(n)])`
-/

namespace A288688.P10854356700639248902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288638 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288688.P10854356700639248902

/-!
# A288689: Number of n-digit biquanimous strings using digits {0,1,...,5}.

The programs for A288689, there is no canonical definition to state claims against.
-/

/-! ## A288689.P2592037442737387974

`A288638(eq[5, A025581(n)])`
-/

namespace A288689.P2592037442737387974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288638 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288689.P2592037442737387974

/-!
# A288690: Number of n-digit biquanimous strings using digits {0,1,...,6}.

The programs for A288690, there is no canonical definition to state claims against.
-/

/-! ## A288690.P7013754429783438529

`A288638(eq[6, A025581(n)])`
-/

namespace A288690.P7013754429783438529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288638 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288690.P7013754429783438529

/-!
# A288691: Number of n-digit biquanimous strings using digits {0,1,...,7}.

The programs for A288691, there is no canonical definition to state claims against.
-/

/-! ## A288691.P9679241271166575833

`A288638(eq[7, A025581(n)])`
-/

namespace A288691.P9679241271166575833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288638 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288691.P9679241271166575833

/-!
# A288692: Number of n-digit biquanimous strings using digits {0,1,...,8}.

The programs for A288692, there is no canonical definition to state claims against.
-/

/-! ## A288692.P9802310242698125104

`A288638(A055998(n+7)-6)`
-/

namespace A288692.P9802310242698125104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288638 (A055998 (n + 7) - 6).toNat

end

end A288692.P9802310242698125104

/-!
# A288693: Number of n-digit biquanimous strings using digits {0,1,...,n}.

The programs for A288693, there is no canonical definition to state claims against.
-/

/-! ## A288693.P15077566565204459754

`A288638(∑[4*n])`
-/

namespace A288693.P15077566565204459754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288638 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A288693.P15077566565204459754

/-!
# A288694: Fixed point of the mapping 00->0110, 10->100, starting with 00.

The programs for A288694, the canonical program `A288694.P6105398529524728864` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288694 has offset 1).

The definition of A288694 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288694.P6105398529524728864

`Δ[fp[A288696(n+1)]]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A288694

/-- `Δ[fp[A288696(n+1)]]` -/
def P6105398529524728864.Spec : Prop :=
  ∀ n, P6105398529524728864.a n = A288694 (n + 1)

theorem P6105398529524728864.correct : P6105398529524728864.Spec := by
  intro n
  simp only [A288694, Nat.add_sub_cancel]

end A288694

/-! ## A288694.P4594741943397822516

`char[A288696(1+n)-1]`
-/

namespace A288694.P4594741943397822516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288696 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288694.P4594741943397822516

namespace A288694

/-- `char[A288696(1+n)-1]` -/
def P4594741943397822516.Spec : Prop :=
  ∀ n, (P4594741943397822516.a n : ℤ) = A288694 (n + 1)

end A288694

/-! ## A288694.P5729035842039157778

`char[comp[A288695(n+1)-1]]`
-/

namespace A288694.P5729035842039157778
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288695 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288694.P5729035842039157778

namespace A288694

/-- `char[comp[A288695(n+1)-1]]` -/
def P5729035842039157778.Spec : Prop :=
  ∀ n, (P5729035842039157778.a n : ℤ) = A288694 (n + 1)

end A288694

/-! ## A288694.P3217251549223038531

`1-char[A288695(1+n)-1]`
-/

namespace A288694.P3217251549223038531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288695 (1 + n) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288694.P3217251549223038531

namespace A288694

/-- `1-char[A288695(1+n)-1]` -/
def P3217251549223038531.Spec : Prop :=
  ∀ n, P3217251549223038531.a n = A288694 (n + 1)

end A288694

/-! ## A288694.P12736010742158146358

`abs(Δ[char[A288696(2*n+1)]])`
-/

namespace A288694.P12736010742158146358
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288696 (2 * n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) : ℤ) - (f1 n : ℤ)|

end

end A288694.P12736010742158146358

namespace A288694

/-- `abs(Δ[char[A288696(2*n+1)]])` -/
def P12736010742158146358.Spec : Prop :=
  ∀ n, P12736010742158146358.a n = A288694 (n + 1)

end A288694

/-! ## A288694.P17809924099737570985

`char[A202342(floor(n/2)+1)+n]`
-/

namespace A288694.P17809924099737570985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202342 (⌊(n : ℚ) / 2⌋ + 1).toNat + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288694.P17809924099737570985

namespace A288694

/-- `char[A202342(floor(n/2)+1)+n]` -/
def P17809924099737570985.Spec : Prop :=
  ∀ n, (P17809924099737570985.a n : ℤ) = A288694 (n + 1)

end A288694

/-! ## A288694.P1195365639626284991

`char[A023443(n)+A202342(A004526(n)+1)+1]`
-/

namespace A288694.P1195365639626284991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 n + (A202342 (A004526 n + 1).toNat + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288694.P1195365639626284991

namespace A288694

/-- `char[A023443(n)+A202342(A004526(n)+1)+1]` -/
def P1195365639626284991.Spec : Prop :=
  ∀ n, (P1195365639626284991.a n : ℤ) = A288694 (n + 1)

end A288694

/-! ## A288694.P12887602759937279739

`Δ[p?[A105083(A105083(n+1)+n)]]²`
-/

namespace A288694.P12887602759937279739
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105083 (A105083 (n + 1) + (n : ℤ)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A288694.P12887602759937279739

namespace A288694

/-- `Δ[p?[A105083(A105083(n+1)+n)]]²` -/
def P12887602759937279739.Spec : Prop :=
  ∀ n, P12887602759937279739.a n = A288694 (n + 1)

end A288694

/-! ## A288694.P9074766896706559740

`and(1, record[xor(n+1, A042968(n+1))])`
-/

namespace A288694.P9074766896706559740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A042968 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A288694.P9074766896706559740

namespace A288694

/-- `and(1, record[xor(n+1, A042968(n+1))])` -/
def P9074766896706559740.Spec : Prop :=
  ∀ n, P9074766896706559740.a n = A288694 (n + 1)

end A288694

/-!
# A288695: Positions of 0 in A288694; complement of A288696.

The programs for A288695, the canonical program `A288695.P6413797544763707689` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288695 has offset 1).

The definition of A288695 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288695.P6413797544763707689

`∑[or(1, A202340(n))]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A288695

/-- `∑[or(1, A202340(n))]` -/
def P6413797544763707689.Spec : Prop :=
  ∀ n, P6413797544763707689.a n = A288695 (n + 1)

theorem P6413797544763707689.correct : P6413797544763707689.Spec := by
  intro n
  simp only [A288695, Nat.add_sub_cancel]

end A288695

/-! ## A288695.P1166965047532831661

`comp[A288696(1+n)-1]+1`
-/

namespace A288695.P1166965047532831661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288696 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288695.P1166965047532831661

namespace A288695

/-- `comp[A288696(1+n)-1]+1` -/
def P1166965047532831661.Spec : Prop :=
  ∀ n, (P1166965047532831661.a n : ℤ) = A288695 (n + 1)

end A288695

/-! ## A288695.P9514545905738763986

`2*A136495(1+n)-(n+1)`
-/

namespace A288695.P9514545905738763986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A136495 (1 + n) - (n + 1 : ℤ)

end

end A288695.P9514545905738763986

namespace A288695

/-- `2*A136495(1+n)-(n+1)` -/
def P9514545905738763986.Spec : Prop :=
  ∀ n, P9514545905738763986.a n = A288695 (n + 1)

end A288695

/-! ## A288695.P6927998742197451507

`∑[A000032(runs[n-a(a(a(n-1)))])]` with `a(0)=0`
-/

namespace A288695.P6927998742197451507
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  (n : ℤ) - f2 (f2 (f2 (n - 1)).toNat).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288695.P6927998742197451507

namespace A288695

/-- `∑[A000032(runs[n-a(a(a(n-1)))])]` -/
def P6927998742197451507.Spec : Prop :=
  ∀ n, P6927998742197451507.a n = A288695 (n + 1)

end A288695

/-! ## A288695.P15982400624771660169

`∑[A000203(runs[n-a(a(a(n-1)))])]` with `a(0)=0`
-/

namespace A288695.P15982400624771660169
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  (n : ℤ) - f2 (f2 (f2 (n - 1)).toNat).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288695.P15982400624771660169

namespace A288695

/-- `∑[A000203(runs[n-a(a(a(n-1)))])]` -/
def P15982400624771660169.Spec : Prop :=
  ∀ n, P15982400624771660169.a n = A288695 (n + 1)

end A288695

/-! ## A288695.P6670096056415129605

`2*A005374(A005374(n))+1+n`
-/

namespace A288695.P6670096056415129605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005374 (A005374 n).toNat + 1 + (n : ℤ)

end

end A288695.P6670096056415129605

namespace A288695

/-- `2*A005374(A005374(n))+1+n` -/
def P6670096056415129605.Spec : Prop :=
  ∀ n, P6670096056415129605.a n = A288695 (n + 1)

end A288695

/-! ## A288695.P17664150671171195963

`A001478(n+1)+∑[2*A202340(n)]`
-/

namespace A288695.P17664150671171195963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A202340 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288695.P17664150671171195963

namespace A288695

/-- `A001478(n+1)+∑[2*A202340(n)]` -/
def P17664150671171195963.Spec : Prop :=
  ∀ n, P17664150671171195963.a n = A288695 (n + 1)

end A288695

/-! ## A288695.P2013511645965056903

`A136495(n+1)+A372758(n+1)-1`
-/

namespace A288695.P2013511645965056903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136495 (n + 1) + (A372758 (n + 1) - 1)

end

end A288695.P2013511645965056903

namespace A288695

/-- `A136495(n+1)+A372758(n+1)-1` -/
def P2013511645965056903.Spec : Prop :=
  ∀ n, P2013511645965056903.a n = A288695 (n + 1)

end A288695

/-! ## A288695.P13838437260901565445

`A005374(A005374(n))+∑[A202340(n)]`
-/

namespace A288695.P13838437260901565445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202340 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005374 (A005374 n).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288695.P13838437260901565445

namespace A288695

/-- `A005374(A005374(n))+∑[A202340(n)]` -/
def P13838437260901565445.Spec : Prop :=
  ∀ n, P13838437260901565445.a n = A288695 (n + 1)

end A288695

/-! ## A288695.P5130523855739900272

`A136495(n+1)+A005374(A005374(n))`
-/

namespace A288695.P5130523855739900272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136495 (n + 1) + A005374 (A005374 n).toNat

end

end A288695.P5130523855739900272

namespace A288695

/-- `A136495(n+1)+A005374(A005374(n))` -/
def P5130523855739900272.Spec : Prop :=
  ∀ n, P5130523855739900272.a n = A288695 (n + 1)

end A288695

/-! ## A288695.P3415095001967222039

`A202342(n+1)-A372759(A005374(n+1))`
-/

namespace A288695.P3415095001967222039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202342 (n + 1) - A372759 (A005374 (n + 1)).toNat

end

end A288695.P3415095001967222039

namespace A288695

/-- `A202342(n+1)-A372759(A005374(n+1))` -/
def P3415095001967222039.Spec : Prop :=
  ∀ n, P3415095001967222039.a n = A288695 (n + 1)

end A288695

/-! ## A288695.P12989465411113481754

`A064105(n+1)+A372758(n+1)-A136496(n+1)`
-/

namespace A288695.P12989465411113481754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064105 (n + 1) + (A372758 (n + 1) - A136496 (n + 1))

end

end A288695.P12989465411113481754

namespace A288695

/-- `A064105(n+1)+A372758(n+1)-A136496(n+1)` -/
def P12989465411113481754.Spec : Prop :=
  ∀ n, P12989465411113481754.a n = A288695 (n + 1)

end A288695

/-! ## A288695.P10342132205516591044

`∑[A005374(runs[A005374(n)]²)]`
-/

namespace A288695.P10342132205516591044
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005374 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005374 ((SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288695.P10342132205516591044

namespace A288695

/-- `∑[A005374(runs[A005374(n)]²)]` -/
def P10342132205516591044.Spec : Prop :=
  ∀ n, P10342132205516591044.a n = A288695 (n + 1)

end A288695

/-! ## A288695.P16676110453713925393

`∑[A005374(2*runs[A005374(n)])]`
-/

namespace A288695.P16676110453713925393
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005374 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005374 (2 * (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288695.P16676110453713925393

namespace A288695

/-- `∑[A005374(2*runs[A005374(n)])]` -/
def P16676110453713925393.Spec : Prop :=
  ∀ n, P16676110453713925393.a n = A288695 (n + 1)

end A288695

/-! ## A288695.P16148066879027334279

`lt[A288694(n+1), 1]+1`
-/

namespace A288695.P16148066879027334279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288694 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288695.P16148066879027334279

namespace A288695

/-- `lt[A288694(n+1), 1]+1` -/
def P16148066879027334279.Spec : Prop :=
  ∀ n, (P16148066879027334279.a n : ℤ) = A288695 (n + 1)

end A288695

/-! ## A288695.P10751728107735399287

`eq[A028310(n)-n, A288694(A028310(n))]`
-/

namespace A288695.P10751728107735399287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288694 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288695.P10751728107735399287

namespace A288695

/-- `eq[A028310(n)-n, A288694(A028310(n))]` -/
def P10751728107735399287.Spec : Prop :=
  ∀ n, (P10751728107735399287.a n : ℤ) = A288695 (n + 1)

end A288695

/-! ## A288695.P16995872235642136497

`A005374(A202342(n+1))+A005374(A005374(n))`
-/

namespace A288695.P16995872235642136497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005374 (A202342 (n + 1)).toNat + A005374 (A005374 n).toNat

end

end A288695.P16995872235642136497

namespace A288695

/-- `A005374(A202342(n+1))+A005374(A005374(n))` -/
def P16995872235642136497.Spec : Prop :=
  ∀ n, P16995872235642136497.a n = A288695 (n + 1)

end A288695

/-! ## A288695.P10166471714696647518

`A372759(A064105(n+1))+A372758(n+1)`
-/

namespace A288695.P10166471714696647518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372759 (A064105 (n + 1)).toNat + A372758 (n + 1)

end

end A288695.P10166471714696647518

namespace A288695

/-- `A372759(A064105(n+1))+A372758(n+1)` -/
def P10166471714696647518.Spec : Prop :=
  ∀ n, P10166471714696647518.a n = A288695 (n + 1)

end A288695

/-! ## A288695.P4010702525343155959

`A226250(n+1)+A005374(A005374(n))-n`
-/

namespace A288695.P4010702525343155959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226250 (n + 1) + (A005374 (A005374 n).toNat - (n : ℤ))

end

end A288695.P4010702525343155959

namespace A288695

/-- `A226250(n+1)+A005374(A005374(n))-n` -/
def P4010702525343155959.Spec : Prop :=
  ∀ n, P4010702525343155959.a n = A288695 (n + 1)

end A288695

/-!
# A288696: Positions of 1 in A288694; complement of A288695.

The programs for A288696, the canonical program `A288696.P14269972040630467567` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288696 has offset 1).

The definition of A288696 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288696.P6854888281196450193

`A202342(floor(n/2)+1)+n+1`
-/

namespace A288696.P6854888281196450193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202342 (⌊(n : ℚ) / 2⌋ + 1).toNat + (n + 1 : ℤ)

end

end A288696.P6854888281196450193

namespace A288696

/-- `A202342(floor(n/2)+1)+n+1` -/
def P6854888281196450193.Spec : Prop :=
  ∀ n, P6854888281196450193.a n = A288696 (n + 1)

end A288696

/-! ## A288696.P6198673987136814701

`A202342(A004526(n)+1)+1+n`
-/

namespace A288696.P6198673987136814701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202342 (A004526 n + 1).toNat + 1 + (n : ℤ)

end

end A288696.P6198673987136814701

namespace A288696

/-- `A202342(A004526(n)+1)+1+n` -/
def P6198673987136814701.Spec : Prop :=
  ∀ n, P6198673987136814701.a n = A288696 (n + 1)

end A288696

/-! ## A288696.P14269972040630467567

`A136495(A136495(∑[char[2*n]]))+1+n`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A288696

/-- `A136495(A136495(∑[char[2*n]]))+1+n` -/
def P14269972040630467567.Spec : Prop :=
  ∀ n, P14269972040630467567.a n = A288696 (n + 1)

theorem P14269972040630467567.correct : P14269972040630467567.Spec := by
  intro n
  simp only [A288696, Nat.add_sub_cancel]

end A288696

/-! ## A288696.P14166290569003329756

`comp[A288695(n+1)-1]+1`
-/

namespace A288696.P14166290569003329756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288695 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288696.P14166290569003329756

namespace A288696

/-- `comp[A288695(n+1)-1]+1` -/
def P14166290569003329756.Spec : Prop :=
  ∀ n, (P14166290569003329756.a n : ℤ) = A288696 (n + 1)

end A288696

/-! ## A288696.P470728201021670958

`eq[1, A288694(n+1)]+1`
-/

namespace A288696.P470728201021670958
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288694 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288696.P470728201021670958

namespace A288696

/-- `eq[1, A288694(n+1)]+1` -/
def P470728201021670958.Spec : Prop :=
  ∀ n, (P470728201021670958.a n : ℤ) = A288696 (n + 1)

end A288696

/-! ## A288696.P3748549730027974753

`record[(n+2)*A288694(n+2)]`
-/

namespace A288696.P3748549730027974753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A288694 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288696.P3748549730027974753

namespace A288696

/-- `record[(n+2)*A288694(n+2)]` -/
def P3748549730027974753.Spec : Prop :=
  ∀ n, P3748549730027974753.a n = A288696 (n + 1)

end A288696

/-! ## A288696.P6413587664089006242

`eq[1, A288694(A028310(n))]`
-/

namespace A288696.P6413587664089006242
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288694 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288696.P6413587664089006242

namespace A288696

/-- `eq[1, A288694(A028310(n))]` -/
def P6413587664089006242.Spec : Prop :=
  ∀ n, (P6413587664089006242.a n : ℤ) = A288696 (n + 1)

end A288696

/-! ## A288696.P11983860932416681118

`filter[A344180(n), A288694(#)]`
-/

namespace A288696.P11983860932416681118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288694 (f1 j).toNat = 1) n)

end

end A288696.P11983860932416681118

namespace A288696

/-- `filter[A344180(n), A288694(#)]` -/
def P11983860932416681118.Spec : Prop :=
  ∀ n, P11983860932416681118.a n = A288696 (n + 1)

end A288696

/-! ## A288696.P1856020783174160365

`eq[char[A288695(n+1)], A000007(n)]`
-/

namespace A288696.P1856020783174160365
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288695 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288696.P1856020783174160365

namespace A288696

/-- `eq[char[A288695(n+1)], A000007(n)]` -/
def P1856020783174160365.Spec : Prop :=
  ∀ n, (P1856020783174160365.a n : ℤ) = A288696 (n + 1)

end A288696

/-! ## A288696.P14966249493101528797

`eq[char[A288695(n+1)], A000038(n)]`
-/

namespace A288696.P14966249493101528797
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288695 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288696.P14966249493101528797

namespace A288696

/-- `eq[char[A288695(n+1)], A000038(n)]` -/
def P14966249493101528797.Spec : Prop :=
  ∀ n, (P14966249493101528797.a n : ℤ) = A288696 (n + 1)

end A288696

/-! ## A288696.P11166684246759304345

`filter[A092942(n+1), A288694(#)]`
-/

namespace A288696.P11166684246759304345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288694 (f1 j).toNat = 1) n)

end

end A288696.P11166684246759304345

namespace A288696

/-- `filter[A092942(n+1), A288694(#)]` -/
def P11166684246759304345.Spec : Prop :=
  ∀ n, P11166684246759304345.a n = A288696 (n + 1)

end A288696

/-! ## A288696.P5063876923161277566

`filter[A133622(n+1), A288694(#)]`
-/

namespace A288696.P5063876923161277566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288694 (f1 j).toNat = 1) n)

end

end A288696.P5063876923161277566

namespace A288696

/-- `filter[A133622(n+1), A288694(#)]` -/
def P5063876923161277566.Spec : Prop :=
  ∀ n, P5063876923161277566.a n = A288696 (n + 1)

end A288696

/-! ## A288696.P8582039305166955522

`filter[A152271(n), A288694(#)]`
-/

namespace A288696.P8582039305166955522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288694 (f1 j).toNat = 1) n)

end

end A288696.P8582039305166955522

namespace A288696

/-- `filter[A152271(n), A288694(#)]` -/
def P8582039305166955522.Spec : Prop :=
  ∀ n, P8582039305166955522.a n = A288696 (n + 1)

end A288696

/-! ## A288696.P4899008757543490388

`filter[A158416(n), A288694(#)]`
-/

namespace A288696.P4899008757543490388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288694 (f1 j).toNat = 1) n)

end

end A288696.P4899008757543490388

namespace A288696

/-- `filter[A158416(n), A288694(#)]` -/
def P4899008757543490388.Spec : Prop :=
  ∀ n, P4899008757543490388.a n = A288696 (n + 1)

end A288696

/-! ## A288696.P6538130749555100380

`filter[A038459(n+1), A288694(#)]`
-/

namespace A288696.P6538130749555100380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288694 (f1 j).toNat = 1) n)

end

end A288696.P6538130749555100380

namespace A288696

/-- `filter[A038459(n+1), A288694(#)]` -/
def P6538130749555100380.Spec : Prop :=
  ∀ n, P6538130749555100380.a n = A288696 (n + 1)

end A288696

/-! ## A288696.P9616996848069559874

`filter[A174571(n+1), A288694(#)]`
-/

namespace A288696.P9616996848069559874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288694 (f1 j).toNat = 1) n)

end

end A288696.P9616996848069559874

namespace A288696

/-- `filter[A174571(n+1), A288694(#)]` -/
def P9616996848069559874.Spec : Prop :=
  ∀ n, P9616996848069559874.a n = A288696 (n + 1)

end A288696

/-!
# A288697: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 494", based on the 5-celled von Neumann neighborhood.

The programs for A288697, the canonical program `A288697.P15249002444203285087` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288697 has offset 0).

The definition of A288697 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3644 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288697.P15249002444203285087

`a(n-2)` with `a(0)=1, a(1)=1, a(2)=0, a(3)=1, a(4)=10`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288697

/-- `a(n-2)` -/
def P15249002444203285087.Spec : Prop :=
  ∀ n, (P15249002444203285087.a n : ℤ) = A288697 n

theorem P15249002444203285087.correct : P15249002444203285087.Spec := by
  intro n
  simp only [A288697]

end A288697

/-!
# A288698: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 494", based on the 5-celled von Neumann neighborhood.

The programs for A288698, the canonical program `A288698.P14992563560725253655` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288698 has offset 0).

The definition of A288698 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288698.P14992563560725253655

`A288700(n)^log2(10)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288698

/-- `A288700(n)^log2(10)` -/
def P14992563560725253655.Spec : Prop :=
  ∀ n, P14992563560725253655.a n = (A288698 n : ℝ)

end A288698

/-! ## A288698.P6514616952070605185

`A267936(n)*A286507(A053438(n))`
-/

namespace A288698.P6514616952070605185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267936 n * A286507 (A053438 n).toNat

end

end A288698.P6514616952070605185

namespace A288698

/-- `A267936(n)*A286507(A053438(n))` -/
def P6514616952070605185.Spec : Prop :=
  ∀ n, P6514616952070605185.a n = A288698 n

end A288698

/-! ## A288698.P7623637447566601852

`A007088(A288700(n))`
-/

namespace A288698.P7623637447566601852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288700 n).toNat

end

end A288698.P7623637447566601852

namespace A288698

/-- `A007088(A288700(n))` -/
def P7623637447566601852.Spec : Prop :=
  ∀ n, P7623637447566601852.a n = A288698 n

end A288698

/-! ## A288698.P16801830741722478364

`A001739(A288700(n))`
-/

namespace A288698.P16801830741722478364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001739 (A288700 n).toNat

end

end A288698.P16801830741722478364

namespace A288698

/-- `A001739(A288700(n))` -/
def P16801830741722478364.Spec : Prop :=
  ∀ n, P16801830741722478364.a n = A288698 n

end A288698

/-!
# A288699: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 494", based on the 5-celled von Neumann neighborhood.

The programs for A288699, the canonical program `A288699.P6171938525442146434` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288699 has offset 0).

The definition of A288699 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3845 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288699.P6171938525442146434

`a(n-2)` with `a(0)=1, a(1)=1, a(2)=0, a(3)=1, a(4)=2`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288699

/-- `a(n-2)` -/
def P6171938525442146434.Spec : Prop :=
  ∀ n, (P6171938525442146434.a n : ℤ) = A288699 n

theorem P6171938525442146434.correct : P6171938525442146434.Spec := by
  intro n
  simp only [A288699]

end A288699

