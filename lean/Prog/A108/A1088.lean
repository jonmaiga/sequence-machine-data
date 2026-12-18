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
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C052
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
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A108800: Number of nonisomorphic systems enumerated by A102895.

The programs for A108800, there is no canonical definition to state claims against.
-/

/-! ## A108800.P1354543905078547422

`∑[A326883(n)]`
-/

namespace A108800.P1354543905078547422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326883 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108800.P1354543905078547422

/-! ## A108800.P9389644941232258222

`Δ[A326904(n)]`
-/

namespace A108800.P9389644941232258222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326904 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108800.P9389644941232258222

/-! ## A108800.P1406497243065135517

`∏{e}[2^n, A326907(#)]`
-/

namespace A108800.P1406497243065135517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A326907 (Nat.factorization (f1 n) p)

end

end A108800.P1406497243065135517

/-! ## A108800.P10339408961850406585

`A326907(n)-floor(acot(n))`
-/

namespace A108800.P10339408961850406585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326907 n - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A108800.P10339408961850406585

/-!
# A108802: Self-convolution of A040051 (parity of partition function).

The programs for A108802, there is no canonical definition to state claims against.
-/

/-! ## A108802.P8749107629234203820

`∑{#}[n, A040051(#)*A040051(n-#)]`
-/

namespace A108802.P8749107629234203820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A040051 k * A040051 (n - k)

end

end A108802.P8749107629234203820

/-! ## A108802.P5199486070236247032

`A116543(A036977(n+1)+A004526(n))`
-/

namespace A108802.P5199486070236247032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116543 (A036977 (n + 1) + A004526 n).toNat

end

end A108802.P5199486070236247032

/-! ## A108802.P2695121629242797512

`A095407(A282511(n+1)+A007532(2*(n+2)))`
-/

namespace A108802.P2695121629242797512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095407 (A282511 (n + 1) + A007532 (2 * (n + 2))).toNat

end

end A108802.P2695121629242797512

/-!
# A108803: A108802 read mod 4.

The programs for A108803, there is no canonical definition to state claims against.
-/

/-! ## A108803.P1188695374627966673

`A108802(n)%4`
-/

namespace A108803.P1188695374627966673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108802 n) 4

end

end A108803.P1188695374627966673

/-! ## A108803.P9032083143803466262

`A073252(n)%4`
-/

namespace A108803.P9032083143803466262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A073252 n) 4

end

end A108803.P9032083143803466262

/-! ## A108803.P215209000150135121

`and(3, A022597(n))`
-/

namespace A108803.P215209000150135121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (A022597 n)

end

end A108803.P215209000150135121

/-! ## A108803.P16099368694498554631

`A010873(A108802(n))`
-/

namespace A108803.P16099368694498554631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A108802 n).toNat

end

end A108803.P16099368694498554631

/-! ## A108803.P7584695399547208820

`and(A073252(n), A122553(n))`
-/

namespace A108803.P7584695399547208820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A073252 n) (A122553 n)

end

end A108803.P7584695399547208820

/-! ## A108803.P15462868217959908975

`and(A108802(n), A122553(n))`
-/

namespace A108803.P15462868217959908975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108802 n) (A122553 n)

end

end A108803.P15462868217959908975

/-! ## A108803.P10614901301899119867

`and(A073252(n), A158799(n))`
-/

namespace A108803.P10614901301899119867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A073252 n) (A158799 n)

end

end A108803.P10614901301899119867

/-! ## A108803.P13364706449962038527

`and(A073252(n), A176059(n))`
-/

namespace A108803.P13364706449962038527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A073252 n) (A176059 n)

end

end A108803.P13364706449962038527

/-! ## A108803.P6503267568978381092

`and(A108802(n), A158799(n))`
-/

namespace A108803.P6503267568978381092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108802 n) (A158799 n)

end

end A108803.P6503267568978381092

/-! ## A108803.P11553260140787239678

`and(A108802(n), A176059(n))`
-/

namespace A108803.P11553260140787239678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108802 n) (A176059 n)

end

end A108803.P11553260140787239678

/-! ## A108803.P1442366868256503174

`A000712(n)%4`
-/

namespace A108803.P1442366868256503174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000712 n) 4

end

end A108803.P1442366868256503174

/-! ## A108803.P2013455218846527036

`∑[A000990(n)]%4`
-/

namespace A108803.P2013455218846527036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000990 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 4

end

end A108803.P2013455218846527036

/-! ## A108803.P6595612826819235406

`and(3, A000712((n+n)/2))`
-/

namespace A108803.P6595612826819235406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (A000712 (SequenceMachineLib.roundAway ((n + n : ℚ) / 2)).toNat)

end

end A108803.P6595612826819235406

/-! ## A108803.P7062777542987481749

`and(A000712(n), A122553(n))`
-/

namespace A108803.P7062777542987481749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000712 n) (A122553 n)

end

end A108803.P7062777542987481749

/-! ## A108803.P5776250541313873150

`and(A000712(n), A158799(n))`
-/

namespace A108803.P5776250541313873150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000712 n) (A158799 n)

end

end A108803.P5776250541313873150

/-! ## A108803.P4071923692320175559

`and(A000712(n), A176059(n))`
-/

namespace A108803.P4071923692320175559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000712 n) (A176059 n)

end

end A108803.P4071923692320175559

/-! ## A108803.P16119007275785105957

`(A122768(n)+A000041(n))%4`
-/

namespace A108803.P16119007275785105957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A122768 n + A000041 n) 4

end

end A108803.P16119007275785105957

/-! ## A108803.P10602385407485646378

`record[A022599(n)]%4`
-/

namespace A108803.P10602385407485646378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022599 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 4

end

end A108803.P10602385407485646378

/-! ## A108803.P18035400403188831980

`A022599(2*n)%4`
-/

namespace A108803.P18035400403188831980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022599 (2 * n)) 4

end

end A108803.P18035400403188831980

/-! ## A108803.P6912248471961182159

`A112160(2*n)%4`
-/

namespace A108803.P6912248471961182159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A112160 (2 * n)) 4

end

end A108803.P6912248471961182159

/-!
# A108804: Self-convolution of A010060 (Thue-Morse sequence).

The programs for A108804, the canonical program `A108804.P5937008154897415153` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108804 has offset 0).

The definition of A108804 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108804.P5937008154897415153

`∑{#}[n, A010060(#)*A010060(n-#)]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A108804

/-- `∑{#}[n, A010060(#)*A010060(n-#)]` -/
def P5937008154897415153.Spec : Prop :=
  ∀ n, P5937008154897415153.a n = A108804 n

theorem P5937008154897415153.correct : P5937008154897415153.Spec := by
  intro n
  simp only [A108804]

end A108804

/-! ## A108804.P9756509251218211491

`xor(char[2*n], A247303(n))`
-/

namespace A108804.P9756509251218211491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) (A247303 n)

end

end A108804.P9756509251218211491

namespace A108804

/-- `xor(char[2*n], A247303(n))` -/
def P9756509251218211491.Spec : Prop :=
  ∀ n, P9756509251218211491.a n = A108804 n

end A108804

/-! ## A108804.P7821316812776214420

`A247303(n)+∑[A268676(n)-2]`
-/

namespace A108804.P7821316812776214420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268676 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247303 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108804.P7821316812776214420

namespace A108804

/-- `A247303(n)+∑[A268676(n)-2]` -/
def P7821316812776214420.Spec : Prop :=
  ∀ n, P7821316812776214420.a n = A108804 n

end A108804

/-! ## A108804.P365861547265611101

`(A029886(n)+1+n)%∑[A001285(n)]`
-/

namespace A108804.P365861547265611101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A029886 n + 1 + (n : ℤ)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108804.P365861547265611101

namespace A108804

/-- `(A029886(n)+1+n)%∑[A001285(n)]` -/
def P365861547265611101.Spec : Prop :=
  ∀ n, P365861547265611101.a n = A108804 n

end A108804

/-! ## A108804.P389513233334989447

`A115384(n)+A247303(n)-A159481(n)`
-/

namespace A108804.P389513233334989447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115384 n + (A247303 n - A159481 n)

end

end A108804.P389513233334989447

namespace A108804

/-- `A115384(n)+A247303(n)-A159481(n)` -/
def P389513233334989447.Spec : Prop :=
  ∀ n, P389513233334989447.a n = A108804 n

end A108804

/-! ## A108804.P5373209759698165174

`A247303(n)+A254379(n)-A228495(n+1)`
-/

namespace A108804.P5373209759698165174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247303 n + (A254379 n - A228495 (n + 1))

end

end A108804.P5373209759698165174

namespace A108804

/-- `A247303(n)+A254379(n)-A228495(n+1)` -/
def P5373209759698165174.Spec : Prop :=
  ∀ n, P5373209759698165174.a n = A108804 n

end A108804

/-! ## A108804.P17528481290601853244

`A254377(n+1)+A247303(n)-A254651(n)`
-/

namespace A108804.P17528481290601853244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254377 (n + 1) + (A247303 n - A254651 n)

end

end A108804.P17528481290601853244

namespace A108804

/-- `A254377(n+1)+A247303(n)-A254651(n)` -/
def P17528481290601853244.Spec : Prop :=
  ∀ n, P17528481290601853244.a n = A108804 n

end A108804

/-! ## A108804.P1509259571178182153

`A247303(2*(n+1))-A247303(n+1)`
-/

namespace A108804.P1509259571178182153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247303 (2 * (n + 1)) - A247303 (n + 1)

end

end A108804.P1509259571178182153

namespace A108804

/-- `A247303(2*(n+1))-A247303(n+1)` -/
def P1509259571178182153.Spec : Prop :=
  ∀ n, P1509259571178182153.a n = A108804 n

end A108804

/-! ## A108804.P9073189782659264428

`A247303(A004767(n))/2-A247303(n)`
-/

namespace A108804.P9073189782659264428
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A247303 (A004767 n).toNat : ℚ) / 2 - (A247303 n : ℚ)

end

end A108804.P9073189782659264428

namespace A108804

/-- `A247303(A004767(n))/2-A247303(n)` -/
def P9073189782659264428.Spec : Prop :=
  ∀ n, P9073189782659264428.a n = (A108804 n : ℚ)

end A108804

/-!
# A108805: A108804 read mod 4.

The programs for A108805, the canonical program `A108805.P18356100713041961652` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108805 has offset 0).

The definition of A108805 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108805.P18356100713041961652

`A108804(n)%4`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A108805

/-- `A108804(n)%4` -/
def P18356100713041961652.Spec : Prop :=
  ∀ n, P18356100713041961652.a n = A108805 n

theorem P18356100713041961652.correct : P18356100713041961652.Spec := by
  intro n
  simp only [A108805]

end A108805

/-! ## A108805.P1192704866530479512

`(A265223(n)/2)%4`
-/

namespace A108805.P1192704866530479512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A265223 n : ℚ) / 2)) 4

end

end A108805.P1192704866530479512

namespace A108805

/-- `(A265223(n)/2)%4` -/
def P1192704866530479512.Spec : Prop :=
  ∀ n, P1192704866530479512.a n = A108805 n

end A108805

/-! ## A108805.P14458532743210405028

`∑[A071052(n)/2]%4`
-/

namespace A108805.P14458532743210405028
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071052 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)) 4

end

end A108805.P14458532743210405028

namespace A108805

/-- `∑[A071052(n)/2]%4` -/
def P14458532743210405028.Spec : Prop :=
  ∀ n, P14458532743210405028.a n = A108805 n

end A108805

/-! ## A108805.P76737331629391043

`and(3, A108804(n-char[1]))`
-/

namespace A108805.P76737331629391043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (A108804 (n - (if ∃ j, f1 j = n then 1 else 0)))

end

end A108805.P76737331629391043

namespace A108805

/-- `and(3, A108804(n-char[1]))` -/
def P76737331629391043.Spec : Prop :=
  ∀ n, P76737331629391043.a n = A108805 n

end A108805

/-! ## A108805.P3704501850998078327

`((n+1)²-A029886(n))%4`
-/

namespace A108805.P3704501850998078327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (((n + 1) ^ 2 : ℤ) - A029886 n) 4

end

end A108805.P3704501850998078327

namespace A108805

/-- `((n+1)²-A029886(n))%4` -/
def P3704501850998078327.Spec : Prop :=
  ∀ n, P3704501850998078327.a n = A108805 n

end A108805

/-! ## A108805.P4349229591722130764

`and(3, A268721((2*n)%(n+1)))`
-/

namespace A108805.P4349229591722130764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (A268721 (2 * n % (n + 1)))

end

end A108805.P4349229591722130764

namespace A108805

/-- `and(3, A268721((2*n)%(n+1)))` -/
def P4349229591722130764.Spec : Prop :=
  ∀ n, P4349229591722130764.a n = A108805 n

end A108805

/-! ## A108805.P12250432484219216066

`A010873(A108804(n))`
-/

namespace A108805.P12250432484219216066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A108804 n).toNat

end

end A108805.P12250432484219216066

namespace A108805

/-- `A010873(A108804(n))` -/
def P12250432484219216066.Spec : Prop :=
  ∀ n, P12250432484219216066.a n = A108805 n

end A108805

/-! ## A108805.P11243703403571572109

`and(A108804(n), A113923(n))`
-/

namespace A108805.P11243703403571572109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108804 n) (A113923 n)

end

end A108805.P11243703403571572109

namespace A108805

/-- `and(A108804(n), A113923(n))` -/
def P11243703403571572109.Spec : Prop :=
  ∀ n, P11243703403571572109.a n = A108805 n

end A108805

/-! ## A108805.P9772941074621022993

`and(A108804(n), A122553(n))`
-/

namespace A108805.P9772941074621022993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108804 n) (A122553 n)

end

end A108805.P9772941074621022993

namespace A108805

/-- `and(A108804(n), A122553(n))` -/
def P9772941074621022993.Spec : Prop :=
  ∀ n, P9772941074621022993.a n = A108805 n

end A108805

/-! ## A108805.P9593321630956590907

`and(A108804(n), A158799(n))`
-/

namespace A108805.P9593321630956590907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108804 n) (A158799 n)

end

end A108805.P9593321630956590907

namespace A108805

/-- `and(A108804(n), A158799(n))` -/
def P9593321630956590907.Spec : Prop :=
  ∀ n, P9593321630956590907.a n = A108805 n

end A108805

/-! ## A108805.P6994262281238563706

`and(A108804(n), A176059(n))`
-/

namespace A108805.P6994262281238563706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108804 n) (A176059 n)

end

end A108805.P6994262281238563706

namespace A108805

/-- `and(A108804(n), A176059(n))` -/
def P6994262281238563706.Spec : Prop :=
  ∀ n, P6994262281238563706.a n = A108805 n

end A108805

/-! ## A108805.P17063626260524457414

`and(A108804(n), A164285(n))`
-/

namespace A108805.P17063626260524457414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108804 n) (A164285 n)

end

end A108805.P17063626260524457414

namespace A108805

/-- `and(A108804(n), A164285(n))` -/
def P17063626260524457414.Spec : Prop :=
  ∀ n, P17063626260524457414.a n = A108805 n

end A108805

/-! ## A108805.P11934226835759259238

`and(A108804(n), A318207(n))`
-/

namespace A108805.P11934226835759259238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108804 n) (A318207 n)

end

end A108805.P11934226835759259238

namespace A108805

/-- `and(A108804(n), A318207(n))` -/
def P11934226835759259238.Spec : Prop :=
  ∀ n, P11934226835759259238.a n = A108805 n

end A108805

/-! ## A108805.P17716245156603794914

`and(A108804(n), A339771(n))`
-/

namespace A108805.P17716245156603794914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108804 n) (A339771 n)

end

end A108805.P17716245156603794914

namespace A108805

/-- `and(A108804(n), A339771(n))` -/
def P17716245156603794914.Spec : Prop :=
  ∀ n, P17716245156603794914.a n = A108805 n

end A108805

/-! ## A108805.P835585481765491118

`and(A108804(n), A226315(n+1))`
-/

namespace A108805.P835585481765491118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108804 n) (A226315 (n + 1))

end

end A108805.P835585481765491118

namespace A108805

/-- `and(A108804(n), A226315(n+1))` -/
def P835585481765491118.Spec : Prop :=
  ∀ n, P835585481765491118.a n = A108805 n

end A108805

/-! ## A108805.P11009941911570760612

`and(A108804(n), A305880(n+1))`
-/

namespace A108805.P11009941911570760612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108804 n) (A305880 (n + 1))

end

end A108805.P11009941911570760612

namespace A108805

/-- `and(A108804(n), A305880(n+1))` -/
def P11009941911570760612.Spec : Prop :=
  ∀ n, P11009941911570760612.a n = A108805 n

end A108805

/-! ## A108805.P4218563596312112370

`and(A108804(n), A239679(n))`
-/

namespace A108805.P4218563596312112370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108804 n) (A239679 n)

end

end A108805.P4218563596312112370

namespace A108805

/-- `and(A108804(n), A239679(n))` -/
def P4218563596312112370.Spec : Prop :=
  ∀ n, P4218563596312112370.a n = A108805 n

end A108805

/-! ## A108805.P10941594027587394156

`and(A108804(n), A253208(n))`
-/

namespace A108805.P10941594027587394156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108804 n) (A253208 n)

end

end A108805.P10941594027587394156

namespace A108805

/-- `and(A108804(n), A253208(n))` -/
def P10941594027587394156.Spec : Prop :=
  ∀ n, P10941594027587394156.a n = A108805 n

end A108805

/-! ## A108805.P14484002223737454716

`and(A108804(n), A394960(n))`
-/

namespace A108805.P14484002223737454716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108804 n) (A394960 n)

end

end A108805.P14484002223737454716

namespace A108805

/-- `and(A108804(n), A394960(n))` -/
def P14484002223737454716.Spec : Prop :=
  ∀ n, P14484002223737454716.a n = A108805 n

end A108805

/-! ## A108805.P16654264457847903209

`and(A108804(n), A188161(n))`
-/

namespace A108805.P16654264457847903209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108804 n) (A188161 n)

end

end A108805.P16654264457847903209

namespace A108805

/-- `and(A108804(n), A188161(n))` -/
def P16654264457847903209.Spec : Prop :=
  ∀ n, P16654264457847903209.a n = A108805 n

end A108805

/-!
# A108806: Self-convolution of A000002 (Kolakoski sequence).

The programs for A108806, the canonical program `A108806.P6232652331350941254` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108806 has offset 1).

The definition of A108806 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108806.P6232652331350941254

`∑{#}[n, A000002(#+1)*A000002(n-#+1)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A108806

/-- `∑{#}[n, A000002(#+1)*A000002(n-#+1)]` -/
def P6232652331350941254.Spec : Prop :=
  ∀ n, P6232652331350941254.a n = A108806 (n + 1)

theorem P6232652331350941254.correct : P6232652331350941254.Spec := by
  intro n
  simp only [A108806, Nat.add_sub_cancel]

end A108806

/-!
# A108807: A108806 read mod 4.

The programs for A108807, the canonical program `A108807.P949333239563337330` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108807 has offset 1).

The definition of A108807 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108807.P949333239563337330

`A108806(1+n)%4`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A108807

/-- `A108806(1+n)%4` -/
def P949333239563337330.Spec : Prop :=
  ∀ n, P949333239563337330.a n = A108807 (n + 1)

theorem P949333239563337330.correct : P949333239563337330.Spec := by
  intro n
  simp only [A108807, Nat.add_sub_cancel]

end A108807

/-! ## A108807.P876861686255684339

`and(3, A108806(char[1]+1+n))`
-/

namespace A108807.P876861686255684339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (A108806 ((if ∃ j, f1 j = n then 1 else 0) + 1 + n))

end

end A108807.P876861686255684339

namespace A108807

/-- `and(3, A108806(char[1]+1+n))` -/
def P876861686255684339.Spec : Prop :=
  ∀ n, P876861686255684339.a n = A108807 (n + 1)

end A108807

/-! ## A108807.P16823051675693785645

`A010873(A108806(1+n))`
-/

namespace A108807.P16823051675693785645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A108806 (1 + n)).toNat

end

end A108807.P16823051675693785645

namespace A108807

/-- `A010873(A108806(1+n))` -/
def P16823051675693785645.Spec : Prop :=
  ∀ n, P16823051675693785645.a n = A108807 (n + 1)

end A108807

/-! ## A108807.P9740739244976749946

`A353490(2*A108806(n+1))`
-/

namespace A108807.P9740739244976749946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353490 (2 * A108806 (n + 1)).toNat

end

end A108807.P9740739244976749946

namespace A108807

/-- `A353490(2*A108806(n+1))` -/
def P9740739244976749946.Spec : Prop :=
  ∀ n, P9740739244976749946.a n = A108807 (n + 1)

end A108807

/-! ## A108807.P689522020716027048

`and(A108806(n+1), A122553(n))`
-/

namespace A108807.P689522020716027048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108806 (n + 1)) (A122553 n)

end

end A108807.P689522020716027048

namespace A108807

/-- `and(A108806(n+1), A122553(n))` -/
def P689522020716027048.Spec : Prop :=
  ∀ n, P689522020716027048.a n = A108807 (n + 1)

end A108807

/-! ## A108807.P16007200824429259719

`and(A108806(n+1), A156752(n))`
-/

namespace A108807.P16007200824429259719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108806 (n + 1)) (A156752 n)

end

end A108807.P16007200824429259719

namespace A108807

/-- `and(A108806(n+1), A156752(n))` -/
def P16007200824429259719.Spec : Prop :=
  ∀ n, P16007200824429259719.a n = A108807 (n + 1)

end A108807

/-! ## A108807.P8105508647489083425

`and(A108806(n+1), A158799(n))`
-/

namespace A108807.P8105508647489083425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108806 (n + 1)) (A158799 n)

end

end A108807.P8105508647489083425

namespace A108807

/-- `and(A108806(n+1), A158799(n))` -/
def P8105508647489083425.Spec : Prop :=
  ∀ n, P8105508647489083425.a n = A108807 (n + 1)

end A108807

/-! ## A108807.P12177402759780384200

`and(A108806(n+1), A176059(n))`
-/

namespace A108807.P12177402759780384200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108806 (n + 1)) (A176059 n)

end

end A108807.P12177402759780384200

namespace A108807

/-- `and(A108806(n+1), A176059(n))` -/
def P12177402759780384200.Spec : Prop :=
  ∀ n, P12177402759780384200.a n = A108807 (n + 1)

end A108807

/-! ## A108807.P1915443637908507879

`and(A108806(n+1), A188161(n))`
-/

namespace A108807.P1915443637908507879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108806 (n + 1)) (A188161 n)

end

end A108807.P1915443637908507879

namespace A108807

/-- `and(A108806(n+1), A188161(n))` -/
def P1915443637908507879.Spec : Prop :=
  ∀ n, P1915443637908507879.a n = A108807 (n + 1)

end A108807

/-! ## A108807.P3689584753566112116

`and(A108806(n+1), A191341(n+1))`
-/

namespace A108807.P3689584753566112116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108806 (n + 1)) (A191341 (n + 1))

end

end A108807.P3689584753566112116

namespace A108807

/-- `and(A108806(n+1), A191341(n+1))` -/
def P3689584753566112116.Spec : Prop :=
  ∀ n, P3689584753566112116.a n = A108807 (n + 1)

end A108807

/-! ## A108807.P17318858225551262951

`and(A108806(n+1), A127509(n+1))`
-/

namespace A108807.P17318858225551262951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108806 (n + 1)) (A127509 (n + 1))

end

end A108807.P17318858225551262951

namespace A108807

/-- `and(A108806(n+1), A127509(n+1))` -/
def P17318858225551262951.Spec : Prop :=
  ∀ n, P17318858225551262951.a n = A108807 (n + 1)

end A108807

/-!
# A108808: Number of compositions of grid graph G_{3,n} = P_3 X P_n.

The programs for A108808, the canonical program `A108808.P11566229661772431511` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108808 has offset 1).

The definition of A108808 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108808.P11566229661772431511

`ogf((4-18x+32x^2-16x^3+2x^4)/(1-23x+75x^2-91x^3-6x^4+4x^5))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108808

/-- `ogf((4-18x+32x^2-16x^3+2x^4)/(1-23x+75x^2-91x^3-6x^4+4x^5))` -/
def P11566229661772431511.Spec : Prop :=
  ∀ n, P11566229661772431511.a n = A108808 (n + 1)

theorem P11566229661772431511.correct : P11566229661772431511.Spec := by
  intro n
  simp only [A108808, Nat.add_sub_cancel]

end A108808

/-! ## A108808.P12341612536175744639

`A110476(∑[n+2]+4)`
-/

namespace A108808.P12341612536175744639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110476 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A108808.P12341612536175744639

namespace A108808

/-- `A110476(∑[n+2]+4)` -/
def P12341612536175744639.Spec : Prop :=
  ∀ n, P12341612536175744639.a n = A108808 (n + 1)

end A108808

/-!
# A108809: Numbers n such that both n+(n-1)^2 and n+(n+1)^2 are primes.

The programs for A108809, there is no canonical definition to state claims against.
-/

/-! ## A108809.P12642129467139930296

`∩[A002328(n+1)-2, A055494(n+1)]`
-/

namespace A108809.P12642129467139930296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055494 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108809.P12642129467139930296

/-! ## A108809.P3326220216586671711

`∩[A055494(n+1), A094210(n+1)]`
-/

namespace A108809.P3326220216586671711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055494 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094210 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108809.P3326220216586671711

/-! ## A108809.P4823991879522473157

`∩[A002384(n+1)+1, A094210(n+1)]`
-/

namespace A108809.P4823991879522473157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002384 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094210 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108809.P4823991879522473157

/-! ## A108809.P16630355769988886885

`∩[A045546(n+1)-1, A055494(n+1)]`
-/

namespace A108809.P16630355769988886885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045546 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055494 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108809.P16630355769988886885

/-! ## A108809.P14688716493443483029

`∩[A020725(A002384(n+1)), A045546(n+1)-1]`
-/

namespace A108809.P14688716493443483029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A002384 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045546 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108809.P14688716493443483029

/-! ## A108809.P16990553615088140924

`eq[A278247(n)+2, A278251(n)²]`
-/

namespace A108809.P16990553615088140924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278247 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278251 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108809.P16990553615088140924

/-! ## A108809.P16877292519101305236

`eq[2, A278251(n)*A289357(n+1)]`
-/

namespace A108809.P16877292519101305236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278251 n * A289357 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108809.P16877292519101305236

/-! ## A108809.P3257715997040714519

`eq[A006644(A278247(n)), A278251(n)]`
-/

namespace A108809.P3257715997040714519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006644 (A278247 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278251 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108809.P3257715997040714519

/-! ## A108809.P12479882906970294645

`eq[A038558(A289357(n+1)), A278251(n)]`
-/

namespace A108809.P12479882906970294645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038558 (A289357 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278251 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108809.P12479882906970294645

/-! ## A108809.P17381970997470727367

`record[A055494(n+1)/A289357(A089358(n+1))]`
-/

namespace A108809.P17381970997470727367
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055494 (n + 1) : ℚ) / (A289357 (A089358 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108809.P17381970997470727367

/-!
# A108810: Self-describing primes.

The programs for A108810, there is no canonical definition to state claims against.
-/

/-! ## A108810.P17102182318919931521

`∩[A109775(n+1), A109776(n+1)]`
-/

namespace A108810.P17102182318919931521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109775 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109776 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108810.P17102182318919931521

/-!
# A108811: Increasing consecutive prime pairs alternating between form 4k+3 and 4k+1.

The programs for A108811, there is no canonical definition to state claims against.
-/

/-! ## A108811.P8505998850209681289

`p?[∑[A070425(A010894(n))]]`
-/

namespace A108811.P8505998850209681289
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070425 (A010894 (n + 21)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108811.P8505998850209681289

/-! ## A108811.P9741582222055875907

`record[A006530(A000009(n)*A118678(n+1))]`
-/

namespace A108811.P9741582222055875907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000009 n * A118678 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108811.P9741582222055875907

/-! ## A108811.P7653383017861308756

`A111980(A062399(n+1))`
-/

namespace A108811.P7653383017861308756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111980 (A062399 (n + 1)).toNat

end

end A108811.P7653383017861308756

/-! ## A108811.P145626507043895879

`A098420(A043316(n+2))`
-/

namespace A108811.P145626507043895879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098420 (A043316 (n + 2)).toNat

end

end A108811.P145626507043895879

/-!
# A108812: 11^n mod 50.

The programs for A108812, the canonical program `A108812.P9615325608681273330` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108812 has offset 0).

The definition of A108812 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108812.P9615325608681273330

`1+10*n%5`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108812

/-- `1+10*n%5` -/
def P9615325608681273330.Spec : Prop :=
  ∀ n, (P9615325608681273330.a n : ℤ) = A108812 n

theorem P9615325608681273330.correct : P9615325608681273330.Spec := by
  intro n
  simp only [A108812]

end A108812

/-!
# A108814: Numbers k such that k^4 + 4 is semiprime.

The programs for A108814, there is no canonical definition to state claims against.
-/

/-! ## A108814.P3137441155566494365

`A096012(1+n)+1`
-/

namespace A108814.P3137441155566494365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096012 (1 + n) + 1

end

end A108814.P3137441155566494365

/-! ## A108814.P12514230009100226951

`1+2*A293621(n+1)`
-/

namespace A108814.P12514230009100226951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A293621 (n + 1)

end

end A108814.P12514230009100226951

/-! ## A108814.P5016152128975070097

`floor(sqrt(A217583(n+1)))`
-/

namespace A108814.P5016152128975070097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A217583 (n + 1))

end

end A108814.P5016152128975070097

/-! ## A108814.P2314419894017570421

`ceil(sqrt(A206328(n+1)))`
-/

namespace A108814.P2314419894017570421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A206328 (n + 1) : ℝ)⌉

end

end A108814.P2314419894017570421

/-! ## A108814.P246452910156926660

`∩[A089593(n+1), A090693(n+1)]`
-/

namespace A108814.P246452910156926660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090693 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108814.P246452910156926660

/-! ## A108814.P12794635587458661719

`∩[A005574(n+1)+1, A089593(n+1)]`
-/

namespace A108814.P12794635587458661719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108814.P12794635587458661719

/-! ## A108814.P11742347484661875674

`∩[A090693(n+2)-2, A090693(n+2)]`
-/

namespace A108814.P11742347484661875674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090693 (n + 2) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090693 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108814.P11742347484661875674

/-! ## A108814.P3288074707794666159

`∩[A005574(n+1)+1, ∑[A214516(n+1)]]`
-/

namespace A108814.P3288074707794666159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (n + 1) + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214516 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108814.P3288074707794666159

/-! ## A108814.P17177322547839807972

`or(1, A059009(A293621(n+1)))`
-/

namespace A108814.P17177322547839807972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A059009 (A293621 (n + 1)).toNat)

end

end A108814.P17177322547839807972

/-! ## A108814.P7265784283711004785

`A293621(A341839(∑[n+1]))+A293621(n+1)+1`
-/

namespace A108814.P7265784283711004785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293621 (A341839 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat + (A293621 (n + 1) + 1)

end

end A108814.P7265784283711004785

/-! ## A108814.P14754604870583816711

`A005408(A293621(n+1))`
-/

namespace A108814.P14754604870583816711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A293621 (n + 1)).toNat

end

end A108814.P14754604870583816711

/-! ## A108814.P16229985173082556423

`A144396(A293621(n+1)+1)-2`
-/

namespace A108814.P16229985173082556423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (A293621 (n + 1) + 1).toNat - 2

end

end A108814.P16229985173082556423

/-! ## A108814.P16792621357602217122

`A141310(2*A293621(n+1))`
-/

namespace A108814.P16792621357602217122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (2 * A293621 (n + 1)).toNat

end

end A108814.P16792621357602217122

/-!
# A108815: Indices of triangular numbers which are products of 3 primes.

The programs for A108815, there is no canonical definition to state claims against.
-/

/-! ## A108815.P5764179392724385805

`row(A075875(n+1))`
-/

namespace A108815.P5764179392724385805
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A075875 (n + 1)).toNat

end

end A108815.P5764179392724385805

/-! ## A108815.P1060433553001449347

`eq[3, A069904(n+1)]+1`
-/

namespace A108815.P1060433553001449347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069904 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A108815.P1060433553001449347

/-! ## A108815.P1861837537812409052

`eq[n, n-a(A069904(n))]` with `a(0)=2`
-/

namespace A108815.P1861837537812409052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  (n : ℤ) - f2 (A069904 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108815.P1861837537812409052

/-! ## A108815.P5308928384475944728

`eq[4-∑{e}[n, #], A001222(n+1)]`
-/

namespace A108815.P5308928384475944728
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - ((∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℤ)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f3 j) n

end

end A108815.P5308928384475944728

/-! ## A108815.P8646225761969805746

`eq[1, A069904(A028310(n))-2]`
-/

namespace A108815.P8646225761969805746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069904 (A028310 n).toNat - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108815.P8646225761969805746

/-! ## A108815.P690493462345193634

`eq[5, A001222(n+1)+A001222(A008486(n))]`
-/

namespace A108815.P690493462345193634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) + A001222 (A008486 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108815.P690493462345193634

/-! ## A108815.P3917272806324693640

`eq[3, ∑{e}[∑[n], #]]`
-/

namespace A108815.P3917272806324693640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108815.P3917272806324693640

/-! ## A108815.P10828501147306597849

`lt[xor(3, ∑{e}[∑[n], #])+1, 2]`
-/

namespace A108815.P10828501147306597849
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p) + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f4 j) n

end

end A108815.P10828501147306597849

/-! ## A108815.P16318268015715389028

`lt[A188134(∑{e}[∑[n], #]+1), 2]`
-/

namespace A108815.P16318268015715389028
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188134 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p + 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f4 j : ℤ)) n

end

end A108815.P16318268015715389028

/-! ## A108815.P42485085309407347

`eq[8, A138750(∑{e}[n²+n, #])]`
-/

namespace A108815.P42485085309407347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138750 (∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108815.P42485085309407347

/-!
# A108816: Primes of the form k*10^x + k + 1, where 0 < k < 9, x=0,1,2..

The programs for A108816, there is no canonical definition to state claims against.
-/

/-! ## A108816.P11592470035782648357

`p?[A160927(A076643(n+1))]`
-/

namespace A108816.P11592470035782648357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160927 (A076643 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108816.P11592470035782648357

/-! ## A108816.P14315012793105511110

`p?[A160927(record[A004086(n+1)])]`
-/

namespace A108816.P14315012793105511110
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160927 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108816.P14315012793105511110

/-! ## A108816.P13793787057151562165

`p?[A264600(record[A228915(n+1)])]`
-/

namespace A108816.P13793787057151562165
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228915 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264600 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108816.P13793787057151562165

/-! ## A108816.P6271307677296128546

`p?[A037124(n+1)+A007953(n+2)]`
-/

namespace A108816.P6271307677296128546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037124 (n + 1) + A007953 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108816.P6271307677296128546

/-! ## A108816.P8691738775910758024

`p?[A331472(n+2)+A037124(n+1)]`
-/

namespace A108816.P8691738775910758024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331472 (n + 2) + A037124 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108816.P8691738775910758024

/-!
# A108817: Primes of the form k*10^x + k - 1, where 0 < k < 9, x = 0,1,2,3...

The programs for A108817, there is no canonical definition to state claims against.
-/

/-! ## A108817.P254104327856439709

`p?[∑[A260894(A316939(n))]]`
-/

namespace A108817.P254104327856439709
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260894 (A316939 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108817.P254104327856439709

/-! ## A108817.P17523634462298024417

`p?[A277547(n+1)+A051885(n)]`
-/

namespace A108817.P17523634462298024417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277547 (n + 1) + A051885 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108817.P17523634462298024417

/-!
# A108825: Numbers j such that j divides the sum of the digits of j!.

The programs for A108825, there is no canonical definition to state claims against.
-/

/-! ## A108825.P4196869384367457227

`eq[n, gcd(n, A004152(n))]`
-/

namespace A108825.P4196869384367457227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A004152 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108825.P4196869384367457227

/-!
# A108827: Numbers k that divide the sum of the digits of k^k.

The programs for A108827, there is no canonical definition to state claims against.
-/

/-! ## A108827.P1230515035882532205

`record[gcd(n, A066588(n))]`
-/

namespace A108827.P1230515035882532205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A066588 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108827.P1230515035882532205

/-! ## A108827.P16820643787596290887

`eq[1, A065190(A066588(n+1)%(n+1)+1)]+1`
-/

namespace A108827.P16820643787596290887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065190 (Int.tmod (A066588 (n + 1)) (n + 1 : ℤ) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A108827.P16820643787596290887

/-!
# A108832: Primes such that the outer 2 digits are n and n-1 and all inner digits are 3, where 0 < n < 9.

The programs for A108832, there is no canonical definition to state claims against.
-/

/-! ## A108832.P3937511642617896553

`A093673(n+2)`
-/

namespace A108832.P3937511642617896553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093673 (n + 2)

end

end A108832.P3937511642617896553

/-!
# A108837: Primes of the form 5*10^k-7.

The programs for A108837, there is no canonical definition to state claims against.
-/

/-! ## A108837.P7745074774167565008

`5*10^A103002(n+1)-7`
-/

namespace A108837.P7745074774167565008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  5 * (10 : ℚ) ^ (A103002 (n + 1) : ℤ) - 7

end

end A108837.P7745074774167565008

/-!
# A108838: Triangle of Dyck paths counted by number of long interior inclines.

The programs for A108838, there is no canonical definition to state claims against.
-/

/-! ## A108838.P3510360132965334598

`A281260(A038722(n+1)+A003057(n+2))`
-/

namespace A108838.P3510360132965334598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281260 (A038722 (n + 1) + A003057 (n + 2)).toNat

end

end A108838.P3510360132965334598

/-! ## A108838.P6130809443336232885

`A119308(n)+A001263(n+1)`
-/

namespace A108838.P6130809443336232885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119308 n + A001263 (n + 1)

end

end A108838.P6130809443336232885

/-! ## A108838.P9888615881866165520

`A119308(n)+A090181(A014132(n+1))`
-/

namespace A108838.P9888615881866165520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119308 n + A090181 (A014132 (n + 1)).toNat

end

end A108838.P9888615881866165520

/-! ## A108838.P3446144823007344266

`A119308(n)+A174124(n)/A154325(n)`
-/

namespace A108838.P3446144823007344266
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A119308 n : ℚ) + (A174124 n : ℚ) / (A154325 n : ℚ)

end

end A108838.P3446144823007344266

/-! ## A108838.P11740862954829375652

`A132789(n+1)+A119308(n)-A014473(n)`
-/

namespace A108838.P11740862954829375652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132789 (n + 1) + (A119308 n - A014473 n)

end

end A108838.P11740862954829375652

/-! ## A108838.P1630499406583988710

`A119308(n)+A103371(n)/A004736(n+1)`
-/

namespace A108838.P1630499406583988710
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A119308 n : ℚ) + (A103371 n : ℚ) / (A004736 (n + 1) : ℚ)

end

end A108838.P1630499406583988710

/-! ## A108838.P755788570549941605

`A119308(n)+A132813(n)/A002260(n+1)`
-/

namespace A108838.P755788570549941605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A119308 n : ℚ) + (A132813 n : ℚ) / (A002260 (n + 1) : ℚ)

end

end A108838.P755788570549941605

/-! ## A108838.P10375475578741541815

`A119308(n)+A114656(n+1)/A130321(n)`
-/

namespace A108838.P10375475578741541815
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A119308 n : ℚ) + (A114656 (n + 1) : ℚ) / (A130321 n : ℚ)

end

end A108838.P10375475578741541815

/-! ## A108838.P11523730694489935148

`A119308(n)+gcd(A155537(n+1), A174124(n))`
-/

namespace A108838.P11523730694489935148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119308 n + (Int.gcd (A155537 (n + 1)) (A174124 n) : ℤ)

end

end A108838.P11523730694489935148

/-! ## A108838.P15045155146336023028

`A119308(n)+A132812(n+1)/A002024(n+1)`
-/

namespace A108838.P15045155146336023028
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A119308 n : ℚ) + (A132812 (n + 1) : ℚ) / (A002024 (n + 1) : ℚ)

end

end A108838.P15045155146336023028

/-! ## A108838.P17584312270375652549

`A119308(n)+sqrt(A174158(n+1))`
-/

namespace A108838.P17584312270375652549
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A119308 n : ℝ) + Real.sqrt (A174158 (n + 1) : ℝ)

end

end A108838.P17584312270375652549

/-! ## A108838.P13940147652956968809

`A119308(n)+A155497(n)/A086645(n)`
-/

namespace A108838.P13940147652956968809
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A119308 n : ℚ) + (A155497 n : ℚ) / (A086645 n : ℚ)

end

end A108838.P13940147652956968809

/-! ## A108838.P16517789637384500389

`A119308(n)+gcd(A114656(n+1), A174346(n+1))`
-/

namespace A108838.P16517789637384500389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119308 n + (Int.gcd (A114656 (n + 1)) (A174346 (n + 1)) : ℤ)

end

end A108838.P16517789637384500389

/-!
# A108839: a(1) = 1; a(n) = number of previous terms a(k) such that a(k) + n is prime.

The programs for A108839, there is no canonical definition to state claims against.
-/

/-! ## A108839.P13037449223735092818

`xor(A114898(n+1), A154272(n+1))`
-/

namespace A108839.P13037449223735092818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A114898 (n + 1)) (A154272 (n + 1))

end

end A108839.P13037449223735092818

/-! ## A108839.P10938275797734523531

`A114898(n+1)+A123541(n)-A114897(n+1)`
-/

namespace A108839.P10938275797734523531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114898 (n + 1) + (A123541 n - A114897 (n + 1))

end

end A108839.P10938275797734523531

/-! ## A108839.P10633288240449270776

`xor(A114898(1+n), A183919(A071054(n)))`
-/

namespace A108839.P10633288240449270776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A114898 (1 + n)) (A183919 (A071054 n).toNat)

end

end A108839.P10633288240449270776

/-! ## A108839.P2837197354502460938

`A114898(n+1)+A056594(A163985(n))`
-/

namespace A108839.P2837197354502460938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114898 (n + 1) + A056594 (A163985 n).toNat

end

end A108839.P2837197354502460938

/-! ## A108839.P16122875283258244708

`A114898(A230980(p?[A165754(n)]))`
-/

namespace A108839.P16122875283258244708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165754 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114898 (A230980 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat).toNat

end

end A108839.P16122875283258244708

/-! ## A108839.P13659164246157433674

`xor(A010054(A008864(n+1)), A114898(n+1))`
-/

namespace A108839.P13659164246157433674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010054 (A008864 (n + 1)).toNat) (A114898 (n + 1))

end

end A108839.P13659164246157433674

/-! ## A108839.P9381363972963880637

`A114898(n+1)+A015325(A163985(n))`
-/

namespace A108839.P9381363972963880637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114898 (n + 1) + A015325 (A163985 n).toNat

end

end A108839.P9381363972963880637

/-! ## A108839.P17516744829311759537

`A114898(n+1)-A010815(A053184(n+1))`
-/

namespace A108839.P17516744829311759537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114898 (n + 1) - A010815 (A053184 (n + 1)).toNat

end

end A108839.P17516744829311759537

/-! ## A108839.P14994453235893164816

`xor(A114898(n+1), A183919(A210419(n+1)))`
-/

namespace A108839.P14994453235893164816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A114898 (n + 1)) (A183919 (A210419 (n + 1)).toNat)

end

end A108839.P14994453235893164816

/-! ## A108839.P5211963113948016902

`xor(A000007(A067693(n)), A114898(n+1))`
-/

namespace A108839.P5211963113948016902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000007 (A067693 n).toNat) (A114898 (n + 1))

end

end A108839.P5211963113948016902

/-!
# A108840: First step in Recamán's sequence A005132 at which there are n consecutive subtraction steps in a row.

The programs for A108840, there is no canonical definition to state claims against.
-/

/-! ## A108840.P15611236312226457105

`A392407(n+1)-n`
-/

namespace A108840.P15611236312226457105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392407 (n + 1) - (n : ℤ)

end

end A108840.P15611236312226457105

/-!
# A108842: Palindromic primes in which all internal digits are 5.

The programs for A108842, there is no canonical definition to state claims against.
-/

/-! ## A108842.P11425903462844745917

`∩[A056728(n+1), A069680(n+1)]`
-/

namespace A108842.P11425903462844745917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056728 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069680 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108842.P11425903462844745917

/-! ## A108842.P10624201203239488883

`∩[A056730(n+1), A069680(n+1)]`
-/

namespace A108842.P10624201203239488883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056730 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069680 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108842.P10624201203239488883

/-! ## A108842.P1874631107145249375

`∩[A056728(n+1), A082441(n+1)]`
-/

namespace A108842.P1874631107145249375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056728 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082441 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108842.P1874631107145249375

/-!
# A108846: Palindromic primes in which all internal digits are 2.

The programs for A108846, there is no canonical definition to state claims against.
-/

/-! ## A108846.P16686823740064125674

`∩[A056728(n+1), A069677(n+1)]`
-/

namespace A108846.P16686823740064125674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056728 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069677 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108846.P16686823740064125674

/-! ## A108846.P12285935617343685280

`∩[A056730(n+1), A069677(n+1)]`
-/

namespace A108846.P12285935617343685280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056730 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069677 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108846.P12285935617343685280

/-! ## A108846.P15769570286223184343

`∩[A056728(n+1), A082438(n+1)]`
-/

namespace A108846.P15769570286223184343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056728 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082438 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108846.P15769570286223184343

/-!
# A108847: Palindromic primes in which all internal digits are 8.

The programs for A108847, there is no canonical definition to state claims against.
-/

/-! ## A108847.P11018274769232604712

`∩[A056728(n+1), A069683(n+1)]`
-/

namespace A108847.P11018274769232604712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056728 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069683 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108847.P11018274769232604712

/-! ## A108847.P1754729870878939420

`∩[A056730(n+1), A069683(n+1)]`
-/

namespace A108847.P1754729870878939420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056730 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069683 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108847.P1754729870878939420

/-!
# A108848: Palindromic primes in which all internal digits are 9.

The programs for A108848, there is no canonical definition to state claims against.
-/

/-! ## A108848.P17166560870855306331

`∩[A056728(n+1), A069684(n+1)]`
-/

namespace A108848.P17166560870855306331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056728 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069684 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108848.P17166560870855306331

/-!
# A108849: Semiprimes whose digit reversal is a nontrivial power.

The programs for A108849, there is no canonical definition to state claims against.
-/

/-! ## A108849.P1301939120742245811

`A115688(A187829(n+1)+A062153(n+1))`
-/

namespace A108849.P1301939120742245811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115688 (A187829 (n + 1) + A062153 (n + 1)).toNat

end

end A108849.P1301939120742245811

/-! ## A108849.P10322239300754044746

`∩[A115688(A083792(n+1)), A118715(n+1)]`
-/

namespace A108849.P10322239300754044746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115688 (A083792 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118715 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108849.P10322239300754044746

/-! ## A108849.P11282066375286962632

`∩[A112381(n+1), A118715(n+1)]`
-/

namespace A108849.P11282066375286962632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112381 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118715 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108849.P11282066375286962632

/-!
# A108850: Number of 1's in the binary expansion of the repunits.

The programs for A108850, there is no canonical definition to state claims against.
-/

/-! ## A108850.P7872799644988513818

`∑{digits}[A353147(n), A000120(#)]`
-/

namespace A108850.P7872799644988513818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353147 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000120 x).sum

end

end A108850.P7872799644988513818

/-! ## A108850.P11341886757710124957

`∑{digits}[A291962(n), #]`
-/

namespace A108850.P11341886757710124957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291962 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A108850.P11341886757710124957

/-!
# A108851: a(n) = 4*a(n-1) + 3*a(n-2), a(0) = 1, a(1) = 2.

The programs for A108851, the canonical program `A108851.P7866226238778174926` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108851 has offset 0).

The definition of A108851 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)+3*a(n-2)` (program `A108851.P7866226238778174926`, by `A108851.P7866226238778174926.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108851.P12810205423590809743

`ogf((1-2x)/(1-4x-3x^2))`
-/

namespace A108851.P12810205423590809743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, -4, -3] n

end

end A108851.P12810205423590809743

namespace A108851

/-- `ogf((1-2x)/(1-4x-3x^2))` -/
def P12810205423590809743.Spec : Prop :=
  ∀ n, P12810205423590809743.a n = A108851 n

/-- Found by the tactic `generating_function`. -/
theorem P12810205423590809743.correct : P12810205423590809743.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108851, Nat.add_sub_cancel, A108851.P12810205423590809743.a, A108851.P7866226238778174926.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A108851

/-! ## A108851.P7866226238778174926

`4*a(n-1)+3*a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108851

/-- `4*a(n-1)+3*a(n-2)` -/
def P7866226238778174926.Spec : Prop :=
  ∀ n, (P7866226238778174926.a n : ℤ) = A108851 n

theorem P7866226238778174926.correct : P7866226238778174926.Spec := by
  intro n
  simp only [A108851]

end A108851

/-! ## A108851.P9895722717100209614

`((2+sqrt(7))^n+(2-sqrt(7))^n)/2`
-/

namespace A108851.P9895722717100209614
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((2 + Real.sqrt (7 : ℝ)) ^ n + (2 - Real.sqrt (7 : ℝ)) ^ n) / 2

end

end A108851.P9895722717100209614

namespace A108851

/-- `((2+sqrt(7))^n+(2-sqrt(7))^n)/2` -/
def P9895722717100209614.Spec : Prop :=
  ∀ n, P9895722717100209614.a n = (A108851 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P9895722717100209614.correct : P9895722717100209614.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A108851, Nat.add_sub_cancel, A108851.P9895722717100209614.a, A108851.P7866226238778174926.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A108851, Nat.add_sub_cancel, A108851.P9895722717100209614.a, A108851.P7866226238778174926.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A108851

/-! ## A108851.P17123212662990198828

`∑{#}[n, A201730(C(n+1, 2)+#)*6^#]`
-/

namespace A108851.P17123212662990198828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A201730 (Nat.choose (n + 1) 2 + k) * (6 ^ k : ℤ)

end

end A108851.P17123212662990198828

namespace A108851

/-- `∑{#}[n, A201730(C(n+1, 2)+#)*6^#]` -/
def P17123212662990198828.Spec : Prop :=
  ∀ n, P17123212662990198828.a n = A108851 n

end A108851

/-! ## A108851.P10589713879494261597

`4*a(n-1)-(a(n-2)-4*a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A108851.P10589713879494261597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * a (n - 1) - (a (n - 2) - 4 * a (n - 2))

end

end A108851.P10589713879494261597

namespace A108851

/-- `4*a(n-1)-(a(n-2)-4*a(n-2))` -/
def P10589713879494261597.Spec : Prop :=
  ∀ n, P10589713879494261597.a n = A108851 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10589713879494261597.correct : P10589713879494261597.Spec := by
  sequence_tactic Tactics.keepers_merged [A108851] [A108851.P10589713879494261597.a, A108851.P7866226238778174926.a] []

end A108851

/-! ## A108851.P7747976119398187516

`∑{#}[n, C(n, #)*A083098(#)]`
-/

namespace A108851.P7747976119398187516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A083098 k

end

end A108851.P7747976119398187516

namespace A108851

/-- `∑{#}[n, C(n, #)*A083098(#)]` -/
def P7747976119398187516.Spec : Prop :=
  ∀ n, P7747976119398187516.a n = A108851 n

end A108851

/-! ## A108851.P6763198526375880709

`A122558(n)-A015530(n)`
-/

namespace A108851.P6763198526375880709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122558 n - A015530 n

end

end A108851.P6763198526375880709

namespace A108851

/-- `A122558(n)-A015530(n)` -/
def P6763198526375880709.Spec : Prop :=
  ∀ n, P6763198526375880709.a n = A108851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6763198526375880709.correct : P6763198526375880709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108851] [A108851.P6763198526375880709.a, A108851.P7866226238778174926.a] [A015530, A015530.P11160955813405680773.a, A122558, A122558.P17538861966145011951.a]

end A108851

/-! ## A108851.P11707123767136151277

`A086901(n+1)+A015530(n)`
-/

namespace A108851.P11707123767136151277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086901 (n + 1) + A015530 n

end

end A108851.P11707123767136151277

namespace A108851

/-- `A086901(n+1)+A015530(n)` -/
def P11707123767136151277.Spec : Prop :=
  ∀ n, P11707123767136151277.a n = A108851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11707123767136151277.correct : P11707123767136151277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108851] [A108851.P11707123767136151277.a, A108851.P7866226238778174926.a] [A015530, A015530.P11160955813405680773.a, A086901, A086901.P11386476425234754782.a]

end A108851

/-! ## A108851.P1382148086286866306

`A015530(n+1)-2*A015530(n)`
-/

namespace A108851.P1382148086286866306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015530 (n + 1) - 2 * A015530 n

end

end A108851.P1382148086286866306

namespace A108851

/-- `A015530(n+1)-2*A015530(n)` -/
def P1382148086286866306.Spec : Prop :=
  ∀ n, P1382148086286866306.a n = A108851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1382148086286866306.correct : P1382148086286866306.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108851] [A108851.P1382148086286866306.a, A108851.P7866226238778174926.a] [A015530, A015530.P11160955813405680773.a]

end A108851

/-! ## A108851.P4958959486308999829

`A015530(n+1)+A015530(n)-A106570(n)`
-/

namespace A108851.P4958959486308999829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015530 (n + 1) + A015530 n - A106570 n

end

end A108851.P4958959486308999829

namespace A108851

/-- `A015530(n+1)+A015530(n)-A106570(n)` -/
def P4958959486308999829.Spec : Prop :=
  ∀ n, P4958959486308999829.a n = A108851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4958959486308999829.correct : P4958959486308999829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108851] [A108851.P4958959486308999829.a, A108851.P7866226238778174926.a] [A015530, A015530.P11160955813405680773.a, A106570, A106570.P11024944614505999392.a]

end A108851

/-! ## A108851.P12553854785494942839

`∑{#}[n, (-1)^(n-#)*C(n, #)*A146963(#)]`
-/

namespace A108851.P12553854785494942839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A146963 k : ℚ)

end

end A108851.P12553854785494942839

namespace A108851

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A146963(#)]` -/
def P12553854785494942839.Spec : Prop :=
  ∀ n, P12553854785494942839.a n = (A108851 n : ℚ)

end A108851

/-!
# A108852: Number of Fibonacci numbers <= n.

The programs for A108852, the canonical program `A108852.P5937880573768577985` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108852 has offset 0).

The definition of A108852 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108852.P5483512356148456084

`a(round(n/ϕ))+1` with `a(0)=1, a(1)=3`
-/

namespace A108852.P5483512356148456084
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (SequenceMachineLib.roundAway ((n : ℝ) / Real.goldenRatio)).toNat + 1

end

end A108852.P5483512356148456084

namespace A108852

/-- `a(round(n/ϕ))+1` -/
def P5483512356148456084.Spec : Prop :=
  ∀ n, (P5483512356148456084.a n : ℤ) = A108852 n

end A108852

/-! ## A108852.P5937880573768577985

`fp[a(n-2)+a(n-1)]` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108852

/-- `fp[a(n-2)+a(n-1)]` -/
def P5937880573768577985.Spec : Prop :=
  ∀ n, (P5937880573768577985.a n : ℤ) = A108852 n

theorem P5937880573768577985.correct : P5937880573768577985.Spec := by
  intro n
  simp only [A108852]

end A108852

/-! ## A108852.P11067381595092029497

`∑[A104162(n)]`
-/

namespace A108852.P11067381595092029497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104162 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108852.P11067381595092029497

namespace A108852

/-- `∑[A104162(n)]` -/
def P11067381595092029497.Spec : Prop :=
  ∀ n, P11067381595092029497.a n = A108852 n

end A108852

/-! ## A108852.P10133677226097872384

`fp[A000045(n)]`
-/

namespace A108852.P10133677226097872384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A108852.P10133677226097872384

namespace A108852

/-- `fp[A000045(n)]` -/
def P10133677226097872384.Spec : Prop :=
  ∀ n, (P10133677226097872384.a n : ℤ) = A108852 n

end A108852

/-! ## A108852.P10611576552151905349

`fp[abs(A236191(n))]`
-/

namespace A108852.P10611576552151905349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A236191 n|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A108852.P10611576552151905349

namespace A108852

/-- `fp[abs(A236191(n))]` -/
def P10611576552151905349.Spec : Prop :=
  ∀ n, (P10611576552151905349.a n : ℤ) = A108852 n

end A108852

/-! ## A108852.P7251250351448310825

`fp[abs(A333378(n))]`
-/

namespace A108852.P7251250351448310825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A333378 n|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A108852.P7251250351448310825

namespace A108852

/-- `fp[abs(A333378(n))]` -/
def P7251250351448310825.Spec : Prop :=
  ∀ n, (P7251250351448310825.a n : ℤ) = A108852 n

end A108852

/-! ## A108852.P5595923393067301368

`fp[A115338(n²)]`
-/

namespace A108852.P5595923393067301368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115338 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A108852.P5595923393067301368

namespace A108852

/-- `fp[A115338(n²)]` -/
def P5595923393067301368.Spec : Prop :=
  ∀ n, (P5595923393067301368.a n : ℤ) = A108852 n

end A108852

/-! ## A108852.P10211085789048504850

`∑[C(2, A104324(n))]`
-/

namespace A108852.P10211085789048504850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A104324 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108852.P10211085789048504850

namespace A108852

/-- `∑[C(2, A104324(n))]` -/
def P10211085789048504850.Spec : Prop :=
  ∀ n, (P10211085789048504850.a n : ℤ) = A108852 n

end A108852

/-! ## A108852.P13012196955408867012

`floor(log2(A213540(n+1)))`
-/

namespace A108852.P13012196955408867012
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A213540 (n + 1)).toNat

end

end A108852.P13012196955408867012

namespace A108852

/-- `floor(log2(A213540(n+1)))` -/
def P13012196955408867012.Spec : Prop :=
  ∀ n, (P13012196955408867012.a n : ℤ) = A108852 n

end A108852

/-! ## A108852.P5791177206274252673

`∑[A010056(n)+char[1]]`
-/

namespace A108852.P5791177206274252673
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010056 n + ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108852.P5791177206274252673

namespace A108852

/-- `∑[A010056(n)+char[1]]` -/
def P5791177206274252673.Spec : Prop :=
  ∀ n, P5791177206274252673.a n = A108852 n

end A108852

/-! ## A108852.P7658676907785934267

`fp[A286912(∑[n+1])]`
-/

namespace A108852.P7658676907785934267
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286912 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A108852.P7658676907785934267

namespace A108852

/-- `fp[A286912(∑[n+1])]` -/
def P7658676907785934267.Spec : Prop :=
  ∀ n, (P7658676907785934267.a n : ℤ) = A108852 n

end A108852

/-! ## A108852.P5786242293964508168

`A348553(A130233(n))`
-/

namespace A108852.P5786242293964508168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348553 (A130233 n).toNat

end

end A108852.P5786242293964508168

namespace A108852

/-- `A348553(A130233(n))` -/
def P5786242293964508168.Spec : Prop :=
  ∀ n, P5786242293964508168.a n = A108852 n

end A108852

/-! ## A108852.P1298643913883258863

`A130245(A184584(n+1))`
-/

namespace A108852.P1298643913883258863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130245 (A184584 (n + 1)).toNat

end

end A108852.P1298643913883258863

namespace A108852

/-- `A130245(A184584(n+1))` -/
def P1298643913883258863.Spec : Prop :=
  ∀ n, P1298643913883258863.a n = A108852 n

end A108852

/-!
# A108853: Indices of prime Knuth numbers; that is, integers n such that the n-th Knuth number is prime. Indices of primes in A007448.

The programs for A108853, the canonical program `A108853.P5490182894748010106` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108853 has offset 1).

The definition of A108853 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1627 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108853.P5490182894748010106

`eq[0, A005171(A007448(n))]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A108853

/-- `eq[0, A005171(A007448(n))]` -/
def P5490182894748010106.Spec : Prop :=
  ∀ n, (P5490182894748010106.a n : ℤ) = A108853 (n + 1)

theorem P5490182894748010106.correct : P5490182894748010106.Spec := by
  intro n
  simp only [A108853, Nat.add_sub_cancel]

end A108853

/-! ## A108853.P16946230345859811886

`eq[2, A051709(2*A007448(n))]`
-/

namespace A108853.P16946230345859811886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051709 (2 * A007448 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108853.P16946230345859811886

namespace A108853

/-- `eq[2, A051709(2*A007448(n))]` -/
def P16946230345859811886.Spec : Prop :=
  ∀ n, (P16946230345859811886.a n : ℤ) = A108853 (n + 1)

end A108853

/-! ## A108853.P12163262523650132169

`eq[0, A051709(A007448(n+1))]+1`
-/

namespace A108853.P12163262523650132169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051709 (A007448 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A108853.P12163262523650132169

namespace A108853

/-- `eq[0, A051709(A007448(n+1))]+1` -/
def P12163262523650132169.Spec : Prop :=
  ∀ n, (P12163262523650132169.a n : ℤ) = A108853 (n + 1)

end A108853

/-! ## A108853.P5564289008174162438

`eq[A000007(n), A051709(A007448(n))]`
-/

namespace A108853.P5564289008174162438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051709 (A007448 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108853.P5564289008174162438

namespace A108853

/-- `eq[A000007(n), A051709(A007448(n))]` -/
def P5564289008174162438.Spec : Prop :=
  ∀ n, (P5564289008174162438.a n : ℤ) = A108853 (n + 1)

end A108853

/-! ## A108853.P9077078581288814472

`eq[A032742(A007448(n)), A057427(n)]`
-/

namespace A108853.P9077078581288814472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A007448 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108853.P9077078581288814472

namespace A108853

/-- `eq[A032742(A007448(n)), A057427(n)]` -/
def P9077078581288814472.Spec : Prop :=
  ∀ n, (P9077078581288814472.a n : ℤ) = A108853 (n + 1)

end A108853

/-! ## A108853.P8684943510290000233

`eq[A054977(n), A074206(A007448(n))]`
-/

namespace A108853.P8684943510290000233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 (A007448 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108853.P8684943510290000233

namespace A108853

/-- `eq[A054977(n), A074206(A007448(n))]` -/
def P8684943510290000233.Spec : Prop :=
  ∀ n, (P8684943510290000233.a n : ℤ) = A108853 (n + 1)

end A108853

/-! ## A108853.P3549971958974027172

`lt[A048050(A007448(n)), A316314(n+1)]`
-/

namespace A108853.P3549971958974027172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048050 (A007448 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316314 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A108853.P3549971958974027172

namespace A108853

/-- `lt[A048050(A007448(n)), A316314(n+1)]` -/
def P3549971958974027172.Spec : Prop :=
  ∀ n, (P3549971958974027172.a n : ℤ) = A108853 (n + 1)

end A108853

/-! ## A108853.P7092636749255592273

`eq[2, A179926(2*A007448(n))]`
-/

namespace A108853.P7092636749255592273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179926 (2 * A007448 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108853.P7092636749255592273

namespace A108853

/-- `eq[2, A179926(2*A007448(n))]` -/
def P7092636749255592273.Spec : Prop :=
  ∀ n, (P7092636749255592273.a n : ℤ) = A108853 (n + 1)

end A108853

/-! ## A108853.P6187311053303397887

`eq[1, A051709(A007448(n)²)]`
-/

namespace A108853.P6187311053303397887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051709 (A007448 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108853.P6187311053303397887

namespace A108853

/-- `eq[1, A051709(A007448(n)²)]` -/
def P6187311053303397887.Spec : Prop :=
  ∀ n, (P6187311053303397887.a n : ℤ) = A108853 (n + 1)

end A108853

/-!
# A108854: Numbers k such that 10*k - 127 is prime.

The programs for A108854, the canonical program `A108854.P15242187199517262810` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108854 has offset 1).

The definition of A108854 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108854.P15242187199517262810

`A108584(n+1)+3`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A108854

/-- `A108584(n+1)+3` -/
def P15242187199517262810.Spec : Prop :=
  ∀ n, P15242187199517262810.a n = A108854 (n + 1)

theorem P15242187199517262810.correct : P15242187199517262810.Spec := by
  intro n
  simp only [A108854, Nat.add_sub_cancel]

end A108854

/-! ## A108854.P1305296598520430277

`A024913(1+n)+12`
-/

namespace A108854.P1305296598520430277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024913 (1 + n) + 12

end

end A108854.P1305296598520430277

namespace A108854

/-- `A024913(1+n)+12` -/
def P1305296598520430277.Spec : Prop :=
  ∀ n, P1305296598520430277.a n = A108854 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1305296598520430277.correct : P1305296598520430277.Spec := by
  intro n
  simp only [A108854, Nat.add_sub_cancel, A108854.P1305296598520430277.a, A108854.P15242187199517262810.a, A024913, A024913.P12256429867539270568.a, A108584, A108584.P5029166946692665020.a, A024896, A024896.P16795519031503293182.f1, A024896.P16795519031503293182.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108854

/-! ## A108854.P12912464157441110194

`A102338(1+n)+13`
-/

namespace A108854.P12912464157441110194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102338 (1 + n) + 13

end

end A108854.P12912464157441110194

namespace A108854

/-- `A102338(1+n)+13` -/
def P12912464157441110194.Spec : Prop :=
  ∀ n, P12912464157441110194.a n = A108854 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12912464157441110194.correct : P12912464157441110194.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108854] [A108854.P12912464157441110194.a, A108854.P15242187199517262810.a] [A102338, A102338.P16079120537261959385.a, A108584, A108584.P5029166946692665020.a, A024913, A024913.P12256429867539270568.a, A024896, A024896.P16795519031503293182.f1, A024896.P16795519031503293182.a]

end A108854

/-! ## A108854.P10403262869537701057

`A087505(n+1)/2+13`
-/

namespace A108854.P10403262869537701057
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087505 (n + 1) : ℚ) / 2 + 13

end

end A108854.P10403262869537701057

namespace A108854

/-- `A087505(n+1)/2+13` -/
def P10403262869537701057.Spec : Prop :=
  ∀ n, P10403262869537701057.a n = (A108854 (n + 1) : ℚ)

end A108854

/-! ## A108854.P12979927230529661945

`A009005(A108584(n+1))`
-/

namespace A108854.P12979927230529661945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009005 (A108584 (n + 1)).toNat

end

end A108854.P12979927230529661945

namespace A108854

/-- `A009005(A108584(n+1))` -/
def P12979927230529661945.Spec : Prop :=
  ∀ n, P12979927230529661945.a n = A108854 (n + 1)

end A108854

/-! ## A108854.P9665412350265642738

`A000463(A024896(n+1))+12`
-/

namespace A108854.P9665412350265642738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A024896 (n + 1)).toNat + 12

end

end A108854.P9665412350265642738

namespace A108854

/-- `A000463(A024896(n+1))+12` -/
def P9665412350265642738.Spec : Prop :=
  ∀ n, P9665412350265642738.a n = A108854 (n + 1)

end A108854

/-! ## A108854.P944358035009812806

`A004525(A087505(n+1))+13`
-/

namespace A108854.P944358035009812806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A087505 (n + 1)).toNat + 13

end

end A108854.P944358035009812806

namespace A108854

/-- `A004525(A087505(n+1))+13` -/
def P944358035009812806.Spec : Prop :=
  ∀ n, P944358035009812806.a n = A108854 (n + 1)

end A108854

/-! ## A108854.P11465922233606473292

`A196081(A087505(n+1)+2)+2`
-/

namespace A108854.P11465922233606473292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196081 (A087505 (n + 1) + 2).toNat + 2

end

end A108854.P11465922233606473292

namespace A108854

/-- `A196081(A087505(n+1)+2)+2` -/
def P11465922233606473292.Spec : Prop :=
  ∀ n, P11465922233606473292.a n = A108854 (n + 1)

end A108854

/-! ## A108854.P17027450131441958921

`A008619(A024896(n+1)+24)`
-/

namespace A108854.P17027450131441958921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A024896 (n + 1) + 24).toNat

end

end A108854.P17027450131441958921

namespace A108854

/-- `A008619(A024896(n+1)+24)` -/
def P17027450131441958921.Spec : Prop :=
  ∀ n, P17027450131441958921.a n = A108854 (n + 1)

end A108854

/-! ## A108854.P18023445426245679365

`A004526(A024896(n+1)+25)`
-/

namespace A108854.P18023445426245679365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A024896 (n + 1) + 25).toNat

end

end A108854.P18023445426245679365

namespace A108854

/-- `A004526(A024896(n+1)+25)` -/
def P18023445426245679365.Spec : Prop :=
  ∀ n, P18023445426245679365.a n = A108854 (n + 1)

end A108854

/-! ## A108854.P9463455330291973222

`A076314(p?[A016885(n)])+10`
-/

namespace A108854.P9463455330291973222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076314 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat + 10

end

end A108854.P9463455330291973222

namespace A108854

/-- `A076314(p?[A016885(n)])+10` -/
def P9463455330291973222.Spec : Prop :=
  ∀ n, P9463455330291973222.a n = A108854 (n + 1)

end A108854

/-!
# A108855: Numbers n such that 10*n + 127 is prime.

The programs for A108855, the canonical program `A108855.P10922145306609028773` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108855 has offset 1).

The definition of A108855 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9998 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108855.P10922145306609028773

`A108588(n+3)-3`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A108855

/-- `A108588(n+3)-3` -/
def P10922145306609028773.Spec : Prop :=
  ∀ n, P10922145306609028773.a n = A108855 (n + 1)

theorem P10922145306609028773.correct : P10922145306609028773.Spec := by
  intro n
  simp only [A108855, Nat.add_sub_cancel]

end A108855

/-! ## A108855.P801909065548243725

`∑[A108588(n+3)%A108588(n+2)]`
-/

namespace A108855.P801909065548243725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108588 (n + 3)) (A108588 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108855.P801909065548243725

namespace A108855

/-- `∑[A108588(n+3)%A108588(n+2)]` -/
def P801909065548243725.Spec : Prop :=
  ∀ n, P801909065548243725.a n = A108855 (n + 1)

end A108855

/-! ## A108855.P14140230582552824447

`A102342(n+8)-12`
-/

namespace A108855.P14140230582552824447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102342 (n + 8) - 12

end

end A108855.P14140230582552824447

namespace A108855

/-- `A102342(n+8)-12` -/
def P14140230582552824447.Spec : Prop :=
  ∀ n, P14140230582552824447.a n = A108855 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14140230582552824447.correct : P14140230582552824447.Spec := by
  intro n
  simp only [A108855, Nat.add_sub_cancel, A108855.P14140230582552824447.a, A108855.P10922145306609028773.a, A102342, A102342.P12936931481854029338.f1, A102342.P12936931481854029338.a, A108588, A108588.P7215769571112862849.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108855

/-! ## A108855.P11697667650723190090

`eq[1, A001222(A017353(n+12))]`
-/

namespace A108855.P11697667650723190090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A017353 (n + 12)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108855.P11697667650723190090

namespace A108855

/-- `eq[1, A001222(A017353(n+12))]` -/
def P11697667650723190090.Spec : Prop :=
  ∀ n, (P11697667650723190090.a n : ℤ) = A108855 (n + 1)

end A108855

/-! ## A108855.P4906457345993637620

`record[A005843(n)/A181819(A017353(n+12))]`
-/

namespace A108855.P4906457345993637620
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005843 n : ℚ) / (A181819 (A017353 (n + 12)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108855.P4906457345993637620

namespace A108855

/-- `record[A005843(n)/A181819(A017353(n+12))]` -/
def P4906457345993637620.Spec : Prop :=
  ∀ n, P4906457345993637620.a n = (A108855 (n + 1) : ℚ)

end A108855

/-!
# A108856: Numbers k such that 10*k - 131 is prime.

The programs for A108856, the canonical program `A108856.P18347256842306304218` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108856 has offset 1).

The definition of A108856 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108856.P18347256842306304218

`A105042(1+n)+13`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108856

/-- `A105042(1+n)+13` -/
def P18347256842306304218.Spec : Prop :=
  ∀ n, P18347256842306304218.a n = A108856 (n + 1)

theorem P18347256842306304218.correct : P18347256842306304218.Spec := by
  intro n
  simp only [A108856, Nat.add_sub_cancel]

end A108856

/-! ## A108856.P3164219696813339806

`A102700(n+1)+14`
-/

namespace A108856.P3164219696813339806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102700 (n + 1) + 14

end

end A108856.P3164219696813339806

namespace A108856

/-- `A102700(n+1)+14` -/
def P3164219696813339806.Spec : Prop :=
  ∀ n, P3164219696813339806.a n = A108856 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3164219696813339806.correct : P3164219696813339806.Spec := by
  intro n
  simp only [A108856, Nat.add_sub_cancel, A108856.P3164219696813339806.a, A108856.P18347256842306304218.a, A102700, A102700.P373409811137575195.a, A105042, A105042.P10666840312701966561.f1, A105042.P10666840312701966561.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108856

/-! ## A108856.P6987088415999432964

`(A024897(1+n)+27)/2`
-/

namespace A108856.P6987088415999432964
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024897 (1 + n) + 27 : ℚ) / 2

end

end A108856.P6987088415999432964

namespace A108856

/-- `(A024897(1+n)+27)/2` -/
def P6987088415999432964.Spec : Prop :=
  ∀ n, P6987088415999432964.a n = (A108856 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6987088415999432964.correct : P6987088415999432964.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108856] [A108856.P6987088415999432964.a, A108856.P18347256842306304218.a] [A024897, A024897.P12840462309774775136.a, A105042, A105042.P10666840312701966561.f1, A105042.P10666840312701966561.a, A111230, A111230.P12790612550037976015.a]

end A108856

/-! ## A108856.P12479130999687037931

`lt[n+3, A020639(5*(2*n+1)+4)]+14`
-/

namespace A108856.P12479130999687037931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (5 * (2 * n + 1) + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 14

end

end A108856.P12479130999687037931

namespace A108856

/-- `lt[n+3, A020639(5*(2*n+1)+4)]+14` -/
def P12479130999687037931.Spec : Prop :=
  ∀ n, (P12479130999687037931.a n : ℤ) = A108856 (n + 1)

end A108856

/-! ## A108856.P10417188412595141842

`A000463(A024897(n+1))+13`
-/

namespace A108856.P10417188412595141842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A024897 (n + 1)).toNat + 13

end

end A108856.P10417188412595141842

namespace A108856

/-- `A000463(A024897(n+1))+13` -/
def P10417188412595141842.Spec : Prop :=
  ∀ n, P10417188412595141842.a n = A108856 (n + 1)

end A108856

/-! ## A108856.P8447422402804771769

`A026741(A153355(n+1))+13`
-/

namespace A108856.P8447422402804771769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A153355 (n + 1)).toNat + 13

end

end A108856.P8447422402804771769

namespace A108856

/-- `A026741(A153355(n+1))+13` -/
def P8447422402804771769.Spec : Prop :=
  ∀ n, P8447422402804771769.a n = A108856 (n + 1)

end A108856

/-! ## A108856.P12895453005364962321

`A008619(A024897(n+1)+25)`
-/

namespace A108856.P12895453005364962321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A024897 (n + 1) + 25).toNat

end

end A108856.P12895453005364962321

namespace A108856

/-- `A008619(A024897(n+1)+25)` -/
def P12895453005364962321.Spec : Prop :=
  ∀ n, P12895453005364962321.a n = A108856 (n + 1)

end A108856

/-! ## A108856.P13479657840219335352

`A001057(A024897(n+1)+26)`
-/

namespace A108856.P13479657840219335352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A024897 (n + 1) + 26).toNat

end

end A108856.P13479657840219335352

namespace A108856

/-- `A001057(A024897(n+1)+26)` -/
def P13479657840219335352.Spec : Prop :=
  ∀ n, P13479657840219335352.a n = A108856 (n + 1)

end A108856

/-! ## A108856.P9352047461994262785

`A003602(A024897(n+1)+26)`
-/

namespace A108856.P9352047461994262785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A024897 (n + 1) + 26).toNat

end

end A108856.P9352047461994262785

namespace A108856

/-- `A003602(A024897(n+1)+26)` -/
def P9352047461994262785.Spec : Prop :=
  ∀ n, P9352047461994262785.a n = A108856 (n + 1)

end A108856

/-! ## A108856.P11573926724616611696

`A001281(A024897(n+1)+27)`
-/

namespace A108856.P11573926724616611696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A024897 (n + 1) + 27).toNat

end

end A108856.P11573926724616611696

namespace A108856

/-- `A001281(A024897(n+1)+27)` -/
def P11573926724616611696.Spec : Prop :=
  ∀ n, P11573926724616611696.a n = A108856 (n + 1)

end A108856

/-! ## A108856.P13747703256853562509

`A004526(A024897(n+1)+27)`
-/

namespace A108856.P13747703256853562509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A024897 (n + 1) + 27).toNat

end

end A108856.P13747703256853562509

namespace A108856

/-- `A004526(A024897(n+1)+27)` -/
def P13747703256853562509.Spec : Prop :=
  ∀ n, P13747703256853562509.a n = A108856 (n + 1)

end A108856

/-! ## A108856.P11730207750202685271

`A004524(A024897(n+1)+28)`
-/

namespace A108856.P11730207750202685271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A024897 (n + 1) + 28).toNat

end

end A108856.P11730207750202685271

namespace A108856

/-- `A004524(A024897(n+1)+28)` -/
def P11730207750202685271.Spec : Prop :=
  ∀ n, P11730207750202685271.a n = A108856 (n + 1)

end A108856

/-! ## A108856.P18045749027233692873

`A076312(p?[A016897(n)]-2)`
-/

namespace A108856.P18045749027233692873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016897 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076312 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 2).toNat

end

end A108856.P18045749027233692873

namespace A108856

/-- `A076312(p?[A016897(n)]-2)` -/
def P18045749027233692873.Spec : Prop :=
  ∀ n, P18045749027233692873.a n = A108856 (n + 1)

end A108856

/-!
# A108857: Numbers n such that 10*n + 131 is prime.

The programs for A108857, the canonical program `A108857.P2974898687329617496` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108857 has offset 1).

The definition of A108857 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A024912, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A108857.P2974898687329617496

`A024912(n+7)-13`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A108857

/-- `A024912(n+7)-13` -/
def P2974898687329617496.Spec : Prop :=
  ∀ n, P2974898687329617496.a n = A108857 (n + 1)

theorem P2974898687329617496.correct : P2974898687329617496.Spec := by
  intro n
  simp only [A108857, Nat.add_sub_cancel]

end A108857

/-! ## A108857.P15778338922192171950

`A108594(2+n)-3`
-/

namespace A108857.P15778338922192171950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108594 (2 + n) - 3

end

end A108857.P15778338922192171950

namespace A108857

/-- `A108594(2+n)-3` -/
def P15778338922192171950.Spec : Prop :=
  ∀ n, P15778338922192171950.a n = A108857 (n + 1)

end A108857

/-! ## A108857.P12584680748072955187

`∑[Δ[A108594(n+1)]%A038040(n+1)]`
-/

namespace A108857.P12584680748072955187
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108594 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A038040 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108857.P12584680748072955187

namespace A108857

/-- `∑[Δ[A108594(n+1)]%A038040(n+1)]` -/
def P12584680748072955187.Spec : Prop :=
  ∀ n, P12584680748072955187.a n = A108857 (n + 1)

end A108857

/-! ## A108857.P14549895290196638188

`eq[1, A068695(n+13)]`
-/

namespace A108857.P14549895290196638188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068695 (n + 13)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108857.P14549895290196638188

namespace A108857

/-- `eq[1, A068695(n+13)]` -/
def P14549895290196638188.Spec : Prop :=
  ∀ n, (P14549895290196638188.a n : ℤ) = A108857 (n + 1)

end A108857

/-! ## A108857.P5125401021200407333

`eq[1, A091088(n+11)]-2`
-/

namespace A108857.P5125401021200407333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091088 (n + 11)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 2

end

end A108857.P5125401021200407333

namespace A108857

/-- `eq[1, A091088(n+11)]-2` -/
def P5125401021200407333.Spec : Prop :=
  ∀ n, P5125401021200407333.a n = A108857 (n + 1)

end A108857

/-! ## A108857.P8204675397737918555

`record[floor((n+1)/A091088(n+14))]`
-/

namespace A108857.P8204675397737918555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / (A091088 (n + 14) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108857.P8204675397737918555

namespace A108857

/-- `record[floor((n+1)/A091088(n+14))]` -/
def P8204675397737918555.Spec : Prop :=
  ∀ n, P8204675397737918555.a n = A108857 (n + 1)

end A108857

/-! ## A108857.P4776209341577092383

`A023445(A108594(n+2))`
-/

namespace A108857.P4776209341577092383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (A108594 (n + 2)).toNat

end

end A108857.P4776209341577092383

namespace A108857

/-- `A023445(A108594(n+2))` -/
def P4776209341577092383.Spec : Prop :=
  ∀ n, P4776209341577092383.a n = A108857 (n + 1)

end A108857

/-! ## A108857.P16043322739830269393

`lt[A000005(A016897(n+23)+A016873(n)), 3]-1`
-/

namespace A108857.P16043322739830269393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A016897 (n + 23) + A016873 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ) - 1

end

end A108857.P16043322739830269393

namespace A108857

/-- `lt[A000005(A016897(n+23)+A016873(n)), 3]-1` -/
def P16043322739830269393.Spec : Prop :=
  ∀ n, P16043322739830269393.a n = A108857 (n + 1)

end A108857

/-! ## A108857.P18216939347786015963

`record[n+1-A165835(A017281(n))]`
-/

namespace A108857.P18216939347786015963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A165835 (A017281 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108857.P18216939347786015963

namespace A108857

/-- `record[n+1-A165835(A017281(n))]` -/
def P18216939347786015963.Spec : Prop :=
  ∀ n, P18216939347786015963.a n = A108857 (n + 1)

end A108857

/-!
# A108860: Numbers k that divide the sum of the digits of (2k)^k.

The programs for A108860, there is no canonical definition to state claims against.
-/

/-! ## A108860.P8978664238234807657

`A297830(n)+A284954(A007633(n+3))`
-/

namespace A108860.P8978664238234807657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297830 n + A284954 (A007633 (n + 3)).toNat

end

end A108860.P8978664238234807657

/-! ## A108860.P10822294935024715717

`A297830(n)+A118268(A000079(n+4))`
-/

namespace A108860.P10822294935024715717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297830 n + A118268 (A000079 (n + 4)).toNat

end

end A108860.P10822294935024715717

/-!
# A108863: Number of Dyck paths containing exactly one UUUD.

The programs for A108863, the canonical program `A108863.P15641938226968541285` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108863 has offset 0).

The definition of A108863 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108863.P15641938226968541285

`A027914(n)-A005717(n+1)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A108863

/-- `A027914(n)-A005717(n+1)` -/
def P15641938226968541285.Spec : Prop :=
  ∀ n, P15641938226968541285.a n = A108863 n

theorem P15641938226968541285.correct : P15641938226968541285.Spec := by
  intro n
  simp only [A108863]

end A108863

/-! ## A108863.P192077575425792988

`A027914(n)-Δ[A097861(n+1)]`
-/

namespace A108863.P192077575425792988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097861 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027914 n - (f1 (n + 1) - f1 n)

end

end A108863.P192077575425792988

namespace A108863

/-- `A027914(n)-Δ[A097861(n+1)]` -/
def P192077575425792988.Spec : Prop :=
  ∀ n, P192077575425792988.a n = A108863 n

end A108863

/-! ## A108863.P8440111838194157762

`A027914(n)-Δ[A257520(n+1)]`
-/

namespace A108863.P8440111838194157762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257520 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027914 n - (f1 (n + 1) - f1 n)

end

end A108863.P8440111838194157762

namespace A108863

/-- `A027914(n)-Δ[A257520(n+1)]` -/
def P8440111838194157762.Spec : Prop :=
  ∀ n, P8440111838194157762.a n = A108863 n

end A108863

/-! ## A108863.P10004911463033222113

`A027914(n)-(n+1)*A001006(n)`
-/

namespace A108863.P10004911463033222113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027914 n - (n + 1 : ℤ) * A001006 n

end

end A108863.P10004911463033222113

namespace A108863

/-- `A027914(n)-(n+1)*A001006(n)` -/
def P10004911463033222113.Spec : Prop :=
  ∀ n, P10004911463033222113.a n = A108863 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10004911463033222113.correct : P10004911463033222113.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108863] [A108863.P10004911463033222113.a, A108863.P15641938226968541285.a] [A001006, A001006.P11199602840237397285.a, A005717, A005717.P3550266723113261491.a, A027914, A027914.P5443014063113288149.a, A002426, A002426.P18316219981098248731.a]

end A108863

/-! ## A108863.P9872327434447654052

`A027914(n)-∑[∑[A024998(n+1)]]`
-/

namespace A108863.P9872327434447654052
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024998 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027914 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108863.P9872327434447654052

namespace A108863

/-- `A027914(n)-∑[∑[A024998(n+1)]]` -/
def P9872327434447654052.Spec : Prop :=
  ∀ n, P9872327434447654052.a n = A108863 n

end A108863

/-! ## A108863.P2886625642164693945

`A027914(n)-A005213(A005408(n+1))`
-/

namespace A108863.P2886625642164693945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027914 n - A005213 (A005408 (n + 1)).toNat

end

end A108863.P2886625642164693945

namespace A108863

/-- `A027914(n)-A005213(A005408(n+1))` -/
def P2886625642164693945.Spec : Prop :=
  ∀ n, P2886625642164693945.a n = A108863 n

end A108863

/-! ## A108863.P5780436461506271883

`A005043(n+1)+A027914(n)-A002426(n+1)`
-/

namespace A108863.P5780436461506271883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005043 (n + 1) + (A027914 n - A002426 (n + 1))

end

end A108863.P5780436461506271883

namespace A108863

/-- `A005043(n+1)+A027914(n)-A002426(n+1)` -/
def P5780436461506271883.Spec : Prop :=
  ∀ n, P5780436461506271883.a n = A108863 n

end A108863

/-! ## A108863.P9676652328997932642

`A134377(n+1)-A055217(n)`
-/

namespace A108863.P9676652328997932642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134377 (n + 1) - A055217 n

end

end A108863.P9676652328997932642

namespace A108863

/-- `A134377(n+1)-A055217(n)` -/
def P9676652328997932642.Spec : Prop :=
  ∀ n, P9676652328997932642.a n = A108863 n

/-- Found by the tactic `unfold_references`. -/
theorem P9676652328997932642.correct : P9676652328997932642.Spec := by
  intro n
  simp only [A108863, Nat.add_sub_cancel, A108863.P9676652328997932642.a, A108863.P15641938226968541285.a, A005717, A005717.P3550266723113261491.a, A027914, A027914.P5443014063113288149.a, A055217, A055217.P14417909885086279290.f1, A055217.P14417909885086279290.a, A134377, A134377.P2898163112214543715.a, A001006, A001006.P11199602840237397285.a, A002426, A002426.P18316219981098248731.a, A097861, A097861.P10253467573463981684.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108863

/-! ## A108863.P13168798334047749951

`A243827(A000217(n+9)-9)`
-/

namespace A108863.P13168798334047749951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243827 (A000217 (n + 9) - 9).toNat

end

end A108863.P13168798334047749951

namespace A108863

/-- `A243827(A000217(n+9)-9)` -/
def P13168798334047749951.Spec : Prop :=
  ∀ n, P13168798334047749951.a n = A108863 n

end A108863

/-!
# A108864: Numbers n such that the perfect deficiency of n (A109883) is <= 10.

The programs for A108864, there is no canonical definition to state claims against.
-/

/-! ## A108864.P3436932588570030748

`lt[A109883(n+1), 11]+1`
-/

namespace A108864.P3436932588570030748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109883 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A108864.P3436932588570030748

/-! ## A108864.P5336103837505965965

`lt[A357457(n), A160135(n+1)+2]+1`
-/

namespace A108864.P5336103837505965965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357457 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160135 (n + 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A108864.P5336103837505965965

/-! ## A108864.P1740090276505556598

`lt[A104978(A026741(n)), A320922(n+1)]`
-/

namespace A108864.P1740090276505556598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104978 (A026741 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320922 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A108864.P1740090276505556598

/-! ## A108864.P7802681750914940283

`lt[A247497(A026741(n)), A007092(2*n)]`
-/

namespace A108864.P7802681750914940283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247497 (A026741 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007092 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A108864.P7802681750914940283

/-! ## A108864.P2811095650501341599

`lt[A033999(n)*A081362(n), A160135(n+1)+2]+1`
-/

namespace A108864.P2811095650501341599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A081362 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160135 (n + 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A108864.P2811095650501341599

/-!
# A108866: Numerator of Sum_{k=1..n} 2^k/k.

The programs for A108866, there is no canonical definition to state claims against.
-/

/-! ## A108866.P635745617226456274

`record[A333220(A336130(n))]`
-/

namespace A108866.P635745617226456274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333220 (A336130 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108866.P635745617226456274

/-! ## A108866.P9471415848246120327

`A326752(A120355(n+1))`
-/

namespace A108866.P9471415848246120327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326752 (A120355 (n + 1)).toNat

end

end A108866.P9471415848246120327

/-!
# A108868: Numbers n such that n^5 + 3 is semiprime.

The programs for A108868, there is no canonical definition to state claims against.
-/

/-! ## A108868.P3152337275843570557

`A040976(n+1)+A001221(A000011(2*n+3))`
-/

namespace A108868.P3152337275843570557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1) + A001221 (A000011 (2 * n + 3)).toNat

end

end A108868.P3152337275843570557

/-! ## A108868.P8873014562543388909

`A033265(A000984(n))+A014689(n+1)`
-/

namespace A108868.P8873014562543388909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033265 (A000984 n).toNat + A014689 (n + 1)

end

end A108868.P8873014562543388909

/-! ## A108868.P10526925325862541599

`A196563(A148672(n))+A006093(n+1)`
-/

namespace A108868.P10526925325862541599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196563 (A148672 n).toNat + A006093 (n + 1)

end

end A108868.P10526925325862541599

/-! ## A108868.P2708228727700652251

`A106799(A294807(n))+A006093(n+1)`
-/

namespace A108868.P2708228727700652251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106799 (A294807 n).toNat + A006093 (n + 1)

end

end A108868.P2708228727700652251

/-! ## A108868.P14825318071014507540

`A031216(n+1)-A354874(A135413(n+1)+1)`
-/

namespace A108868.P14825318071014507540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031216 (n + 1) - A354874 (A135413 (n + 1) + 1).toNat

end

end A108868.P14825318071014507540

/-!
# A108869: E.g.f. : exp(6x)/(1-x).

The programs for A108869, the canonical program `A108869.P1587405612692349213` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108869 has offset 0).

The definition of A108869 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108869.P1587405612692349213

`∑{#}[n, #!*C(n, #)*6^(n-#)]`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108869

/-- `∑{#}[n, #!*C(n, #)*6^(n-#)]` -/
def P1587405612692349213.Spec : Prop :=
  ∀ n, P1587405612692349213.a n = (A108869 n : ℚ)

end A108869

/-! ## A108869.P4876485733280560623

`∑{#}[n, A008290(C(n+1, 2)+#)*7^#]`
-/

namespace A108869.P4876485733280560623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A008290 (Nat.choose (n + 1) 2 + k) * (7 ^ k : ℤ)

end

end A108869.P4876485733280560623

namespace A108869

/-- `∑{#}[n, A008290(C(n+1, 2)+#)*7^#]` -/
def P4876485733280560623.Spec : Prop :=
  ∀ n, P4876485733280560623.a n = A108869 n

end A108869

/-! ## A108869.P3580475716497140843

`6^n+a(n-1)*n` with `a(0)=1`
-/

namespace A108869.P3580475716497140843
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  6 ^ n + a (n - 1) * n

end

end A108869.P3580475716497140843

namespace A108869

/-- `6^n+a(n-1)*n` -/
def P3580475716497140843.Spec : Prop :=
  ∀ n, (P3580475716497140843.a n : ℤ) = A108869 n

end A108869

/-! ## A108869.P2401288563009653407

`n*a(xor(-1, -n))+6^n` with `a(0)=1`
-/

namespace A108869.P2401288563009653407
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n * a (Int.xor (-1) (-(n : ℤ))).toNat + 6 ^ n

end

end A108869.P2401288563009653407

namespace A108869

/-- `n*a(xor(-1, -n))+6^n` -/
def P2401288563009653407.Spec : Prop :=
  ∀ n, (P2401288563009653407.a n : ℤ) = A108869 n

end A108869

/-! ## A108869.P6799855154845856572

`6^n+a(n-1)/n^-1` with `a(0)=1`
-/

namespace A108869.P6799855154845856572
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (6 ^ n : ℚ) + a (n - 1) / (n : ℚ) ^ (-1 : ℤ)

end

end A108869.P6799855154845856572

namespace A108869

/-- `6^n+a(n-1)/n^-1` -/
def P6799855154845856572.Spec : Prop :=
  ∀ n, P6799855154845856572.a n = (A108869 n : ℚ)

end A108869

/-! ## A108869.P12870632041627511439

`n*a(A023443(n))+6^n` with `a(0)=1`
-/

namespace A108869.P12870632041627511439
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n * a (A023443 n).toNat + 6 ^ n

end

end A108869.P12870632041627511439

namespace A108869

/-- `n*a(A023443(n))+6^n` -/
def P12870632041627511439.Spec : Prop :=
  ∀ n, (P12870632041627511439.a n : ℤ) = A108869 n

end A108869

/-! ## A108869.P16097860073461664443

`n*a(n-1)-(1-A062394(n))` with `a(0)=1`
-/

namespace A108869.P16097860073461664443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * a (n - 1) - (1 - A062394 n)

end

end A108869.P16097860073461664443

namespace A108869

/-- `n*a(n-1)-(1-A062394(n))` -/
def P16097860073461664443.Spec : Prop :=
  ∀ n, P16097860073461664443.a n = A108869 n

end A108869

/-! ## A108869.P429150937055223711

`n*a(n-1)+A000400(n)+A000007(n)` with `a(0)=1`
-/

namespace A108869.P429150937055223711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * a (n - 1) + (A000400 n + A000007 n)

end

end A108869.P429150937055223711

namespace A108869

/-- `n*a(n-1)+A000400(n)+A000007(n)` -/
def P429150937055223711.Spec : Prop :=
  ∀ n, P429150937055223711.a n = A108869 n

end A108869

/-! ## A108869.P5338161037983906784

`n*a(n-1)+A000079(n)*A000244(n)` with `a(0)=1`
-/

namespace A108869.P5338161037983906784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * a (n - 1) + A000079 n * A000244 n

end

end A108869.P5338161037983906784

namespace A108869

/-- `n*a(n-1)+A000079(n)*A000244(n)` -/
def P5338161037983906784.Spec : Prop :=
  ∀ n, P5338161037983906784.a n = A108869 n

end A108869

/-!
# A108870: a(n) = ceiling((9*(9/4)^n - 4) / 5).

The programs for A108870, the canonical program `A108870.P3013101807824558600` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108870 has offset 0).

The definition of A108870 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil((9*(9/4)^n-4)/5)` (program `A108870.P3013101807824558600`, by `A108870.P3013101807824558600.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108870.P3013101807824558600

`ceil((9*(9/4)^n-4)/5)`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108870

/-- `ceil((9*(9/4)^n-4)/5)` -/
def P3013101807824558600.Spec : Prop :=
  ∀ n, P3013101807824558600.a n = A108870 n

theorem P3013101807824558600.correct : P3013101807824558600.Spec := by
  intro n
  simp only [A108870]

end A108870

/-! ## A108870.P13487356626605385684

`A361506(n)+A057427(n)`
-/

namespace A108870.P13487356626605385684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361506 n + A057427 n

end

end A108870.P13487356626605385684

namespace A108870

/-- `A361506(n)+A057427(n)` -/
def P13487356626605385684.Spec : Prop :=
  ∀ n, P13487356626605385684.a n = A108870 n

end A108870

/-! ## A108870.P3206314323545952621

`A361506(n)-A057428(n)`
-/

namespace A108870.P3206314323545952621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361506 n - A057428 n

end

end A108870.P3206314323545952621

namespace A108870

/-- `A361506(n)-A057428(n)` -/
def P3206314323545952621.Spec : Prop :=
  ∀ n, P3206314323545952621.a n = A108870 n

end A108870

/-! ## A108870.P4196387626012860861

`A361506(n)+A062157(n)²`
-/

namespace A108870.P4196387626012860861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361506 n + A062157 n ^ 2

end

end A108870.P4196387626012860861

namespace A108870

/-- `A361506(n)+A062157(n)²` -/
def P4196387626012860861.Spec : Prop :=
  ∀ n, P4196387626012860861.a n = A108870 n

end A108870

/-! ## A108870.P15234618276648724295

`A361506(n)+and(1, A003817(n))`
-/

namespace A108870.P15234618276648724295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361506 n + Int.land 1 (A003817 n)

end

end A108870.P15234618276648724295

namespace A108870

/-- `A361506(n)+and(1, A003817(n))` -/
def P15234618276648724295.Spec : Prop :=
  ∀ n, P15234618276648724295.a n = A108870 n

end A108870

/-! ## A108870.P15598488098937629098

`A361506(n)+char[A060791(n+1)]`
-/

namespace A108870.P15598488098937629098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060791 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361506 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A108870.P15598488098937629098

namespace A108870

/-- `A361506(n)+char[A060791(n+1)]` -/
def P15598488098937629098.Spec : Prop :=
  ∀ n, P15598488098937629098.a n = A108870 n

end A108870

/-! ## A108870.P1464670962472203928

`A361506(n)+char[A108591(n+1)]`
-/

namespace A108870.P1464670962472203928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108591 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361506 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A108870.P1464670962472203928

namespace A108870

/-- `A361506(n)+char[A108591(n+1)]` -/
def P1464670962472203928.Spec : Prop :=
  ∀ n, P1464670962472203928.a n = A108870 n

end A108870

/-! ## A108870.P17053046252218556262

`A361506(n)+A035531(A062383(n))`
-/

namespace A108870.P17053046252218556262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361506 n + A035531 (A062383 n).toNat

end

end A108870.P17053046252218556262

namespace A108870

/-- `A361506(n)+A035531(A062383(n))` -/
def P17053046252218556262.Spec : Prop :=
  ∀ n, P17053046252218556262.a n = A108870 n

end A108870

/-! ## A108870.P4514885601621521495

`A361506(n)+char[A112798(n+2)]`
-/

namespace A108870.P4514885601621521495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112798 (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361506 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A108870.P4514885601621521495

namespace A108870

/-- `A361506(n)+char[A112798(n+2)]` -/
def P4514885601621521495.Spec : Prop :=
  ∀ n, P4514885601621521495.a n = A108870 n

end A108870

/-!
# A108871: Numbers n such that the number of digits required to write the prime factors of n is equal to the number of divisors of n.

The programs for A108871, there is no canonical definition to state claims against.
-/

/-! ## A108871.P16211181860715856542

`eq[A000005(n+1), A076649(n+1)]+1`
-/

namespace A108871.P16211181860715856542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076649 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A108871.P16211181860715856542

/-! ## A108871.P7810572196999961208

`eq[A061142(n+1), A095407(n+1)]+1`
-/

namespace A108871.P7810572196999961208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095407 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A108871.P7810572196999961208

/-! ## A108871.P1591992566536858097

`eq[A076649(n+1), A124316(n+1)]+1`
-/

namespace A108871.P1591992566536858097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076649 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124316 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A108871.P1591992566536858097

/-! ## A108871.P12277530621844140620

`eq[A095407(n+1), A124316(n+1)]+1`
-/

namespace A108871.P12277530621844140620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095407 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124316 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A108871.P12277530621844140620

/-! ## A108871.P7409355644981880760

`eq[A076649(n+1), A181819(n+1)]+1`
-/

namespace A108871.P7409355644981880760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076649 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A108871.P7409355644981880760

/-! ## A108871.P612100943469491066

`eq[A076649(n+1), A253139(n+1)]+1`
-/

namespace A108871.P612100943469491066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076649 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253139 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A108871.P612100943469491066

/-!
# A108872: Sums of ordinal references for a triangular table read by columns, top to bottom.

The programs for A108872, the canonical program `A108872.P7491610889121363756` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108872 has offset 1).

The definition of A108872 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108872.P7491610889121363756

`A002024(n+1)+A002260(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108872

/-- `A002024(n+1)+A002260(n+1)` -/
def P7491610889121363756.Spec : Prop :=
  ∀ n, P7491610889121363756.a n = A108872 (n + 1)

theorem P7491610889121363756.correct : P7491610889121363756.Spec := by
  intro n
  simp only [A108872, Nat.add_sub_cancel]

end A108872

/-! ## A108872.P6681928082635500526

`1+gcd(T(n-1,k), T(n,k-1))` with `a(0)=2`
-/

namespace A108872.P6681928082635500526
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  1 + Nat.gcd (SequenceMachineLib.triUp a n) (SequenceMachineLib.triLeft a n)

end

end A108872.P6681928082635500526

namespace A108872

/-- `1+gcd(T(n-1,k), T(n,k-1))` -/
def P6681928082635500526.Spec : Prop :=
  ∀ n, (P6681928082635500526.a n : ℤ) = A108872 (n + 1)

end A108872

/-! ## A108872.P7461505275421622948

`or(T(n-1,k), T(n,k-1))+1` with `a(0)=2`
-/

namespace A108872.P7461505275421622948
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  Nat.lor (SequenceMachineLib.triUp a n) (SequenceMachineLib.triLeft a n) + 1

end

end A108872.P7461505275421622948

namespace A108872

/-- `or(T(n-1,k), T(n,k-1))+1` -/
def P7461505275421622948.Spec : Prop :=
  ∀ n, (P7461505275421622948.a n : ℤ) = A108872 (n + 1)

end A108872

/-! ## A108872.P11690361212970353688

`2+col(n)+row(n)`
-/

namespace A108872.P11690361212970353688
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + (SequenceMachineLib.triCol n + SequenceMachineLib.triRow n)

end

end A108872.P11690361212970353688

namespace A108872

/-- `2+col(n)+row(n)` -/
def P11690361212970353688.Spec : Prop :=
  ∀ n, (P11690361212970353688.a n : ℤ) = A108872 (n + 1)

end A108872

/-! ## A108872.P6130560336403151548

`2+n-C(row(n), 2)`
-/

namespace A108872.P6130560336403151548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 + n : ℤ) - (Nat.choose (SequenceMachineLib.triRow n) 2 : ℤ)

end

end A108872.P6130560336403151548

namespace A108872

/-- `2+n-C(row(n), 2)` -/
def P6130560336403151548.Spec : Prop :=
  ∀ n, P6130560336403151548.a n = A108872 (n + 1)

end A108872

/-! ## A108872.P12838483417708697013

`2-(C(row(n), 2)-n)`
-/

namespace A108872.P12838483417708697013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((Nat.choose (SequenceMachineLib.triRow n) 2 : ℤ) - (n : ℤ))

end

end A108872.P12838483417708697013

namespace A108872

/-- `2-(C(row(n), 2)-n)` -/
def P12838483417708697013.Spec : Prop :=
  ∀ n, P12838483417708697013.a n = A108872 (n + 1)

end A108872

/-! ## A108872.P2393205759658200308

`comp[∑[n]]-n+col(n)`
-/

namespace A108872.P2393205759658200308
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ) + (SequenceMachineLib.triCol n : ℤ)

end

end A108872.P2393205759658200308

namespace A108872

/-- `comp[∑[n]]-n+col(n)` -/
def P2393205759658200308.Spec : Prop :=
  ∀ n, P2393205759658200308.a n = A108872 (n + 1)

end A108872

/-! ## A108872.P6699832927764287023

`comp[∑[n]]-(n-col(n))`
-/

namespace A108872.P6699832927764287023
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - ((n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A108872.P6699832927764287023

namespace A108872

/-- `comp[∑[n]]-(n-col(n))` -/
def P6699832927764287023.Spec : Prop :=
  ∀ n, P6699832927764287023.a n = A108872 (n + 1)

end A108872

/-! ## A108872.P15148431164265315399

`∑[char[∑[n]]]+col(n)+1`
-/

namespace A108872.P15148431164265315399
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (SequenceMachineLib.triCol n + 1)

end

end A108872.P15148431164265315399

namespace A108872

/-- `∑[char[∑[n]]]+col(n)+1` -/
def P15148431164265315399.Spec : Prop :=
  ∀ n, (P15148431164265315399.a n : ℤ) = A108872 (n + 1)

end A108872

/-! ## A108872.P765336878259292757

`2-C(∑[char[∑[n+1]]], 2)+n`
-/

namespace A108872.P765336878259292757
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ)

end

end A108872.P765336878259292757

namespace A108872

/-- `2-C(∑[char[∑[n+1]]], 2)+n` -/
def P765336878259292757.Spec : Prop :=
  ∀ n, P765336878259292757.a n = A108872 (n + 1)

end A108872

/-! ## A108872.P4583455259459037441

`col(n)+round(sqrt(2*(n+1)))+1`
-/

namespace A108872.P4583455259459037441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) + (SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) + 1)

end

end A108872.P4583455259459037441

namespace A108872

/-- `col(n)+round(sqrt(2*(n+1)))+1` -/
def P4583455259459037441.Spec : Prop :=
  ∀ n, P4583455259459037441.a n = A108872 (n + 1)

end A108872

/-! ## A108872.P14039454668468816784

`T(n,k-1)+(T(n-1,k-1)+1-T(n,k-1))*T(n-1,k)+1` with `a(0)=2`
-/

namespace A108872.P14039454668468816784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.triLeft a n + (SequenceMachineLib.triUpLeft a n + 1 - SequenceMachineLib.triLeft a n) * SequenceMachineLib.triUp a n + 1

end

end A108872.P14039454668468816784

namespace A108872

/-- `T(n,k-1)+(T(n-1,k-1)+1-T(n,k-1))*T(n-1,k)+1` -/
def P14039454668468816784.Spec : Prop :=
  ∀ n, P14039454668468816784.a n = A108872 (n + 1)

end A108872

/-! ## A108872.P14034953834950271251

`T(n-1,k-1)+(T(n-1,k-1)+1-T(n,k-1))*row(n)+2` with `a(0)=2`
-/

namespace A108872.P14034953834950271251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUpLeft a n + 1 - SequenceMachineLib.triLeft a n) * (SequenceMachineLib.triRow n : ℤ) + 2

end

end A108872.P14034953834950271251

namespace A108872

/-- `T(n-1,k-1)+(T(n-1,k-1)+1-T(n,k-1))*row(n)+2` -/
def P14034953834950271251.Spec : Prop :=
  ∀ n, P14034953834950271251.a n = A108872 (n + 1)

end A108872

/-! ## A108872.P7671430672686319387

`T(col(n), col(n)-(T(n-1,k)+1))+T(n-1,k)+1` with `a(0)=2`
-/

namespace A108872.P7671430672686319387
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triUp a n + 1 : ℤ)) + SequenceMachineLib.triUp a n + 1

end

end A108872.P7671430672686319387

namespace A108872

/-- `T(col(n), col(n)-(T(n-1,k)+1))+T(n-1,k)+1` -/
def P7671430672686319387.Spec : Prop :=
  ∀ n, (P7671430672686319387.a n : ℤ) = A108872 (n + 1)

end A108872

/-! ## A108872.P4776208698383449332

`T(row(n), row(n)-(T(n-1,k)+1))+T(n-1,k)+1` with `a(0)=2`
-/

namespace A108872.P4776208698383449332
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triRow n : ℤ) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triUp a n + 1 : ℤ)) + SequenceMachineLib.triUp a n + 1

end

end A108872.P4776208698383449332

namespace A108872

/-- `T(row(n), row(n)-(T(n-1,k)+1))+T(n-1,k)+1` -/
def P4776208698383449332.Spec : Prop :=
  ∀ n, (P4776208698383449332.a n : ℤ) = A108872 (n + 1)

end A108872

/-! ## A108872.P2116480195514746677

`2*(n+1)-eq[0, floor(2*sqrt(n))%2]`
-/

namespace A108872.P2116480195514746677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊2 * Real.sqrt (n : ℝ)⌋ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ)

end

end A108872.P2116480195514746677

namespace A108872

/-- `2*(n+1)-eq[0, floor(2*sqrt(n))%2]` -/
def P2116480195514746677.Spec : Prop :=
  ∀ n, P2116480195514746677.a n = A108872 (n + 1)

end A108872

/-! ## A108872.P3746204880586353883

`abs(2-(C(comp[∑[n]]-n-2, 2)-n-n))-n`
-/

namespace A108872.P3746204880586353883
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ) - 2).toNat 2 : ℤ) - (n : ℤ) - (n : ℤ))| - (n : ℤ)

end

end A108872.P3746204880586353883

namespace A108872

/-- `abs(2-(C(comp[∑[n]]-n-2, 2)-n-n))-n` -/
def P3746204880586353883.Spec : Prop :=
  ∀ n, P3746204880586353883.a n = A108872 (n + 1)

end A108872

/-! ## A108872.P8325715113349358310

`A051162(n)+2`
-/

namespace A108872.P8325715113349358310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 n + 2

end

end A108872.P8325715113349358310

namespace A108872

/-- `A051162(n)+2` -/
def P8325715113349358310.Spec : Prop :=
  ∀ n, P8325715113349358310.a n = A108872 (n + 1)

end A108872

/-! ## A108872.P3979800723443108820

`A094727(comp[∑[n]])`
-/

namespace A108872.P3979800723443108820
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094727 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A108872.P3979800723443108820

namespace A108872

/-- `A094727(comp[∑[n]])` -/
def P3979800723443108820.Spec : Prop :=
  ∀ n, P3979800723443108820.a n = A108872 (n + 1)

end A108872

/-! ## A108872.P7298448393904954228

`A094727(n+1)+1`
-/

namespace A108872.P7298448393904954228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094727 (n + 1) + 1

end

end A108872.P7298448393904954228

namespace A108872

/-- `A094727(n+1)+1` -/
def P7298448393904954228.Spec : Prop :=
  ∀ n, P7298448393904954228.a n = A108872 (n + 1)

end A108872

/-!
# A108873: Numbers n whose base 3 representations, interpreted as base 10 integers, are semiprimes.

The programs for A108873, there is no canonical definition to state claims against.
-/

/-! ## A108873.P14153399810176066443

`eq[2, A001222(A007089(1+n))]+1`
-/

namespace A108873.P14153399810176066443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A007089 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A108873.P14153399810176066443

/-! ## A108873.P16704917915201369399

`eq[2, A008619(A074206(A007089(n)))]`
-/

namespace A108873.P16704917915201369399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A074206 (A007089 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108873.P16704917915201369399

/-! ## A108873.P5116915898977245359

`eq[2, A223135(A007089(n))]`
-/

namespace A108873.P5116915898977245359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223135 (A007089 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108873.P5116915898977245359

/-! ## A108873.P17301913875005512589

`lt[1, A105700(A007089(n))]`
-/

namespace A108873.P17301913875005512589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 (A007089 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A108873.P17301913875005512589

/-! ## A108873.P12697428608938310717

`eq[4, A001222(A007089(A008486(n)))]`
-/

namespace A108873.P12697428608938310717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A007089 (A008486 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108873.P12697428608938310717

/-!
# A108874: Numbers k such that 41*k + 43 is prime.

The programs for A108874, the canonical program `A108874.P4436473570880356935` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108874 has offset 1).

The definition of A108874 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 233 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108874.P4436473570880356935

`eq[1, A001222(41*(n+1)+2)]`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108874

/-- `eq[1, A001222(41*(n+1)+2)]` -/
def P4436473570880356935.Spec : Prop :=
  ∀ n, (P4436473570880356935.a n : ℤ) = A108874 (n + 1)

theorem P4436473570880356935.correct : P4436473570880356935.Spec := by
  intro n
  simp only [A108874, Nat.add_sub_cancel]

end A108874

/-! ## A108874.P1601391541610939983

`eq[2, A000005(41*(n+1)+2)]`
-/

namespace A108874.P1601391541610939983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (41 * (n + 1) + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108874.P1601391541610939983

namespace A108874

/-- `eq[2, A000005(41*(n+1)+2)]` -/
def P1601391541610939983.Spec : Prop :=
  ∀ n, (P1601391541610939983.a n : ℤ) = A108874 (n + 1)

end A108874

/-! ## A108874.P121272942122405142

`eq[41*(n+1)+2, A020639(41*(n+1)+2)]`
-/

namespace A108874.P121272942122405142
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  41 * (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (41 * (n + 1) + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108874.P121272942122405142

namespace A108874

/-- `eq[41*(n+1)+2, A020639(41*(n+1)+2)]` -/
def P121272942122405142.Spec : Prop :=
  ∀ n, (P121272942122405142.a n : ℤ) = A108874 (n + 1)

end A108874

/-! ## A108874.P16147917298265304427

`eq[2, A294903(41*(n+1)+2)]`
-/

namespace A108874.P16147917298265304427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294903 (41 * (n + 1) + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108874.P16147917298265304427

namespace A108874

/-- `eq[2, A294903(41*(n+1)+2)]` -/
def P16147917298265304427.Spec : Prop :=
  ∀ n, (P16147917298265304427.a n : ℤ) = A108874 (n + 1)

end A108874

/-! ## A108874.P1859470865357314891

`eq[2, A086489(40*(n+1)+n+1)]`
-/

namespace A108874.P1859470865357314891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086489 (40 * (n + 1) + (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108874.P1859470865357314891

namespace A108874

/-- `eq[2, A086489(40*(n+1)+n+1)]` -/
def P1859470865357314891.Spec : Prop :=
  ∀ n, (P1859470865357314891.a n : ℤ) = A108874 (n + 1)

end A108874

/-!
# A108882: Period doubling sequence starting with '1 0 1'.

The programs for A108882, the canonical program `A108882.P12441020106488939654` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108882 has offset 1).

The definition of A108882 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108882.P12441020106488939654

`(val(∑[(n%3)!], 2)+1)%2`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108882

/-- `(val(∑[(n%3)!], 2)+1)%2` -/
def P12441020106488939654.Spec : Prop :=
  ∀ n, (P12441020106488939654.a n : ℤ) = A108882 (n + 1)

theorem P12441020106488939654.correct : P12441020106488939654.Spec := by
  intro n
  simp only [A108882, Nat.add_sub_cancel]

end A108882

/-! ## A108882.P4459921227534580220

`C(xor(n+1, n)%3, (2*n)%3)`
-/

namespace A108882.P4459921227534580220
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.xor (n + 1) n % 3) (2 * n % 3)

end

end A108882.P4459921227534580220

namespace A108882

/-- `C(xor(n+1, n)%3, (2*n)%3)` -/
def P4459921227534580220.Spec : Prop :=
  ∀ n, (P4459921227534580220.a n : ℤ) = A108882 (n + 1)

end A108882

/-! ## A108882.P1822720219497498669

`and(1, -val(∑[gcd(3, n)!], 2)²)%2`
-/

namespace A108882.P1822720219497498669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.gcd 3 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.land 1 (-(SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j) 2 ^ 2 : ℤ))) 2

end

end A108882.P1822720219497498669

namespace A108882

/-- `and(1, -val(∑[gcd(3, n)!], 2)²)%2` -/
def P1822720219497498669.Spec : Prop :=
  ∀ n, P1822720219497498669.a n = A108882 (n + 1)

end A108882

/-! ## A108882.P2128098011171365881

`((n*(xor(n, n+1)+n)+1)%3)%2`
-/

namespace A108882.P2128098011171365881
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n * (Nat.xor n (n + 1) + n) + 1) % 3 % 2

end

end A108882.P2128098011171365881

namespace A108882

/-- `((n*(xor(n, n+1)+n)+1)%3)%2` -/
def P2128098011171365881.Spec : Prop :=
  ∀ n, (P2128098011171365881.a n : ℤ) = A108882 (n + 1)

end A108882

/-! ## A108882.P5551624675237607602

`char[(-1)^val(n+1, 2)*floor(lcm(2, 3*n+1)/4)]`
-/

namespace A108882.P5551624675237607602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ SequenceMachineLib.valuation (n + 1) 2 * ⌊(Nat.lcm 2 (3 * n + 1) : ℚ) / 4⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A108882.P5551624675237607602

namespace A108882

/-- `char[(-1)^val(n+1, 2)*floor(lcm(2, 3*n+1)/4)]` -/
def P5551624675237607602.Spec : Prop :=
  ∀ n, (P5551624675237607602.a n : ℤ) = A108882 (n + 1)

end A108882

/-! ## A108882.P5382291976212024809

`val(val(record[2*n+gcd(4, n+2)-1]+1, 2)²+1, 2)`
-/

namespace A108882.P5382291976212024809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) + ((Nat.gcd 4 (n + 2) : ℤ) - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.valuation (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1).toNat 2 ^ 2 + 1) 2

end

end A108882.P5382291976212024809

namespace A108882

/-- `val(val(record[2*n+gcd(4, n+2)-1]+1, 2)²+1, 2)` -/
def P5382291976212024809.Spec : Prop :=
  ∀ n, (P5382291976212024809.a n : ℤ) = A108882 (n + 1)

end A108882

/-! ## A108882.P8047829241236976630

`val(val(∑[((2*(n+1)-1)%3)²%5]+n+1, 2)²+1, 2)`
-/

namespace A108882.P8047829241236976630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod ((2 * (n + 1) : ℤ) - 1) 3 ^ 2) 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ) + 1).toNat 2 ^ 2 + 1) 2

end

end A108882.P8047829241236976630

namespace A108882

/-- `val(val(∑[((2*(n+1)-1)%3)²%5]+n+1, 2)²+1, 2)` -/
def P8047829241236976630.Spec : Prop :=
  ∀ n, (P8047829241236976630.a n : ℤ) = A108882 (n + 1)

end A108882

/-! ## A108882.P7056815995232188812

`A100833(n+1)%2`
-/

namespace A108882.P7056815995232188812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A100833 (n + 1)) 2

end

end A108882.P7056815995232188812

namespace A108882

/-- `A100833(n+1)%2` -/
def P7056815995232188812.Spec : Prop :=
  ∀ n, P7056815995232188812.a n = A108882 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7056815995232188812.correct : P7056815995232188812.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108882] [A108882.P7056815995232188812.a, A108882.P12441020106488939654.f1, A108882.P12441020106488939654.a] [A100833, A100833.P7455259891722925989.f1, A100833.P7455259891722925989.a]

end A108882

/-! ## A108882.P5442674763110566983

`A035263(∑[(n%3)!])`
-/

namespace A108882.P5442674763110566983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n % 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035263 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108882.P5442674763110566983

namespace A108882

/-- `A035263(∑[(n%3)!])` -/
def P5442674763110566983.Spec : Prop :=
  ∀ n, P5442674763110566983.a n = A108882 (n + 1)

end A108882

/-! ## A108882.P13313373535109756498

`round(cos(A333363(n+1)²)²)`
-/

namespace A108882.P13313373535109756498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cos (A333363 (n + 1) ^ 2 : ℝ) ^ 2)

end

end A108882.P13313373535109756498

namespace A108882

/-- `round(cos(A333363(n+1)²)²)` -/
def P13313373535109756498.Spec : Prop :=
  ∀ n, P13313373535109756498.a n = A108882 (n + 1)

end A108882

/-! ## A108882.P5576100418094309442

`char[A168233(n+1)-(val(n+1, 2)%2+1)]`
-/

namespace A108882.P5576100418094309442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168233 (n + 1) - ((SequenceMachineLib.valuation (n + 1) 2 % 2 + 1 : ℕ) : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A108882.P5576100418094309442

namespace A108882

/-- `char[A168233(n+1)-(val(n+1, 2)%2+1)]` -/
def P5576100418094309442.Spec : Prop :=
  ∀ n, (P5576100418094309442.a n : ℤ) = A108882 (n + 1)

end A108882

/-! ## A108882.P3230062160064943216

`A039963(A047395(n+1))`
-/

namespace A108882.P3230062160064943216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039963 (A047395 (n + 1)).toNat

end

end A108882.P3230062160064943216

namespace A108882

/-- `A039963(A047395(n+1))` -/
def P3230062160064943216.Spec : Prop :=
  ∀ n, P3230062160064943216.a n = A108882 (n + 1)

end A108882

/-! ## A108882.P13700763958511566776

`A000035(A100833(n+1))`
-/

namespace A108882.P13700763958511566776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A100833 (n + 1)).toNat

end

end A108882.P13700763958511566776

namespace A108882

/-- `A000035(A100833(n+1))` -/
def P13700763958511566776.Spec : Prop :=
  ∀ n, P13700763958511566776.a n = A108882 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13700763958511566776.correct : P13700763958511566776.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108882] [A108882.P13700763958511566776.a, A108882.P12441020106488939654.f1, A108882.P12441020106488939654.a] [A000035, A000035.P2023072528413494694.a, A100833, A100833.P7455259891722925989.f1, A100833.P7455259891722925989.a]

end A108882

/-! ## A108882.P3872275643921623305

`A091949(A047616(n+1))`
-/

namespace A108882.P3872275643921623305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091949 (A047616 (n + 1)).toNat

end

end A108882.P3872275643921623305

namespace A108882

/-- `A091949(A047616(n+1))` -/
def P3872275643921623305.Spec : Prop :=
  ∀ n, P3872275643921623305.a n = A108882 (n + 1)

end A108882

/-! ## A108882.P14007892142510345582

`A096268(A047529(n+1))`
-/

namespace A108882.P14007892142510345582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096268 (A047529 (n + 1)).toNat

end

end A108882.P14007892142510345582

namespace A108882

/-- `A096268(A047529(n+1))` -/
def P14007892142510345582.Spec : Prop :=
  ∀ n, P14007892142510345582.a n = A108882 (n + 1)

end A108882

/-! ## A108882.P10089277117169087555

`A101669(A047537(n+1))`
-/

namespace A108882.P10089277117169087555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101669 (A047537 (n + 1)).toNat

end

end A108882.P10089277117169087555

namespace A108882

/-- `A101669(A047537(n+1))` -/
def P10089277117169087555.Spec : Prop :=
  ∀ n, P10089277117169087555.a n = A108882 (n + 1)

end A108882

/-! ## A108882.P4919945668988000677

`A141212(A065883(n+1))`
-/

namespace A108882.P4919945668988000677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141212 (A065883 (n + 1)).toNat

end

end A108882.P4919945668988000677

namespace A108882

/-- `A141212(A065883(n+1))` -/
def P4919945668988000677.Spec : Prop :=
  ∀ n, P4919945668988000677.a n = A108882 (n + 1)

end A108882

/-! ## A108882.P6587362483757743988

`A245187(A047399(n+1))`
-/

namespace A108882.P6587362483757743988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245187 (A047399 (n + 1)).toNat

end

end A108882.P6587362483757743988

namespace A108882

/-- `A245187(A047399(n+1))` -/
def P6587362483757743988.Spec : Prop :=
  ∀ n, P6587362483757743988.a n = A108882 (n + 1)

end A108882

/-! ## A108882.P8224379257268205502

`A159638(A171452(n+1))`
-/

namespace A108882.P8224379257268205502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159638 (A171452 (n + 1)).toNat

end

end A108882.P8224379257268205502

namespace A108882

/-- `A159638(A171452(n+1))` -/
def P8224379257268205502.Spec : Prop :=
  ∀ n, P8224379257268205502.a n = A108882 (n + 1)

end A108882

/-! ## A108882.P12982910163755888739

`A260390(A121664(n+1))`
-/

namespace A108882.P12982910163755888739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260390 (A121664 (n + 1)).toNat

end

end A108882.P12982910163755888739

namespace A108882

/-- `A260390(A121664(n+1))` -/
def P12982910163755888739.Spec : Prop :=
  ∀ n, P12982910163755888739.a n = A108882 (n + 1)

end A108882

/-!
# A108883: Numerators of values T(m,m) of urn game described in A108885 and A108886.

The programs for A108883, there is no canonical definition to state claims against.
-/

/-! ## A108883.P17872138741227986927

`A108885(∑[4*n])`
-/

namespace A108883.P17872138741227986927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108885 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108883.P17872138741227986927

/-!
# A108884: Denominators of values T(m,m) of urn game described in A108885 and A108886.

The programs for A108884, there is no canonical definition to state claims against.
-/

/-! ## A108884.P10820189323070810217

`A108886(∑[4*n])`
-/

namespace A108884.P10820189323070810217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108886 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108884.P10820189323070810217

/-! ## A108884.P16786161847737010104

`A108888(∑[4*n])`
-/

namespace A108884.P16786161847737010104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108888 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108884.P16786161847737010104

/-!
# A108885: Let T(m,p) be the value of the following game: there are m "minus" balls and p "plus" balls in an urn, for a total of n=m+p balls. You may draw balls from the urn one at a time at random and without replacement until you decide to stop drawing. Each minus ball drawn costs you $1 and each plus ball drawn gets you $1. Sequence gives triangle of numerators of T(n-p,p), 0 <= p <= n, read by rows.

The programs for A108885, there is no canonical definition to state claims against.
-/

/-! ## A108885.P3396578939202579193

`A108887(∑[2*n]%A080036(n))`
-/

namespace A108885.P3396578939202579193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108887 (Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A080036 n)).toNat

end

end A108885.P3396578939202579193

/-! ## A108885.P5956856360333035596

`A108887(∑[char[∑[n]]]²-n-1)`
-/

namespace A108885.P5956856360333035596
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108887 ((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ) - 1).toNat

end

end A108885.P5956856360333035596

/-! ## A108885.P11758166285128252870

`A102382(A212026(n+1))`
-/

namespace A108885.P11758166285128252870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102382 (A212026 (n + 1)).toNat

end

end A108885.P11758166285128252870

/-! ## A108885.P8513882825408210102

`A333632(A211963(n+1))`
-/

namespace A108885.P8513882825408210102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333632 (A211963 (n + 1)).toNat

end

end A108885.P8513882825408210102

/-! ## A108885.P16434003733526273317

`A368857(A211910(n+1))`
-/

namespace A108885.P16434003733526273317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368857 (A211910 (n + 1)).toNat

end

end A108885.P16434003733526273317

/-!
# A108886: Let T(m,p) be the value of the following game: there are m "minus" balls and p "plus" balls in an urn, for a total of n=m+p balls. You may draw balls from the urn one at a time at random and without replacement until you decide to stop drawing. Each minus ball drawn costs you $1 and each plus ball drawn gets you $1. Sequence gives triangle of denominators of T(n-p,p), 0 <= p <= n, read by rows.

The programs for A108886, there is no canonical definition to state claims against.
-/

/-! ## A108886.P5908788225322525196

`A108888(A061579(n)%A001690(n+1))`
-/

namespace A108886.P5908788225322525196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108888 (Int.tmod (A061579 n) (A001690 (n + 1))).toNat

end

end A108886.P5908788225322525196

/-! ## A108886.P4398859510646785847

`A108888(∑[2*n]%(comp[∑[n+1]]+1))`
-/

namespace A108886.P4398859510646785847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108888 ((∑ j ∈ Finset.range (n + 1), f1 j) % (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + 1))

end

end A108886.P4398859510646785847

/-! ## A108886.P13278162137212085466

`A108888(∑[char[∑[n]]]²-n-1)`
-/

namespace A108886.P13278162137212085466
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108888 ((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ) - 1).toNat

end

end A108886.P13278162137212085466

/-!
# A108887: Mirror image of triangle A108885.

The programs for A108887, there is no canonical definition to state claims against.
-/

/-! ## A108887.P3315877999797519772

`A108885(∑[2*n]%comp[∑[n]])`
-/

namespace A108887.P3315877999797519772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108885 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A108887.P3315877999797519772

/-!
# A108888: Mirror image of triangle A108886.

The programs for A108888, there is no canonical definition to state claims against.
-/

/-! ## A108888.P2434452650151094638

`A108886(∑[2*n]%(comp[∑[n+1]]+1))`
-/

namespace A108888.P2434452650151094638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108886 ((∑ j ∈ Finset.range (n + 1), f1 j) % (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + 1))

end

end A108888.P2434452650151094638

/-! ## A108888.P5614168870389235838

`A108886(∑[char[∑[n]]]²-n-1)`
-/

namespace A108888.P5614168870389235838
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108886 ((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ) - 1).toNat

end

end A108888.P5614168870389235838

/-! ## A108888.P9487585334929205691

`A394776(A193607(n))`
-/

namespace A108888.P9487585334929205691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394776 (A193607 n).toNat

end

end A108888.P9487585334929205691

/-! ## A108888.P14156138157166880016

`A338480(A361616(n))`
-/

namespace A108888.P14156138157166880016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338480 (A361616 n).toNat

end

end A108888.P14156138157166880016

/-! ## A108888.P10030601765251528985

`A059806(A156953(n+1))`
-/

namespace A108888.P10030601765251528985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059806 (A156953 (n + 1)).toNat

end

end A108888.P10030601765251528985

/-!
# A108889: a(n) is n! divided by LCM of all composite numbers k such that n < k < prime(r) where prime(r-1)< n.

The programs for A108889, there is no canonical definition to state claims against.
-/

/-! ## A108889.P14731029132368381861

`lcm(A068819(n+1), A068819(A028310(n)))`
-/

namespace A108889.P14731029132368381861
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A068819 (n + 1)) (A068819 (A028310 n).toNat)

end

end A108889.P14731029132368381861

/-! ## A108889.P4898947946145895859

`A043313(n+1)!%A224577(n+1)`
-/

namespace A108889.P4898947946145895859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Nat.factorial (A043313 (n + 1)).toNat : ℤ) (A224577 (n + 1))

end

end A108889.P4898947946145895859

/-! ## A108889.P5264092790095062001

`A000010(A055487(n+1))%A224577(n+1)`
-/

namespace A108889.P5264092790095062001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000010 (A055487 (n + 1)).toNat) (A224577 (n + 1))

end

end A108889.P5264092790095062001

/-! ## A108889.P14926978526403269457

`A000142(n+1)%A003327(A290890(n+3))`
-/

namespace A108889.P14926978526403269457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000142 (n + 1)) (A003327 (A290890 (n + 3)).toNat)

end

end A108889.P14926978526403269457

/-!
# A108890: a(n) = floor(Product_{k=1..n} (Sum_{j=1..k} 1/j)).

The programs for A108890, the canonical program `A108890.P7012726143474297119` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108890 has offset 1).

The definition of A108890 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 152 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108890.P7012726143474297119

`floor(∏[∑[1/(n+1)]])`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108890

/-- `floor(∏[∑[1/(n+1)]])` -/
def P7012726143474297119.Spec : Prop :=
  ∀ n, P7012726143474297119.a n = A108890 (n + 1)

theorem P7012726143474297119.correct : P7012726143474297119.Spec := by
  intro n
  simp only [A108890, Nat.add_sub_cancel]

end A108890

/-! ## A108890.P13298682743682216077

`ceil(∏[∑[1/(n+1)]]-(1-A000007(n)))`
-/

namespace A108890.P13298682743682216077
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∏ j ∈ Finset.range (n + 1), f1 j - (1 - A000007 n : ℚ)⌉

end

end A108890.P13298682743682216077

namespace A108890

/-- `ceil(∏[∑[1/(n+1)]]-(1-A000007(n)))` -/
def P13298682743682216077.Spec : Prop :=
  ∀ n, P13298682743682216077.a n = A108890 (n + 1)

end A108890

/-! ## A108890.P7586833545783120365

`A188222(A073188(n!))`
-/

namespace A108890.P7586833545783120365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188222 (A073188 (Nat.factorial n)).toNat

end

end A108890.P7586833545783120365

namespace A108890

/-- `A188222(A073188(n!))` -/
def P7586833545783120365.Spec : Prop :=
  ∀ n, P7586833545783120365.a n = A108890 (n + 1)

end A108890

/-! ## A108890.P4247222367668877383

`A324965(A246657(n+1))`
-/

namespace A108890.P4247222367668877383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324965 (A246657 (n + 1)).toNat

end

end A108890.P4247222367668877383

namespace A108890

/-- `A324965(A246657(n+1))` -/
def P4247222367668877383.Spec : Prop :=
  ∀ n, P4247222367668877383.a n = A108890 (n + 1)

end A108890

/-!
# A108891: Triangle read by rows: T(n,k) = number of Schroeder (or royal) n-paths (A006318) containing k returns to the diagonal y=x. (A northeast step lying on y=x contributes a return.)

The programs for A108891, the canonical program `A108891.P1859047118743160518` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108891 has offset 1).

The definition of A108891 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A104219, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A108891.P1859047118743160518

`A104219(C(row(n)+1, 2)+col(n))*2^(col(n)+1)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A108891

/-- `A104219(C(row(n)+1, 2)+col(n))*2^(col(n)+1)` -/
def P1859047118743160518.Spec : Prop :=
  ∀ n, P1859047118743160518.a n = A108891 (n + 1)

theorem P1859047118743160518.correct : P1859047118743160518.Spec := by
  intro n
  simp only [A108891, Nat.add_sub_cancel]

end A108891

/-! ## A108891.P16180794621397955689

`A172040(comp[∑[n]])`
-/

namespace A108891.P16180794621397955689
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172040 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A108891.P16180794621397955689

namespace A108891

/-- `A172040(comp[∑[n]])` -/
def P16180794621397955689.Spec : Prop :=
  ∀ n, P16180794621397955689.a n = A108891 (n + 1)

end A108891

/-! ## A108891.P13145982626220212631

`2*A059268(n)*A104219(n)`
-/

namespace A108891.P13145982626220212631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A059268 n * A104219 n)

end

end A108891.P13145982626220212631

namespace A108891

/-- `2*A059268(n)*A104219(n)` -/
def P13145982626220212631.Spec : Prop :=
  ∀ n, P13145982626220212631.a n = A108891 (n + 1)

end A108891

/-! ## A108891.P10543079728568727545

`A000079(A002260(n+1))*A104219(n)`
-/

namespace A108891.P10543079728568727545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002260 (n + 1)).toNat * A104219 n

end

end A108891.P10543079728568727545

namespace A108891

/-- `A000079(A002260(n+1))*A104219(n)` -/
def P10543079728568727545.Spec : Prop :=
  ∀ n, P10543079728568727545.a n = A108891 (n + 1)

end A108891

/-! ## A108891.P9560220119597133324

`filter[A172040(n), A178226(#)]`
-/

namespace A108891.P9560220119597133324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A178226 (f1 j).toNat = 1) n)

end

end A108891.P9560220119597133324

namespace A108891

/-- `filter[A172040(n), A178226(#)]` -/
def P9560220119597133324.Spec : Prop :=
  ∀ n, P9560220119597133324.a n = A108891 (n + 1)

end A108891

/-!
# A108893: Difference of primes pairs alternating between form 4k+3 and 4k+1.

The programs for A108893, there is no canonical definition to state claims against.
-/

/-! ## A108893.P6441559762919409756

`A108811(2*(n+1))-A108811(2*(n+1)-1)`
-/

namespace A108893.P6441559762919409756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108811 (2 * (n + 1)) - A108811 (2 * (n + 1) - 1)

end

end A108893.P6441559762919409756

/-! ## A108893.P10881403898647168601

`A013632(A108811(2*n+1))`
-/

namespace A108893.P10881403898647168601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013632 (A108811 (2 * n + 1)).toNat

end

end A108893.P10881403898647168601

/-!
# A108895: Partial sums of quadruple factorial numbers n!!!! (A007662).

The programs for A108895, the canonical program `A108895.P947162871926629099` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108895 has offset 0).

The definition of A108895 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108895.P947162871926629099

`∑[a(n-4)*n]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108895

/-- `∑[a(n-4)*n]` -/
def P947162871926629099.Spec : Prop :=
  ∀ n, (P947162871926629099.a n : ℤ) = A108895 n

theorem P947162871926629099.correct : P947162871926629099.Spec := by
  intro n
  simp only [A108895]

end A108895

/-! ## A108895.P16760214636039797713

`∑[a(n-4)/n^(-1)]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3`
-/

namespace A108895.P16760214636039797713
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 2, 3] fun n f1 =>
  f1 (n - 4) / (n : ℚ) ^ (-1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108895.P16760214636039797713

namespace A108895

/-- `∑[a(n-4)/n^(-1)]` -/
def P16760214636039797713.Spec : Prop :=
  ∀ n, P16760214636039797713.a n = (A108895 n : ℚ)

end A108895

/-! ## A108895.P13092785471902826022

`∑[A007662(n)]`
-/

namespace A108895.P13092785471902826022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007662 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108895.P13092785471902826022

namespace A108895

/-- `∑[A007662(n)]` -/
def P13092785471902826022.Spec : Prop :=
  ∀ n, P13092785471902826022.a n = A108895 n

end A108895

/-! ## A108895.P1122468028567720373

`A007662(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A108895.P1122468028567720373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007662 n + a (A023443 n).toNat

end

end A108895.P1122468028567720373

namespace A108895

/-- `A007662(n)+a(A023443(n))` -/
def P1122468028567720373.Spec : Prop :=
  ∀ n, P1122468028567720373.a n = A108895 n

end A108895

/-! ## A108895.P13527564043799894719

`a(n-1)+A007662(n)+A000038(n)` with `a(0)=1`
-/

namespace A108895.P13527564043799894719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A007662 n + A000038 n)

end

end A108895.P13527564043799894719

namespace A108895

/-- `a(n-1)+A007662(n)+A000038(n)` -/
def P13527564043799894719.Spec : Prop :=
  ∀ n, P13527564043799894719.a n = A108895 n

end A108895

/-! ## A108895.P9146461902559218962

`∑[A129116(∑[n+3])]-1`
-/

namespace A108895.P9146461902559218962
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129116 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A108895.P9146461902559218962

namespace A108895

/-- `∑[A129116(∑[n+3])]-1` -/
def P9146461902559218962.Spec : Prop :=
  ∀ n, P9146461902559218962.a n = A108895 n

end A108895

/-!
# A108896: Numbers whose outer two digits are 9's and inner digits are 4's.

The programs for A108896, the canonical program `A108896.P15817423521923956197` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108896 has offset 1).

The definition of A108896 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108896.P15817423521923956197

`ogf((949-990x)/(1-11x+10x^2))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108896

/-- `ogf((949-990x)/(1-11x+10x^2))` -/
def P15817423521923956197.Spec : Prop :=
  ∀ n, P15817423521923956197.a n = A108896 (n + 1)

theorem P15817423521923956197.correct : P15817423521923956197.Spec := by
  intro n
  simp only [A108896, Nat.add_sub_cancel]

end A108896

/-! ## A108896.P787888586830855368

`9*10^(n+2)+9+40*(10^(n+1)-1)/9`
-/

namespace A108896.P787888586830855368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * 10 ^ (n + 2) + 9 : ℚ) + (40 * ((10 ^ (n + 1) : ℤ) - 1) : ℚ) / 9

end

end A108896.P787888586830855368

namespace A108896

/-- `9*10^(n+2)+9+40*(10^(n+1)-1)/9` -/
def P787888586830855368.Spec : Prop :=
  ∀ n, P787888586830855368.a n = (A108896 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P787888586830855368.correct : P787888586830855368.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108896, Nat.add_sub_cancel, A108896.P787888586830855368.a, A108896.P15817423521923956197.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A108896

/-! ## A108896.P406611887363733440

`A284973(A081808(n+1))`
-/

namespace A108896.P406611887363733440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284973 (A081808 (n + 1)).toNat

end

end A108896.P406611887363733440

namespace A108896

/-- `A284973(A081808(n+1))` -/
def P406611887363733440.Spec : Prop :=
  ∀ n, P406611887363733440.a n = A108896 (n + 1)

end A108896

/-!
# A108897: Numbers k such that 60*k^2 + 30*k - 30 +- 1 is a twin prime pair.

The programs for A108897, there is no canonical definition to state claims against.
-/

/-! ## A108897.P11338297755434682272

`∑[A242746(∏[A065648(n)])]`
-/

namespace A108897.P11338297755434682272
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065648 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242746 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108897.P11338297755434682272

/-! ## A108897.P2848713603373777545

`∑[A265019(A051767(n+1))]`
-/

namespace A108897.P2848713603373777545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265019 (A051767 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108897.P2848713603373777545

/-! ## A108897.P16792672103789785150

`∑[A325640(A325373(3*n+2))]`
-/

namespace A108897.P16792672103789785150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325640 (A325373 (3 * n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108897.P16792672103789785150

/-! ## A108897.P2941109264354935376

`lt[A171013(A195849(n)), A375018(n+1)]`
-/

namespace A108897.P2941109264354935376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171013 (A195849 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375018 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A108897.P2941109264354935376

/-! ## A108897.P9238788186135832919

`lt[A171013(A195849(n)), A066417(n+3)]`
-/

namespace A108897.P9238788186135832919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171013 (A195849 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066417 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A108897.P9238788186135832919

/-!
# A108898: a(n+3) = 3*a(n+2) - 2*a(n), a(0) = -1, a(1) = 1, a(2) = 3.

The programs for A108898, the canonical program `A108898.P15159264365950637402` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108898 has offset 0).

The definition of A108898 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108898.P12807623111298703877

`ogf((-1+4x)/(1-3x+2x^3))`
-/

namespace A108898.P12807623111298703877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 4] [1, -3, 0, 2] n

end

end A108898.P12807623111298703877

namespace A108898

/-- `ogf((-1+4x)/(1-3x+2x^3))` -/
def P12807623111298703877.Spec : Prop :=
  ∀ n, P12807623111298703877.a n = A108898 n

/-- Found by the tactic `generating_function`. -/
theorem P12807623111298703877.correct : P12807623111298703877.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108898, Nat.add_sub_cancel, A108898.P12807623111298703877.a, A108898.P15159264365950637402.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A108898

/-! ## A108898.P15159264365950637402

`3*a(n-1)-2*a(n-3)` with `a(0)=-1, a(1)=1, a(2)=3`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108898

/-- `3*a(n-1)-2*a(n-3)` -/
def P15159264365950637402.Spec : Prop :=
  ∀ n, P15159264365950637402.a n = A108898 n

theorem P15159264365950637402.correct : P15159264365950637402.Spec := by
  intro n
  simp only [A108898]

end A108898

/-! ## A108898.P17266516716127434548

`A028860(n+2)-1`
-/

namespace A108898.P17266516716127434548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028860 (n + 2) - 1

end

end A108898.P17266516716127434548

namespace A108898

/-- `A028860(n+2)-1` -/
def P17266516716127434548.Spec : Prop :=
  ∀ n, P17266516716127434548.a n = A108898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17266516716127434548.correct : P17266516716127434548.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108898] [A108898.P17266516716127434548.a, A108898.P15159264365950637402.a] [A028860, A028860.P5485938680263245250.a]

end A108898

/-! ## A108898.P8348939752672672064

`∑[2*(a(n-1)+a(n-2))]` with `a(0)=-1, a(1)=2`
-/

namespace A108898.P8348939752672672064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 2] fun n f1 =>
  2 * (f1 (n - 1) + f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108898.P8348939752672672064

namespace A108898

/-- `∑[2*(a(n-1)+a(n-2))]` -/
def P8348939752672672064.Spec : Prop :=
  ∀ n, P8348939752672672064.a n = A108898 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8348939752672672064.correct : P8348939752672672064.Spec := by
  sequence_tactic Tactics.keepers_merged [A108898] [A108898.P8348939752672672064.f1, A108898.P8348939752672672064.a, A108898.P15159264365950637402.a] []

end A108898

/-! ## A108898.P3119156987697311926

`2*(a(n-1)+a(n-2))+3` with `a(0)=-1, a(1)=1`
-/

namespace A108898.P3119156987697311926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 1] fun n a =>
  2 * (a (n - 1) + a (n - 2)) + 3

end

end A108898.P3119156987697311926

namespace A108898

/-- `2*(a(n-1)+a(n-2))+3` -/
def P3119156987697311926.Spec : Prop :=
  ∀ n, P3119156987697311926.a n = A108898 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3119156987697311926.correct : P3119156987697311926.Spec := by
  sequence_tactic Tactics.keepers_merged [A108898] [A108898.P3119156987697311926.a, A108898.P15159264365950637402.a] []

end A108898

/-! ## A108898.P947331290155687629

`∑[a(n-1)+a(n-2)+a(n-1)+a(n-2)]` with `a(0)=-1, a(1)=2`
-/

namespace A108898.P947331290155687629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 2] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + (f1 (n - 1) + f1 (n - 2)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108898.P947331290155687629

namespace A108898

/-- `∑[a(n-1)+a(n-2)+a(n-1)+a(n-2)]` -/
def P947331290155687629.Spec : Prop :=
  ∀ n, P947331290155687629.a n = A108898 n

/-- Found by the tactic `keepers_merged`. -/
theorem P947331290155687629.correct : P947331290155687629.Spec := by
  sequence_tactic Tactics.keepers_merged [A108898] [A108898.P947331290155687629.f1, A108898.P947331290155687629.a, A108898.P15159264365950637402.a] []

end A108898

/-! ## A108898.P13858084994725719525

`Δ[A052948(n)]-1`
-/

namespace A108898.P13858084994725719525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052948 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A108898.P13858084994725719525

namespace A108898

/-- `Δ[A052948(n)]-1` -/
def P13858084994725719525.Spec : Prop :=
  ∀ n, P13858084994725719525.a n = A108898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13858084994725719525.correct : P13858084994725719525.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108898] [A108898.P13858084994725719525.f1, A108898.P13858084994725719525.a, A108898.P15159264365950637402.a] [A052948, A052948.P9538583579706595128.a]

end A108898

/-! ## A108898.P10037408642589776124

`A293007(n+1)-1`
-/

namespace A108898.P10037408642589776124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293007 (n + 1) - 1

end

end A108898.P10037408642589776124

namespace A108898

/-- `A293007(n+1)-1` -/
def P10037408642589776124.Spec : Prop :=
  ∀ n, P10037408642589776124.a n = A108898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10037408642589776124.correct : P10037408642589776124.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108898] [A108898.P10037408642589776124.a, A108898.P15159264365950637402.a] [A293007, A293007.P2874444190022530406.a]

end A108898

/-! ## A108898.P11700728057894506105

`2*A002605(n)-1`
-/

namespace A108898.P11700728057894506105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002605 n - 1

end

end A108898.P11700728057894506105

namespace A108898

/-- `2*A002605(n)-1` -/
def P11700728057894506105.Spec : Prop :=
  ∀ n, P11700728057894506105.a n = A108898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11700728057894506105.correct : P11700728057894506105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108898] [A108898.P11700728057894506105.a, A108898.P15159264365950637402.a] [A002605, A002605.P4908228614026404610.a]

end A108898

/-! ## A108898.P8608962629484115779

`abs(1-A077917(n))-1`
-/

namespace A108898.P8608962629484115779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A077917 n| - 1

end

end A108898.P8608962629484115779

namespace A108898

/-- `abs(1-A077917(n))-1` -/
def P8608962629484115779.Spec : Prop :=
  ∀ n, P8608962629484115779.a n = A108898 n

end A108898

/-! ## A108898.P11633249488480939783

`2*A160444(2*n+1)-1`
-/

namespace A108898.P11633249488480939783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A160444 (2 * n + 1) - 1

end

end A108898.P11633249488480939783

namespace A108898

/-- `2*A160444(2*n+1)-1` -/
def P11633249488480939783.Spec : Prop :=
  ∀ n, P11633249488480939783.a n = A108898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11633249488480939783.correct : P11633249488480939783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108898] [A108898.P11633249488480939783.a, A108898.P15159264365950637402.a] [A160444, A160444.P2044926504439289589.a]

end A108898

/-! ## A108898.P10231536993829308403

`2*A160572(2*(n+1))-1`
-/

namespace A108898.P10231536993829308403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A160572 (2 * (n + 1)) - 1

end

end A108898.P10231536993829308403

namespace A108898

/-- `2*A160572(2*(n+1))-1` -/
def P10231536993829308403.Spec : Prop :=
  ∀ n, P10231536993829308403.a n = A108898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10231536993829308403.correct : P10231536993829308403.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108898] [A108898.P10231536993829308403.a, A108898.P15159264365950637402.a] [A160572, A160572.P1110752825214206468.a]

end A108898

/-! ## A108898.P5287265314277068239

`A005666(n)-A026150(n)`
-/

namespace A108898.P5287265314277068239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005666 n - A026150 n

end

end A108898.P5287265314277068239

namespace A108898

/-- `A005666(n)-A026150(n)` -/
def P5287265314277068239.Spec : Prop :=
  ∀ n, P5287265314277068239.a n = A108898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5287265314277068239.correct : P5287265314277068239.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108898] [A108898.P5287265314277068239.a, A108898.P15159264365950637402.a] [A005666, A005666.P9289590962323084017.a, A026150, A026150.P9924932656140297593.a]

end A108898

/-! ## A108898.P17599459784430792125

`A152035(n)-A054977(n)`
-/

namespace A108898.P17599459784430792125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152035 n - A054977 n

end

end A108898.P17599459784430792125

namespace A108898

/-- `A152035(n)-A054977(n)` -/
def P17599459784430792125.Spec : Prop :=
  ∀ n, P17599459784430792125.a n = A108898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17599459784430792125.correct : P17599459784430792125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108898] [A108898.P17599459784430792125.a, A108898.P15159264365950637402.a] [A054977, A054977.P14182425161666618402.a, A152035, A152035.P4361442551587740597.a]

end A108898

/-! ## A108898.P17832420721433363903

`∑[A028860(n)+A002605(n)]`
-/

namespace A108898.P17832420721433363903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028860 n + A002605 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108898.P17832420721433363903

namespace A108898

/-- `∑[A028860(n)+A002605(n)]` -/
def P17832420721433363903.Spec : Prop :=
  ∀ n, P17832420721433363903.a n = A108898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17832420721433363903.correct : P17832420721433363903.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108898] [A108898.P17832420721433363903.f1, A108898.P17832420721433363903.a, A108898.P15159264365950637402.a] [A002605, A002605.P4908228614026404610.a, A028860, A028860.P5485938680263245250.a]

end A108898

/-! ## A108898.P18382494131525619924

`∑[A083337(n)-A026150(n)]`
-/

namespace A108898.P18382494131525619924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083337 n - A026150 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108898.P18382494131525619924

namespace A108898

/-- `∑[A083337(n)-A026150(n)]` -/
def P18382494131525619924.Spec : Prop :=
  ∀ n, P18382494131525619924.a n = A108898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18382494131525619924.correct : P18382494131525619924.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108898] [A108898.P18382494131525619924.f1, A108898.P18382494131525619924.a, A108898.P15159264365950637402.a] [A026150, A026150.P9924932656140297593.a, A083337, A083337.P3424264278947881640.a]

end A108898

/-! ## A108898.P13192570448779950922

`A028859(n)-(A026150(n)+1)`
-/

namespace A108898.P13192570448779950922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028859 n - (A026150 n + 1)

end

end A108898.P13192570448779950922

namespace A108898

/-- `A028859(n)-(A026150(n)+1)` -/
def P13192570448779950922.Spec : Prop :=
  ∀ n, P13192570448779950922.a n = A108898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13192570448779950922.correct : P13192570448779950922.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108898] [A108898.P13192570448779950922.a, A108898.P15159264365950637402.a] [A026150, A026150.P9924932656140297593.a, A028859, A028859.P2844454633362135006.a]

end A108898

/-! ## A108898.P9042128278756832971

`A083337(n)-(A002605(n)+1)`
-/

namespace A108898.P9042128278756832971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083337 n - (A002605 n + 1)

end

end A108898.P9042128278756832971

namespace A108898

/-- `A083337(n)-(A002605(n)+1)` -/
def P9042128278756832971.Spec : Prop :=
  ∀ n, P9042128278756832971.a n = A108898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9042128278756832971.correct : P9042128278756832971.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108898] [A108898.P9042128278756832971.a, A108898.P15159264365950637402.a] [A002605, A002605.P4908228614026404610.a, A083337, A083337.P3424264278947881640.a]

end A108898

/-! ## A108898.P8052054205819231811

`A152035(n)-(A000007(n)+1)`
-/

namespace A108898.P8052054205819231811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152035 n - (A000007 n + 1)

end

end A108898.P8052054205819231811

namespace A108898

/-- `A152035(n)-(A000007(n)+1)` -/
def P8052054205819231811.Spec : Prop :=
  ∀ n, P8052054205819231811.a n = A108898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8052054205819231811.correct : P8052054205819231811.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108898] [A108898.P8052054205819231811.a, A108898.P15159264365950637402.a] [A000007, A000007.P6599383543502402472.a, A152035, A152035.P4361442551587740597.a]

end A108898

/-! ## A108898.P9476367033585257239

`A127864(n)-(A033999(n)+1)`
-/

namespace A108898.P9476367033585257239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127864 n - (A033999 n + 1)

end

end A108898.P9476367033585257239

namespace A108898

/-- `A127864(n)-(A033999(n)+1)` -/
def P9476367033585257239.Spec : Prop :=
  ∀ n, P9476367033585257239.a n = A108898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9476367033585257239.correct : P9476367033585257239.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108898] [A108898.P9476367033585257239.a, A108898.P15159264365950637402.a] [A033999, A033999.P17703899380244199787.a, A127864, A127864.P7148161554614555788.a]

end A108898

/-!
# A108899: Numbers k such that 11*k + 2357 is prime.

The programs for A108899, there is no canonical definition to state claims against.
-/

/-! ## A108899.P6507973572858155817

`eq[A237649(n+1), A262045(A002618(n+1))]`
-/

namespace A108899.P6507973572858155817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237649 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262045 (A002618 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108899.P6507973572858155817

