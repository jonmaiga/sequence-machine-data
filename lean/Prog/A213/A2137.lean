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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
# A213700: Half the number of 5X5 0..n symmetric arrays with no 2X2 subblock summing to 2n.

The programs for A213700, there is no canonical definition to state claims against.
-/

/-! ## A213700.P18211952633276096246

`A213697(A141214(n)+7)`
-/

namespace A213700.P18211952633276096246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213697 (A141214 n + 7).toNat

end

end A213700.P18211952633276096246

/-!
# A213701: Half the number of 6X6 0..n symmetric arrays with no 2X2 subblock summing to 2n.

The programs for A213701, there is no canonical definition to state claims against.
-/

/-! ## A213701.P12725567980680445701

`A213697(A167499(n+3))`
-/

namespace A213701.P12725567980680445701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213697 (A167499 (n + 3)).toNat

end

end A213701.P12725567980680445701

/-!
# A213702: Half the number of 7X7 0..n symmetric arrays with no 2X2 subblock summing to 2n.

The programs for A213702, there is no canonical definition to state claims against.
-/

/-! ## A213702.P10162120204814684191

`A213697(A166136(n+4))`
-/

namespace A213702.P10162120204814684191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213697 (A166136 (n + 4)).toNat

end

end A213702.P10162120204814684191

/-!
# A213704: Catalan Unranking function U(size,rank) for totally balanced binary strings (converted to decimal). Each row 'size' of an array lists all A000108(size) such items in standard lexicographic order, followed by an infinite number of zeros.

The programs for A213704, there is no canonical definition to state claims against.
-/

/-! ## A213704.P18187612520866425240

`A351690(n+1)%A345918(A208918(n+1))`
-/

namespace A213704.P18187612520866425240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A351690 (n + 1)) (A345918 (A208918 (n + 1)).toNat)

end

end A213704.P18187612520866425240

/-! ## A213704.P7285415319763810141

`A258651(n)*A339822(A015519(n))`
-/

namespace A213704.P7285415319763810141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258651 n * A339822 (A015519 n).toNat

end

end A213704.P7285415319763810141

/-! ## A213704.P14497014421065796440

`A277536(n)*A317056(A274676(n+1))`
-/

namespace A213704.P14497014421065796440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277536 n * A317056 (A274676 (n + 1)).toNat

end

end A213704.P14497014421065796440

/-! ## A213704.P13700879229226755260

`A268383(3*n+1)*A268389(A268419(n+1))`
-/

namespace A213704.P13700879229226755260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268383 (3 * n + 1) * A268389 (A268419 (n + 1)).toNat

end

end A213704.P13700879229226755260

/-!
# A213705: a(n)=n if n <= 3, otherwise a(n) = A007477(n-1) + A007477(n).

The programs for A213705, the canonical program `A213705.P8111567008802824465` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213705 has offset 1).

The definition of A213705 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 274 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213705.P8111567008802824465

`A007477(n+1)+A007477(n)-A000007(n)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A213705

/-- `A007477(n+1)+A007477(n)-A000007(n)` -/
def P8111567008802824465.Spec : Prop :=
  ∀ n, P8111567008802824465.a n = A213705 (n + 1)

theorem P8111567008802824465.correct : P8111567008802824465.Spec := by
  intro n
  simp only [A213705, Nat.add_sub_cancel]

end A213705

/-! ## A213705.P6797757509323608445

`A007477(n+1)+A007477(n)%A007477(n+2)`
-/

namespace A213705.P6797757509323608445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007477 (n + 1) + Int.tmod (A007477 n) (A007477 (n + 2))

end

end A213705.P6797757509323608445

namespace A213705

/-- `A007477(n+1)+A007477(n)%A007477(n+2)` -/
def P6797757509323608445.Spec : Prop :=
  ∀ n, P6797757509323608445.a n = A213705 (n + 1)

end A213705

/-! ## A213705.P16246218584819821322

`A007477(n+1)+A007477(n)%A000302(n)`
-/

namespace A213705.P16246218584819821322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007477 (n + 1) + Int.tmod (A007477 n) (A000302 n)

end

end A213705.P16246218584819821322

namespace A213705

/-- `A007477(n+1)+A007477(n)%A000302(n)` -/
def P16246218584819821322.Spec : Prop :=
  ∀ n, P16246218584819821322.a n = A213705 (n + 1)

end A213705

/-! ## A213705.P2864370911274478049

`A024417(A275864(n+1)+1)`
-/

namespace A213705.P2864370911274478049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A275864 (n + 1) + 1).toNat

end

end A213705.P2864370911274478049

namespace A213705

/-- `A024417(A275864(n+1)+1)` -/
def P2864370911274478049.Spec : Prop :=
  ∀ n, P2864370911274478049.a n = A213705 (n + 1)

end A213705

/-! ## A213705.P5089341250786329695

`A352629(A185063(2*n+1))+floor(2^(n-1))`
-/

namespace A213705.P5089341250786329695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352629 (A185063 (2 * n + 1)).toNat + ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

end

end A213705.P5089341250786329695

namespace A213705

/-- `A352629(A185063(2*n+1))+floor(2^(n-1))` -/
def P5089341250786329695.Spec : Prop :=
  ∀ n, P5089341250786329695.a n = A213705 (n + 1)

end A213705

/-!
# A213706: Partial sums of A071542.

The programs for A213706, the canonical program `A213706.P17260508495557102754` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213706 has offset 0).

The definition of A213706 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213706.P17260508495557102754

`a(n-1)+A071542(n)` with `a(0)=0`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A213706

/-- `a(n-1)+A071542(n)` -/
def P17260508495557102754.Spec : Prop :=
  ∀ n, P17260508495557102754.a n = A213706 n

theorem P17260508495557102754.correct : P17260508495557102754.Spec := by
  intro n
  simp only [A213706]

end A213706

/-! ## A213706.P16621594529062308728

`∑[A071542(n)]`
-/

namespace A213706.P16621594529062308728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071542 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213706.P16621594529062308728

namespace A213706

/-- `∑[A071542(n)]` -/
def P16621594529062308728.Spec : Prop :=
  ∀ n, P16621594529062308728.a n = A213706 n

end A213706

/-! ## A213706.P16227956781201002363

`A213707(n)-n`
-/

namespace A213706.P16227956781201002363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213707 n - (n : ℤ)

end

end A213706.P16227956781201002363

namespace A213706

/-- `A213707(n)-n` -/
def P16227956781201002363.Spec : Prop :=
  ∀ n, P16227956781201002363.a n = A213706 n

/-- Found by the tactic `unfold_references`. -/
theorem P16227956781201002363.correct : P16227956781201002363.Spec := by
  intro n
  simp only [A213706, Nat.add_sub_cancel, A213706.P16227956781201002363.a, A213706.P17260508495557102754.a, A071542, A071542.P16885098736669888413.a, A213707, A213707.P7878863599904127051.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A213706

/-! ## A213706.P7407704255722222510

`∑[fp[A213708(n+1)]]`
-/

namespace A213706.P7407704255722222510
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213708 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213706.P7407704255722222510

namespace A213706

/-- `∑[fp[A213708(n+1)]]` -/
def P7407704255722222510.Spec : Prop :=
  ∀ n, (P7407704255722222510.a n : ℤ) = A213706 n

end A213706

/-! ## A213706.P2930560278911374358

`∑[1+a(A011371(n))]` with `a(0)=0`
-/

namespace A213706.P2930560278911374358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  1 + f1 (A011371 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213706.P2930560278911374358

namespace A213706

/-- `∑[1+a(A011371(n))]` -/
def P2930560278911374358.Spec : Prop :=
  ∀ n, (P2930560278911374358.a n : ℤ) = A213706 n

end A213706

/-! ## A213706.P17978199554487036249

`∑[∑[char[A173601(n)+1]]]`
-/

namespace A213706.P17978199554487036249
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173601 n + 1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213706.P17978199554487036249

namespace A213706

/-- `∑[∑[char[A173601(n)+1]]]` -/
def P17978199554487036249.Spec : Prop :=
  ∀ n, (P17978199554487036249.a n : ℤ) = A213706 n

end A213706

/-! ## A213706.P2125685364066578015

`∑[a(n-A000120(n))+1]` with `a(0)=0`
-/

namespace A213706.P2125685364066578015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ((n : ℤ) - A000120 n).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213706.P2125685364066578015

namespace A213706

/-- `∑[a(n-A000120(n))+1]` -/
def P2125685364066578015.Spec : Prop :=
  ∀ n, (P2125685364066578015.a n : ℤ) = A213706 n

end A213706

/-! ## A213706.P3529860061938831141

`∑[a(A005187(n)-n)+1]` with `a(0)=0`
-/

namespace A213706.P3529860061938831141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (A005187 n - (n : ℤ)).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213706.P3529860061938831141

namespace A213706

/-- `∑[a(A005187(n)-n)+1]` -/
def P3529860061938831141.Spec : Prop :=
  ∀ n, (P3529860061938831141.a n : ℤ) = A213706 n

end A213706

/-! ## A213706.P220739586337574185

`eq[0, A218254(n)]-n`
-/

namespace A213706.P220739586337574185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218254 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - (n : ℤ)

end

end A213706.P220739586337574185

namespace A213706

/-- `eq[0, A218254(n)]-n` -/
def P220739586337574185.Spec : Prop :=
  ∀ n, P220739586337574185.a n = A213706 n

end A213706

/-! ## A213706.P11515187074764064862

`∑[a(val(n!, 2))+1]` with `a(0)=0`
-/

namespace A213706.P11515187074764064862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (SequenceMachineLib.valuation (Nat.factorial n) 2) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213706.P11515187074764064862

namespace A213706

/-- `∑[a(val(n!, 2))+1]` -/
def P11515187074764064862.Spec : Prop :=
  ∀ n, (P11515187074764064862.a n : ℤ) = A213706 n

end A213706

/-!
# A213707: Positions of zeros in A218254.

The programs for A213707, the canonical program `A213707.P7878863599904127051` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213707 has offset 0).

The definition of A213707 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213707.P7878863599904127051

`n+A213706(n)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A213707

/-- `n+A213706(n)` -/
def P7878863599904127051.Spec : Prop :=
  ∀ n, P7878863599904127051.a n = A213707 n

theorem P7878863599904127051.correct : P7878863599904127051.Spec := by
  intro n
  simp only [A213707]

end A213707

/-! ## A213707.P4992810464705949754

`∑[A071542(n)]+n`
-/

namespace A213707.P4992810464705949754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071542 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A213707.P4992810464705949754

namespace A213707

/-- `∑[A071542(n)]+n` -/
def P4992810464705949754.Spec : Prop :=
  ∀ n, P4992810464705949754.a n = A213707 n

end A213707

/-! ## A213707.P13209199169817559337

`∑[1+a(A011371(n))]-1` with `a(0)=1`
-/

namespace A213707.P13209199169817559337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  1 + f1 (A011371 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A213707.P13209199169817559337

namespace A213707

/-- `∑[1+a(A011371(n))]-1` -/
def P13209199169817559337.Spec : Prop :=
  ∀ n, P13209199169817559337.a n = A213707 n

end A213707

/-! ## A213707.P6827523969371764709

`∑[∑[char[A213708(1+n)]]]+n`
-/

namespace A213707.P6827523969371764709
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213708 (1 + n)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A213707.P6827523969371764709

namespace A213707

/-- `∑[∑[char[A213708(1+n)]]]+n` -/
def P6827523969371764709.Spec : Prop :=
  ∀ n, (P6827523969371764709.a n : ℤ) = A213707 n

end A213707

/-! ## A213707.P7883704216620102101

`∑[a(n-A000120(n))+1]` with `a(0)=0, a(1)=2`
-/

namespace A213707.P7883704216620102101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 ((n : ℤ) - A000120 n).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213707.P7883704216620102101

namespace A213707

/-- `∑[a(n-A000120(n))+1]` -/
def P7883704216620102101.Spec : Prop :=
  ∀ n, (P7883704216620102101.a n : ℤ) = A213707 n

end A213707

/-! ## A213707.P10708875767279361889

`∑[a(A005187(n)-n)+1]` with `a(0)=0, a(1)=2`
-/

namespace A213707.P10708875767279361889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (A005187 n - (n : ℤ)).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213707.P10708875767279361889

namespace A213707

/-- `∑[a(A005187(n)-n)+1]` -/
def P10708875767279361889.Spec : Prop :=
  ∀ n, (P10708875767279361889.a n : ℤ) = A213707 n

end A213707

/-! ## A213707.P18181961985433979326

`A213706(n)-A001489(n)`
-/

namespace A213707.P18181961985433979326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213706 n - A001489 n

end

end A213707.P18181961985433979326

namespace A213707

/-- `A213706(n)-A001489(n)` -/
def P18181961985433979326.Spec : Prop :=
  ∀ n, P18181961985433979326.a n = A213707 n

/-- Found by the tactic `unfold_references`. -/
theorem P18181961985433979326.correct : P18181961985433979326.Spec := by
  intro n
  simp only [A213707, Nat.add_sub_cancel, A213707.P18181961985433979326.a, A213707.P7878863599904127051.a, A001489, A001489.P15233530513763566776.a, A213706, A213706.P17260508495557102754.a, A071542, A071542.P16885098736669888413.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A213707

/-! ## A213707.P18226971099209268153

`eq[0, A218254(n)]`
-/

namespace A213707.P18226971099209268153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218254 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A213707.P18226971099209268153

namespace A213707

/-- `eq[0, A218254(n)]` -/
def P18226971099209268153.Spec : Prop :=
  ∀ n, (P18226971099209268153.a n : ℤ) = A213707 n

end A213707

/-! ## A213707.P7612498402687083157

`fp[A218254(n+1)]`
-/

namespace A213707.P7612498402687083157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218254 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A213707.P7612498402687083157

namespace A213707

/-- `fp[A218254(n+1)]` -/
def P7612498402687083157.Spec : Prop :=
  ∀ n, (P7612498402687083157.a n : ℤ) = A213707 n

end A213707

/-! ## A213707.P9949266495006522274

`∑[a(val(n!, 2))+1]` with `a(0)=0, a(1)=2`
-/

namespace A213707.P9949266495006522274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (SequenceMachineLib.valuation (Nat.factorial n) 2) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213707.P9949266495006522274

namespace A213707

/-- `∑[a(val(n!, 2))+1]` -/
def P9949266495006522274.Spec : Prop :=
  ∀ n, (P9949266495006522274.a n : ℤ) = A213707 n

end A213707

/-!
# A213708: a(n) is the least inverse of A071542, i.e., minimal i such that A071542(i) = n.

The programs for A213708, the canonical program `A213708.P144854664703784312` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213708 has offset 0).

The definition of A213708 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213708.P144854664703784312

`fp[A071542(n)+1]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A213708

/-- `fp[A071542(n)+1]` -/
def P144854664703784312.Spec : Prop :=
  ∀ n, (P144854664703784312.a n : ℤ) = A213708 n

theorem P144854664703784312.correct : P144854664703784312.Spec := by
  intro n
  simp only [A213708]

end A213708

/-! ## A213708.P8248262548460459118

`∑[runs[A071542(abs(n-1))]]-1`
-/

namespace A213708.P8248262548460459118
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071542 |(n : ℤ) - 1|.toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A213708.P8248262548460459118

namespace A213708

/-- `∑[runs[A071542(abs(n-1))]]-1` -/
def P8248262548460459118.Spec : Prop :=
  ∀ n, P8248262548460459118.a n = A213708 n

end A213708

/-! ## A213708.P12684714386957908732

`∑[A086876(sqrt((n-2)*n+1))]-1`
-/

namespace A213708.P12684714386957908732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086876 (SequenceMachineLib.roundAway (Real.sqrt (((n : ℤ) - 2) * (n : ℤ) + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A213708.P12684714386957908732

namespace A213708

/-- `∑[A086876(sqrt((n-2)*n+1))]-1` -/
def P12684714386957908732.Spec : Prop :=
  ∀ n, P12684714386957908732.a n = A213708 n

end A213708

/-! ## A213708.P7927006168689281637

`A173601(n)+1-A086876(n)`
-/

namespace A213708.P7927006168689281637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173601 n + (1 - A086876 n)

end

end A213708.P7927006168689281637

namespace A213708

/-- `A173601(n)+1-A086876(n)` -/
def P7927006168689281637.Spec : Prop :=
  ∀ n, P7927006168689281637.a n = A213708 n

end A213708

/-! ## A213708.P9416063174866155521

`A086876(A071542(a(n-1)))+a(n-1)` with `a(0)=0`
-/

namespace A213708.P9416063174866155521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A086876 (A071542 (a (n - 1)).toNat).toNat + a (n - 1)

end

end A213708.P9416063174866155521

namespace A213708

/-- `A086876(A071542(a(n-1)))+a(n-1)` -/
def P9416063174866155521.Spec : Prop :=
  ∀ n, P9416063174866155521.a n = A213708 n

end A213708

/-! ## A213708.P7011024422730354441

`A179016(n)-A218603(n)`
-/

namespace A213708.P7011024422730354441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179016 n - A218603 n

end

end A213708.P7011024422730354441

namespace A213708

/-- `A179016(n)-A218603(n)` -/
def P7011024422730354441.Spec : Prop :=
  ∀ n, P7011024422730354441.a n = A213708 n

end A213708

/-! ## A213708.P1679557664342160120

`∑[A213712(n)]-A218603(n)`
-/

namespace A213708.P1679557664342160120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213712 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A218603 n

end

end A213708.P1679557664342160120

namespace A213708

/-- `∑[A213712(n)]-A218603(n)` -/
def P1679557664342160120.Spec : Prop :=
  ∀ n, P1679557664342160120.a n = A213708 n

end A213708

/-! ## A213708.P8366731817924643254

`A173601(n)-(A218604(n)+A218603(n))`
-/

namespace A213708.P8366731817924643254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173601 n - (A218604 n + A218603 n)

end

end A213708.P8366731817924643254

namespace A213708

/-- `A173601(n)-(A218604(n)+A218603(n))` -/
def P8366731817924643254.Spec : Prop :=
  ∀ n, P8366731817924643254.a n = A213708 n

end A213708

/-! ## A213708.P3104388967459763142

`2*A046699(a(n-1)+1)` with `a(0)=0, a(1)=1`
-/

namespace A213708.P3104388967459763142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  2 * A046699 (a (n - 1) + 1).toNat

end

end A213708.P3104388967459763142

namespace A213708

/-- `2*A046699(a(n-1)+1)` -/
def P3104388967459763142.Spec : Prop :=
  ∀ n, P3104388967459763142.a n = A213708 n

end A213708

/-! ## A213708.P4792619808405845198

`A007843(a(n-1))` with `a(0)=0`
-/

namespace A213708.P4792619808405845198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A007843 (a (n - 1)).toNat

end

end A213708.P4792619808405845198

namespace A213708

/-- `A007843(a(n-1))` -/
def P4792619808405845198.Spec : Prop :=
  ∀ n, P4792619808405845198.a n = A213708 n

end A213708

/-!
# A213709: Number of steps to go from 2^(n+1)-1 to (2^n)-1 using the iterative process described in A071542.

The programs for A213709, the canonical program `A213709.P17085692847900461859` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213709 has offset 0).

The definition of A213709 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213709.P886375037561146910

`A218542(n)+A218543(n)`
-/

namespace A213709.P886375037561146910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218542 n + A218543 n

end

end A213709.P886375037561146910

namespace A213709

/-- `A218542(n)+A218543(n)` -/
def P886375037561146910.Spec : Prop :=
  ∀ n, P886375037561146910.a n = A213709 n

end A213709

/-! ## A213709.P2040512516816100524

`A011782(n)-A213722(n)`
-/

namespace A213709.P2040512516816100524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A213722 n

end

end A213709.P2040512516816100524

namespace A213709

/-- `A011782(n)-A213722(n)` -/
def P2040512516816100524.Spec : Prop :=
  ∀ n, P2040512516816100524.a n = A213709 n

/-- Found by the tactic `unfold_references`. -/
theorem P2040512516816100524.correct : P2040512516816100524.Spec := by
  intro n
  simp only [A213709, Nat.add_sub_cancel, A213709.P2040512516816100524.a, A213709.P17085692847900461859.a, A011782, A011782.P7461078519819856082.a, A071542, A071542.P16885098736669888413.a, A213722, A213722.P18332226970150710010.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213709

/-! ## A213709.P17085692847900461859

`A071542(2^(n+1)-1)-A071542(2^n-1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A213709

/-- `A071542(2^(n+1)-1)-A071542(2^n-1)` -/
def P17085692847900461859.Spec : Prop :=
  ∀ n, P17085692847900461859.a n = A213709 n

theorem P17085692847900461859.correct : P17085692847900461859.Spec := by
  intro n
  simp only [A213709]

end A213709

/-! ## A213709.P16346658472074276452

`∑[A226060(abs(1-n))]`
-/

namespace A213709.P16346658472074276452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226060 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213709.P16346658472074276452

namespace A213709

/-- `∑[A226060(abs(1-n))]` -/
def P16346658472074276452.Spec : Prop :=
  ∀ n, P16346658472074276452.a n = A213709 n

end A213709

/-! ## A213709.P15464449121321952731

`A226060(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A213709.P15464449121321952731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A226060 (n - 1) + a (n - 1)

end

end A213709.P15464449121321952731

namespace A213709

/-- `A226060(n-1)+a(n-1)` -/
def P15464449121321952731.Spec : Prop :=
  ∀ n, P15464449121321952731.a n = A213709 n

end A213709

/-!
# A213710: Number of steps to reach 0 when starting from 2^n and iterating the map x -> x - (number of 1's in binary representation of x): a(n) = A071542(2^n) = A218600(n)+1.

The programs for A213710, the canonical program `A213710.P973503051556971072` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213710 has offset 0).

The definition of A213710 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213710.P7861717647770693786

`1+A218600(n)`
-/

namespace A213710.P7861717647770693786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A218600 n

end

end A213710.P7861717647770693786

namespace A213710

/-- `1+A218600(n)` -/
def P7861717647770693786.Spec : Prop :=
  ∀ n, P7861717647770693786.a n = A213710 n

end A213710

/-! ## A213710.P5525165069043662107

`A218600(n)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A213710.P5525165069043662107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218600 n + 1

end

end A213710.P5525165069043662107

namespace A213710

/-- `A218600(n)+1` -/
def P5525165069043662107.Spec : Prop :=
  ∀ n, P5525165069043662107.a n = A213710 n

end A213710

/-! ## A213710.P973503051556971072

`A071542(2^n)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A213710

/-- `A071542(2^n)` -/
def P973503051556971072.Spec : Prop :=
  ∀ n, P973503051556971072.a n = A213710 n

theorem P973503051556971072.correct : P973503051556971072.Spec := by
  intro n
  simp only [A213710]

end A213710

/-! ## A213710.P7436512266072314247

`∑[A213709(abs(1-n))]`
-/

namespace A213710.P7436512266072314247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213709 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213710.P7436512266072314247

namespace A213710

/-- `∑[A213709(abs(1-n))]` -/
def P7436512266072314247.Spec : Prop :=
  ∀ n, P7436512266072314247.a n = A213710 n

end A213710

/-! ## A213710.P3698167791183740254

`A213709(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A213710.P3698167791183740254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A213709 (n - 1) + a (n - 1)

end

end A213710.P3698167791183740254

namespace A213710

/-- `A213709(n-1)+a(n-1)` -/
def P3698167791183740254.Spec : Prop :=
  ∀ n, P3698167791183740254.a n = A213710 n

end A213710

/-!
# A213711: a(n) = minimal k for which A218600(k) >= n.

The programs for A213711, the canonical program `A213711.P11839320032237234057` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213711 has offset 0).

The definition of A213711 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8728 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213711.P11839320032237234057

`fp[A213710(n)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A213711

/-- `fp[A213710(n)]` -/
def P11839320032237234057.Spec : Prop :=
  ∀ n, (P11839320032237234057.a n : ℤ) = A213711 n

theorem P11839320032237234057.correct : P11839320032237234057.Spec := by
  intro n
  simp only [A213711]

end A213711

/-! ## A213711.P16618535424638234363

`fp[A218600(n)+1]`
-/

namespace A213711.P16618535424638234363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218600 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A213711.P16618535424638234363

namespace A213711

/-- `fp[A218600(n)+1]` -/
def P16618535424638234363.Spec : Prop :=
  ∀ n, (P16618535424638234363.a n : ℤ) = A213711 n

end A213711

/-! ## A213711.P10770993072805067987

`ceil(log2(∑[A086876(n)]))`
-/

namespace A213711.P10770993072805067987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086876 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ)⌉

end

end A213711.P10770993072805067987

namespace A213711

/-- `ceil(log2(∑[A086876(n)]))` -/
def P10770993072805067987.Spec : Prop :=
  ∀ n, P10770993072805067987.a n = A213711 n

end A213711

/-! ## A213711.P5201409257167260046

`ceil(log2(A179016(n)+1))`
-/

namespace A213711.P5201409257167260046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A179016 n + 1 : ℝ)⌉

end

end A213711.P5201409257167260046

namespace A213711

/-- `ceil(log2(A179016(n)+1))` -/
def P5201409257167260046.Spec : Prop :=
  ∀ n, P5201409257167260046.a n = A213711 n

end A213711

/-! ## A213711.P6624460220538199288

`ceil(log2(A213708(n+1)))`
-/

namespace A213711.P6624460220538199288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A213708 (n + 1) : ℝ)⌉

end

end A213711.P6624460220538199288

namespace A213711

/-- `ceil(log2(A213708(n+1)))` -/
def P6624460220538199288.Spec : Prop :=
  ∀ n, P6624460220538199288.a n = A213711 n

end A213711

/-! ## A213711.P12935999988148357284

`ceil(log2(A233271(n)+1))`
-/

namespace A213711.P12935999988148357284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A233271 n + 1 : ℝ)⌉

end

end A213711.P12935999988148357284

namespace A213711

/-- `ceil(log2(A233271(n)+1))` -/
def P12935999988148357284.Spec : Prop :=
  ∀ n, P12935999988148357284.a n = A213711 n

end A213711

/-! ## A213711.P905556577896020366

`∑[char[A071542(2^n)]]`
-/

namespace A213711.P905556577896020366
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071542 (2 ^ n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213711.P905556577896020366

namespace A213711

/-- `∑[char[A071542(2^n)]]` -/
def P905556577896020366.Spec : Prop :=
  ∀ n, (P905556577896020366.a n : ℤ) = A213711 n

end A213711

/-! ## A213711.P16643835748888076320

`∑[char[∑[A213709(log2(A011782(n)))]]]`
-/

namespace A213711.P16643835748888076320
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213709 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213711.P16643835748888076320

namespace A213711

/-- `∑[char[∑[A213709(log2(A011782(n)))]]]` -/
def P16643835748888076320.Spec : Prop :=
  ∀ n, (P16643835748888076320.a n : ℤ) = A213711 n

end A213711

/-! ## A213711.P8921587531720510806

`ceil(log2(A233271(n+1)))`
-/

namespace A213711.P8921587531720510806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A233271 (n + 1) : ℝ)⌉

end

end A213711.P8921587531720510806

namespace A213711

/-- `ceil(log2(A233271(n+1)))` -/
def P8921587531720510806.Spec : Prop :=
  ∀ n, P8921587531720510806.a n = A213711 n

end A213711

/-! ## A213711.P4094836419863012789

`A029837(A179016(n)+1)`
-/

namespace A213711.P4094836419863012789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A179016 n + 1).toNat

end

end A213711.P4094836419863012789

namespace A213711

/-- `A029837(A179016(n)+1)` -/
def P4094836419863012789.Spec : Prop :=
  ∀ n, P4094836419863012789.a n = A213711 n

end A213711

/-! ## A213711.P9484193623341932601

`A007456(A173601(n)+1)`
-/

namespace A213711.P9484193623341932601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007456 (A173601 n + 1).toNat

end

end A213711.P9484193623341932601

namespace A213711

/-- `A007456(A173601(n)+1)` -/
def P9484193623341932601.Spec : Prop :=
  ∀ n, P9484193623341932601.a n = A213711 n

end A213711

/-! ## A213711.P7208440911558031018

`A000523(2*A179016(n)+1)`
-/

namespace A213711.P7208440911558031018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (2 * A179016 n + 1).toNat

end

end A213711.P7208440911558031018

namespace A213711

/-- `A000523(2*A179016(n)+1)` -/
def P7208440911558031018.Spec : Prop :=
  ∀ n, P7208440911558031018.a n = A213711 n

end A213711

/-! ## A213711.P2304246362746364606

`A070939(2*A179016(n))-1`
-/

namespace A213711.P2304246362746364606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (2 * A179016 n).toNat - 1

end

end A213711.P2304246362746364606

namespace A213711

/-- `A070939(2*A179016(n))-1` -/
def P2304246362746364606.Spec : Prop :=
  ∀ n, P2304246362746364606.a n = A213711 n

end A213711

/-! ## A213711.P3228006018313602139

`A255121(A218599(n)+n)`
-/

namespace A213711.P3228006018313602139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255121 (A218599 n + (n : ℤ)).toNat

end

end A213711.P3228006018313602139

namespace A213711

/-- `A255121(A218599(n)+n)` -/
def P3228006018313602139.Spec : Prop :=
  ∀ n, P3228006018313602139.a n = A213711 n

end A213711

/-!
# A213712: a(n) = A000120(A179016(n)).

The programs for A213712, there is no canonical definition to state claims against.
-/

/-! ## A213712.P3038930954642052467

`A000120(A179016(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A213712.P3038930954642052467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A179016 n).toNat

end

end A213712.P3038930954642052467

/-! ## A213712.P6466208913692270613

`Δ[A179016(round(sqrt(n²-n)))]`
-/

namespace A213712.P6466208913692270613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179016 (SequenceMachineLib.roundAway (Real.sqrt ((n ^ 2 : ℤ) - (n : ℤ) : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213712.P6466208913692270613

/-! ## A213712.P7991586999826020090

`A179016(n)-A179016(n-A057427(n))`
-/

namespace A213712.P7991586999826020090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179016 n - A179016 ((n : ℤ) - A057427 n).toNat

end

end A213712.P7991586999826020090

/-! ## A213712.P10018405757110843453

`A280700(A213715(n))`
-/

namespace A213712.P10018405757110843453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280700 (A213715 n).toNat

end

end A213712.P10018405757110843453

/-! ## A213712.P13351156506542037434

`A352784(A213730(n))`
-/

namespace A213712.P13351156506542037434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352784 (A213730 n).toNat

end

end A213712.P13351156506542037434

/-! ## A213712.P2409553453382101335

`A048881(2*A179016(n))`
-/

namespace A213712.P2409553453382101335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (2 * A179016 n).toNat

end

end A213712.P2409553453382101335

/-!
# A213713: Complement of A179016.

The programs for A213713, there is no canonical definition to state claims against.
-/

/-! ## A213713.P1218900473311275700

`comp[A179016(n)]`
-/

namespace A213713.P1218900473311275700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179016 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A213713.P1218900473311275700

/-! ## A213713.P15474684717341162850

`comp[A218616(n)]`
-/

namespace A213713.P15474684717341162850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218616 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A213713.P15474684717341162850

/-! ## A213713.P15389323306488880051

`lt[0, A213725(n)]`
-/

namespace A213713.P15389323306488880051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213725 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A213713.P15389323306488880051

/-! ## A213713.P14235654833329675110

`lt[0, A213726(n)]`
-/

namespace A213713.P14235654833329675110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213726 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A213713.P14235654833329675110

/-! ## A213713.P13884161274430916415

`lt[0, A213727(n)]`
-/

namespace A213713.P13884161274430916415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213727 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A213713.P13884161274430916415

/-! ## A213713.P8317291740106776169

`∪[A055938(n+1), A213717(n+1)]`
-/

namespace A213713.P8317291740106776169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055938 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A213713.P8317291740106776169

/-! ## A213713.P18112260798191239617

`eq[A000038(n)², A000038(A213725(n))]`
-/

namespace A213713.P18112260798191239617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A213725 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213713.P18112260798191239617

/-! ## A213713.P834517559383979921

`eq[A000038(n)², A000038(A213726(n))]`
-/

namespace A213713.P834517559383979921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A213726 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213713.P834517559383979921

/-! ## A213713.P791602668023423915

`A269397(A269390(A269398(n+1)))`
-/

namespace A213713.P791602668023423915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269397 (A269390 (A269398 (n + 1)).toNat).toNat

end

end A213713.P791602668023423915

/-! ## A213713.P15414239225167938228

`eq[0, A213719(n)]`
-/

namespace A213713.P15414239225167938228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213719 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A213713.P15414239225167938228

/-!
# A213714: Inverse function for injection A005187.

The programs for A213714, the canonical program `A213714.P736048023233046129` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213714 has offset 0).

The definition of A213714 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213714.P736048023233046129

`A079559(n)*(A046699(n+2)-1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A213714

/-- `A079559(n)*(A046699(n+2)-1)` -/
def P736048023233046129.Spec : Prop :=
  ∀ n, P736048023233046129.a n = A213714 n

theorem P736048023233046129.correct : P736048023233046129.Spec := by
  intro n
  simp only [A213714]

end A213714

/-! ## A213714.P9321135086242438260

`Δ[C(A046699(1+n), 2)]`
-/

namespace A213714.P9321135086242438260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A046699 (1 + n)).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A213714.P9321135086242438260

namespace A213714

/-- `Δ[C(A046699(1+n), 2)]` -/
def P9321135086242438260.Spec : Prop :=
  ∀ n, P9321135086242438260.a n = A213714 n

end A213714

/-! ## A213714.P7360696666427299622

`Δ[C(floor(A007843(n)/2), 2)]`
-/

namespace A213714.P7360696666427299622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌊(A007843 n : ℚ) / 2⌋.toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A213714.P7360696666427299622

namespace A213714

/-- `Δ[C(floor(A007843(n)/2), 2)]` -/
def P7360696666427299622.Spec : Prop :=
  ∀ n, P7360696666427299622.a n = A213714 n

end A213714

/-! ## A213714.P17774174313060542572

`A339451(n*A079559(n))`
-/

namespace A213714.P17774174313060542572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339451 ((n : ℤ) * A079559 n).toNat

end

end A213714.P17774174313060542572

namespace A213714

/-- `A339451(n*A079559(n))` -/
def P17774174313060542572.Spec : Prop :=
  ∀ n, P17774174313060542572.a n = A213714 n

end A213714

/-! ## A213714.P8936058775813232166

`(n-A234016(n))*A079559(n)`
-/

namespace A213714.P8936058775813232166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A234016 n) * A079559 n

end

end A213714.P8936058775813232166

namespace A213714

/-- `(n-A234016(n))*A079559(n)` -/
def P8936058775813232166.Spec : Prop :=
  ∀ n, P8936058775813232166.a n = A213714 n

end A213714

/-! ## A213714.P5781711215808024882

`A046699(n+1)%∑[A079559(n)]`
-/

namespace A213714.P5781711215808024882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046699 (n + 1)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A213714.P5781711215808024882

namespace A213714

/-- `A046699(n+1)%∑[A079559(n)]` -/
def P5781711215808024882.Spec : Prop :=
  ∀ n, P5781711215808024882.a n = A213714 n

end A213714

/-! ## A213714.P869248495442478052

`A004526(A007843(n*A079559(n)))`
-/

namespace A213714.P869248495442478052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A007843 ((n : ℤ) * A079559 n).toNat).toNat

end

end A213714.P869248495442478052

namespace A213714

/-- `A004526(A007843(n*A079559(n)))` -/
def P869248495442478052.Spec : Prop :=
  ∀ n, P869248495442478052.a n = A213714 n

end A213714

/-! ## A213714.P16776574115751050645

`A007814(A182105(n+1)+1)*A339451(n)`
-/

namespace A213714.P16776574115751050645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A182105 (n + 1) + 1).toNat * A339451 n

end

end A213714.P16776574115751050645

namespace A213714

/-- `A007814(A182105(n+1)+1)*A339451(n)` -/
def P16776574115751050645.Spec : Prop :=
  ∀ n, P16776574115751050645.a n = A213714 n

end A213714

/-! ## A213714.P3221254930585701069

`A078898(A007843(n))%∑[A257265(n)²%3]`
-/

namespace A213714.P3221254930585701069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257265 n ^ 2) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A078898 (A007843 n).toNat) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A213714.P3221254930585701069

namespace A213714

/-- `A078898(A007843(n))%∑[A257265(n)²%3]` -/
def P3221254930585701069.Spec : Prop :=
  ∀ n, P3221254930585701069.a n = A213714 n

end A213714

/-! ## A213714.P10236823911568924762

`char[A011371(2*(n+1))]*A078898(A007843(n))`
-/

namespace A213714.P10236823911568924762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 (2 * (n + 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A078898 (A007843 n).toNat

end

end A213714.P10236823911568924762

namespace A213714

/-- `char[A011371(2*(n+1))]*A078898(A007843(n))` -/
def P10236823911568924762.Spec : Prop :=
  ∀ n, P10236823911568924762.a n = A213714 n

end A213714

/-! ## A213714.P918227990823526599

`(∑[A079559(n)]-A182105(n+1))*A079559(n)`
-/

namespace A213714.P918227990823526599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j - A182105 (n + 1)) * A079559 n

end

end A213714.P918227990823526599

namespace A213714

/-- `(∑[A079559(n)]-A182105(n+1))*A079559(n)` -/
def P918227990823526599.Spec : Prop :=
  ∀ n, P918227990823526599.a n = A213714 n

end A213714

/-! ## A213714.P3541154195155710435

`(A046699(n+2)-A046699(n+1))*A046699(n+1)`
-/

namespace A213714.P3541154195155710435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A046699 (n + 2) - A046699 (n + 1)) * A046699 (n + 1)

end

end A213714.P3541154195155710435

namespace A213714

/-- `(A046699(n+2)-A046699(n+1))*A046699(n+1)` -/
def P3541154195155710435.Spec : Prop :=
  ∀ n, P3541154195155710435.a n = A213714 n

end A213714

/-! ## A213714.P12653175303248334784

`A129760(A108918(n+1))/2*A079559(n)`
-/

namespace A213714.P12653175303248334784
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129760 (A108918 (n + 1)).toNat : ℚ) / 2 * (A079559 n : ℚ)

end

end A213714.P12653175303248334784

namespace A213714

/-- `A129760(A108918(n+1))/2*A079559(n)` -/
def P12653175303248334784.Spec : Prop :=
  ∀ n, P12653175303248334784.a n = (A213714 n : ℚ)

end A213714

/-! ## A213714.P11128494405247105027

`A213723(n*A079559(n))/2`
-/

namespace A213714.P11128494405247105027
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213723 ((n : ℤ) * A079559 n).toNat : ℚ) / 2

end

end A213714.P11128494405247105027

namespace A213714

/-- `A213723(n*A079559(n))/2` -/
def P11128494405247105027.Spec : Prop :=
  ∀ n, P11128494405247105027.a n = (A213714 n : ℚ)

end A213714

/-! ## A213714.P13847314540302766606

`A213723(n)/2`
-/

namespace A213714.P13847314540302766606
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213723 n : ℚ) / 2

end

end A213714.P13847314540302766606

namespace A213714

/-- `A213723(n)/2` -/
def P13847314540302766606.Spec : Prop :=
  ∀ n, P13847314540302766606.a n = (A213714 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13847314540302766606.correct : P13847314540302766606.Spec := by
  intro n
  simp only [A213714, Nat.add_sub_cancel, A213714.P13847314540302766606.a, A213714.P736048023233046129.a, A046699, A046699.P9378092664418736944.a, A079559, A079559.P6833565121082423031.a, A213723, A213723.P16906504039314298671.a, A043545, A043545.P6199121594405564387.a, A053644, A053644.P1707366427427647095.a, A036987, A036987.P1789601236562705309.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A213714

/-! ## A213714.P17450772380179690176

`floor(A213724(n)/2)`
-/

namespace A213714.P17450772380179690176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A213724 n : ℚ) / 2⌋

end

end A213714.P17450772380179690176

namespace A213714

/-- `floor(A213724(n)/2)` -/
def P17450772380179690176.Spec : Prop :=
  ∀ n, P17450772380179690176.a n = A213714 n

end A213714

/-! ## A213714.P250706878734237998

`A001281(A213723(n))`
-/

namespace A213714.P250706878734237998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A213723 n).toNat

end

end A213714.P250706878734237998

namespace A213714

/-- `A001281(A213723(n))` -/
def P250706878734237998.Spec : Prop :=
  ∀ n, P250706878734237998.a n = A213714 n

end A213714

/-! ## A213714.P4068589710862956373

`A004524(A213724(n))`
-/

namespace A213714.P4068589710862956373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A213724 n).toNat

end

end A213714.P4068589710862956373

namespace A213714

/-- `A004524(A213724(n))` -/
def P4068589710862956373.Spec : Prop :=
  ∀ n, P4068589710862956373.a n = A213714 n

end A213714

/-! ## A213714.P17684194308146251121

`A213724(n)%A123390(n+1)`
-/

namespace A213714.P17684194308146251121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A213724 n) (A123390 (n + 1))

end

end A213714.P17684194308146251121

namespace A213714

/-- `A213724(n)%A123390(n+1)` -/
def P17684194308146251121.Spec : Prop :=
  ∀ n, P17684194308146251121.a n = A213714 n

end A213714

/-!
# A213715: a(n) = position of A179016(n) in A005187.

The programs for A213715, there is no canonical definition to state claims against.
-/

/-! ## A213715.P11864376071353087317

`A213714(A179016(n))`
-/

namespace A213715.P11864376071353087317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213714 (A179016 n).toNat

end

end A213715.P11864376071353087317

/-! ## A213715.P17333354824527688621

`floor(A213730(n)/2)`
-/

namespace A213715.P17333354824527688621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A213730 n : ℚ) / 2⌋

end

end A213715.P17333354824527688621

/-! ## A213715.P2053461901396736023

`floor(A179016(1+n)/2)`
-/

namespace A213715.P2053461901396736023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A179016 (1 + n) : ℚ) / 2⌋

end

end A213715.P2053461901396736023

/-! ## A213715.P13270598621692959737

`floor(∑[A213712(1+n)/2])`
-/

namespace A213715.P13270598621692959737
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213712 (1 + n) : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A213715.P13270598621692959737

/-! ## A213715.P7216818198124648037

`comp[A213716(1+n)]`
-/

namespace A213715.P7216818198124648037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213716 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A213715.P7216818198124648037

/-! ## A213715.P11686223031093771850

`lt[A213725(A005187(n)), 1]`
-/

namespace A213715.P11686223031093771850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213725 (A005187 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A213715.P11686223031093771850

/-! ## A213715.P797354368397781675

`record[gcd(floor(n/2), A213725(n))]`
-/

namespace A213715.P797354368397781675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌊(n : ℚ) / 2⌋ (A213725 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A213715.P797354368397781675

/-! ## A213715.P4553879342918616023

`fp[A269371(2*n+1)]`
-/

namespace A213715.P4553879342918616023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269371 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A213715.P4553879342918616023

/-! ## A213715.P17109120494782263076

`A004526(A213730(n))`
-/

namespace A213715.P17109120494782263076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A213730 n).toNat

end

end A213715.P17109120494782263076

/-! ## A213715.P6086800797924605700

`A123108(A179016(n+1))`
-/

namespace A213715.P6086800797924605700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A179016 (n + 1)).toNat

end

end A213715.P6086800797924605700

/-! ## A213715.P10911957296896257721

`A090616(A213730(n+1))`
-/

namespace A213715.P10911957296896257721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090616 (A213730 (n + 1)).toNat

end

end A213715.P10911957296896257721

/-!
# A213716: Complement of A213715.

The programs for A213716, there is no canonical definition to state claims against.
-/

/-! ## A213716.P13279174587878571478

`comp[A213715(n)]`
-/

namespace A213716.P13279174587878571478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213715 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A213716.P13279174587878571478

/-! ## A213716.P17490282274949670898

`comp[floor(A179016(n)/2)]`
-/

namespace A213716.P17490282274949670898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A179016 n : ℚ) / 2⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A213716.P17490282274949670898

/-! ## A213716.P8386886797388148201

`comp[floor(A213730(n)/2)]`
-/

namespace A213716.P8386886797388148201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A213730 n : ℚ) / 2⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A213716.P8386886797388148201

/-! ## A213716.P6438916487648886190

`A046699(A213717(n+1)+1)`
-/

namespace A213716.P6438916487648886190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046699 (A213717 (n + 1) + 1).toNat

end

end A213716.P6438916487648886190

/-! ## A213716.P16327657585519604663

`lt[0, A213725(A005187(n))]`
-/

namespace A213716.P16327657585519604663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213725 (A005187 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A213716.P16327657585519604663

/-! ## A213716.P11072303474263679020

`lt[1, A213727(lt[A308187(n+1), 1])]`
-/

namespace A213716.P11072303474263679020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308187 (n + 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213727 (SequenceMachineLib.nth (fun j => f3 j < (f4 j : ℤ)) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A213716.P11072303474263679020

/-! ## A213716.P1203655531594279734

`lt[1, A213727(lt[A308188(n+1), 2])]`
-/

namespace A213716.P1203655531594279734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308188 (n + 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213727 (SequenceMachineLib.nth (fun j => f3 j < (f4 j : ℤ)) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A213716.P1203655531594279734

/-! ## A213716.P17166285030721597955

`lt[A257265(2*n), A213727(2*n+1)*A213727(2*n)]`
-/

namespace A213716.P17166285030721597955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257265 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213727 (2 * n + 1) * A213727 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A213716.P17166285030721597955

/-! ## A213716.P15378202456969383755

`comp[A004526(A179016(n))]`
-/

namespace A213716.P15378202456969383755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A179016 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A213716.P15378202456969383755

/-! ## A213716.P17822662147035077519

`A213714(A213717(n+1))`
-/

namespace A213716.P17822662147035077519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213714 (A213717 (n + 1)).toNat

end

end A213716.P17822662147035077519

/-! ## A213716.P5043968481244101028

`eq[2*A213719(2*n+1), A213719(2*n)]`
-/

namespace A213716.P5043968481244101028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213719 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213719 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213716.P5043968481244101028

/-!
# A213717: Terms of A005187 not found in A179016.

The programs for A213717, there is no canonical definition to state claims against.
-/

/-! ## A213717.P2109476846422818055

`A005187(A213716(n+1))`
-/

namespace A213717.P2109476846422818055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 (A213716 (n + 1)).toNat

end

end A213717.P2109476846422818055

/-! ## A213717.P16904783899291136272

`∩[A213713(n+1), A005187(n)]`
-/

namespace A213717.P16904783899291136272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213713 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213717.P16904783899291136272

/-! ## A213717.P1868008436334762137

`lt[1, A213725(n)]`
-/

namespace A213717.P1868008436334762137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213725 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A213717.P1868008436334762137

/-! ## A213717.P624159043093072308

`lt[1, A213726(n)]`
-/

namespace A213717.P624159043093072308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213726 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A213717.P624159043093072308

/-! ## A213717.P5146129179063430721

`lt[1, A213727(n)]`
-/

namespace A213717.P5146129179063430721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213727 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A213717.P5146129179063430721

/-! ## A213717.P15884807572358624140

`filter[A213713(n+1), A079559(#)]`
-/

namespace A213717.P15884807572358624140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213713 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079559 (f1 j).toNat = 1) n)

end

end A213717.P15884807572358624140

/-! ## A213717.P1909430311182848443

`lt[1, A213731(n)]`
-/

namespace A213717.P1909430311182848443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213731 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A213717.P1909430311182848443

/-! ## A213717.P2407800152285187847

`eq[A213719(n), A234017(n)]`
-/

namespace A213717.P2407800152285187847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213719 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234017 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213717.P2407800152285187847

/-! ## A213717.P11637782708543570740

`eq[1, A213719(n)+A079559(n)]`
-/

namespace A213717.P11637782708543570740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213719 n + A079559 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A213717.P11637782708543570740

/-! ## A213717.P4783893015378458026

`eq[A094284(n+1), A213731(n)]`
-/

namespace A213717.P4783893015378458026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094284 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213731 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213717.P4783893015378458026

/-! ## A213717.P8106314341109650257

`eq[A165063(n+1), A213731(n)]`
-/

namespace A213717.P8106314341109650257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165063 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213731 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213717.P8106314341109650257

/-! ## A213717.P14313472990540161923

`eq[A171627(n+1), A213731(n)]`
-/

namespace A213717.P14313472990540161923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171627 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213731 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213717.P14313472990540161923

/-! ## A213717.P3612404450059133208

`eq[A213719(n), A215020(n+1)]`
-/

namespace A213717.P3612404450059133208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213719 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215020 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213717.P3612404450059133208

/-! ## A213717.P2693129468048529554

`eq[A213731(n), A236213(n+1)]`
-/

namespace A213717.P2693129468048529554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213731 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236213 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213717.P2693129468048529554

/-! ## A213717.P4720997721755530680

`eq[A213731(n), A270026(n+1)]`
-/

namespace A213717.P4720997721755530680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213731 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270026 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213717.P4720997721755530680

/-! ## A213717.P17842023935214394383

`eq[A213719(n), A308187(n+1)]`
-/

namespace A213717.P17842023935214394383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213719 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308187 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213717.P17842023935214394383

/-! ## A213717.P1120295121790359478

`eq[A034077(n+2), A213731(n)]`
-/

namespace A213717.P1120295121790359478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034077 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213731 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213717.P1120295121790359478

/-! ## A213717.P3448774230986638774

`eq[A213731(n), A343461(n+3)]`
-/

namespace A213717.P3448774230986638774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213731 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343461 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213717.P3448774230986638774

/-! ## A213717.P10820130547646403213

`eq[A154068(n+4), A213731(n)]`
-/

namespace A213717.P10820130547646403213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154068 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213731 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213717.P10820130547646403213

/-! ## A213717.P3630538759106864667

`eq[A213731(n), A333657(n+1)]`
-/

namespace A213717.P3630538759106864667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213731 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333657 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213717.P3630538759106864667

/-!
# A213718: n occurs A213712(n) times.

The programs for A213718, there is no canonical definition to state claims against.
-/

/-! ## A213718.P16810961718935492286

`∑[A213719(n)]`
-/

namespace A213718.P16810961718935492286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213719 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213718.P16810961718935492286

/-! ## A213718.P10487231038513606740

`fp[A179016(n)]`
-/

namespace A213718.P10487231038513606740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179016 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A213718.P10487231038513606740

/-! ## A213718.P9176252176380198817

`1+A269371(n)`
-/

namespace A213718.P9176252176380198817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A269371 n

end

end A213718.P9176252176380198817

/-! ## A213718.P6296041114706078113

`∑[char[A218616(n)]]`
-/

namespace A213718.P6296041114706078113
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218616 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213718.P6296041114706078113

/-! ## A213718.P4889256985480614540

`fp[∑[A213712(n)]]`
-/

namespace A213718.P4889256985480614540
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213712 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A213718.P4889256985480614540

/-! ## A213718.P12837538249605623580

`∑[A213731(n)%2]`
-/

namespace A213718.P12837538249605623580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A213731 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213718.P12837538249605623580

/-! ## A213718.P12155352350566778805

`∑[floor(acot(A213725(n)))]`
-/

namespace A213718.P12155352350566778805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A213725 n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213718.P12155352350566778805

/-! ## A213718.P823230710718419767

`∑[floor(acot(A213726(n)))]`
-/

namespace A213718.P823230710718419767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A213726 n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213718.P823230710718419767

/-! ## A213718.P14081858702928841925

`∑[floor(acot(A213727(n)))]`
-/

namespace A213718.P14081858702928841925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A213727 n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213718.P14081858702928841925

/-! ## A213718.P2394791168982346773

`∑[char[comp[A213713(n+1)]]]`
-/

namespace A213718.P2394791168982346773
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213713 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213718.P2394791168982346773

/-!
# A213719: Characteristic function for A179016.

The programs for A213719, there is no canonical definition to state claims against.
-/

/-! ## A213719.P5642866934782703999

`char[A179016(n)]`
-/

namespace A213719.P5642866934782703999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179016 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A213719.P5642866934782703999

/-! ## A213719.P7259617543317508395

`char[A218616(n)]`
-/

namespace A213719.P7259617543317508395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218616 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A213719.P7259617543317508395

/-! ## A213719.P3361791425334071738

`A213731(n)%2`
-/

namespace A213719.P3361791425334071738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A213731 n) 2

end

end A213719.P3361791425334071738

/-! ## A213719.P4553090513462802109

`char[∑[A213712(n)]]`
-/

namespace A213719.P4553090513462802109
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213712 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A213719.P4553090513462802109

/-! ## A213719.P5013647909615824019

`floor(acot(A213725(n)))`
-/

namespace A213719.P5013647909615824019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A213725 n : ℝ)⌋

end

end A213719.P5013647909615824019

/-! ## A213719.P1737507103915530641

`floor(acot(A213726(n)))`
-/

namespace A213719.P1737507103915530641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A213726 n : ℝ)⌋

end

end A213719.P1737507103915530641

/-! ## A213719.P8048421281048395119

`floor(acot(A213727(n)))`
-/

namespace A213719.P8048421281048395119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A213727 n : ℝ)⌋

end

end A213719.P8048421281048395119

/-! ## A213719.P10802281811337275348

`char[comp[A213713(n+1)]]`
-/

namespace A213719.P10802281811337275348
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213713 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A213719.P10802281811337275348

/-! ## A213719.P18057848974240615479

`A000007(A213725(n))`
-/

namespace A213719.P18057848974240615479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A213725 n).toNat

end

end A213719.P18057848974240615479

/-! ## A213719.P15397876457087733469

`A262693(A213726(n)²)`
-/

namespace A213719.P15397876457087733469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262693 (A213726 n ^ 2).toNat

end

end A213719.P15397876457087733469

/-! ## A213719.P6148534403254284623

`A063524(A213727(n)+1)`
-/

namespace A213719.P6148534403254284623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A213727 n + 1).toNat

end

end A213719.P6148534403254284623

/-! ## A213719.P10231484622891743565

`and(A000328(n), A213731(n))`
-/

namespace A213719.P10231484622891743565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000328 n) (A213731 n)

end

end A213719.P10231484622891743565

/-! ## A213719.P12133565085101758614

`and(A001513(n), A213731(n))`
-/

namespace A213719.P12133565085101758614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001513 n) (A213731 n)

end

end A213719.P12133565085101758614

/-! ## A213719.P13944394700653243490

`and(A001535(n), A213731(n))`
-/

namespace A213719.P13944394700653243490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001535 n) (A213731 n)

end

end A213719.P13944394700653243490

/-! ## A213719.P16225941581745066362

`and(A001546(n), A213731(n))`
-/

namespace A213719.P16225941581745066362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001546 n) (A213731 n)

end

end A213719.P16225941581745066362

/-! ## A213719.P16032818743420110373

`and(A001844(n), A213731(n))`
-/

namespace A213719.P16032818743420110373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001844 n) (A213731 n)

end

end A213719.P16032818743420110373

/-! ## A213719.P13643543678936194827

`and(A001846(n), A213731(n))`
-/

namespace A213719.P13643543678936194827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001846 n) (A213731 n)

end

end A213719.P13643543678936194827

/-! ## A213719.P3120286718533066912

`and(A001848(n), A213731(n))`
-/

namespace A213719.P3120286718533066912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001848 n) (A213731 n)

end

end A213719.P3120286718533066912

/-! ## A213719.P12498216700093663527

`and(A003185(n), A213731(n))`
-/

namespace A213719.P12498216700093663527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003185 n) (A213731 n)

end

end A213719.P12498216700093663527

/-! ## A213719.P18229936071364833789

`and(A004768(n), A213731(n))`
-/

namespace A213719.P18229936071364833789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004768 n) (A213731 n)

end

end A213719.P18229936071364833789

/-!
# A213720: a(0)=0, a(1)=0; for n>1, a(n) = a(n-1) + (n+2)*a(n-2) + 1.

The programs for A213720, the canonical program `A213720.P1820650890932697031` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213720 has offset 0).

The definition of A213720 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1+a(n-1)+(n+2)*a(n-2)` (program `A213720.P1820650890932697031`, by `A213720.P1820650890932697031.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A213720.P1820650890932697031

`1+a(n-1)+(n+2)*a(n-2)` with `a(0)=0, a(1)=0`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213720

/-- `1+a(n-1)+(n+2)*a(n-2)` -/
def P1820650890932697031.Spec : Prop :=
  ∀ n, (P1820650890932697031.a n : ℤ) = A213720 n

theorem P1820650890932697031.correct : P1820650890932697031.Spec := by
  intro n
  simp only [A213720]

end A213720

/-! ## A213720.P501728142740839930

`a(n-1)+(n+2)*a(n-2)+1` with `a(0)=0, a(1)=0, a(2)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A213720.P501728142740839930
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  a (n - 1) + (n + 2) * a (n - 2) + 1

end

end A213720.P501728142740839930

namespace A213720

/-- `a(n-1)+(n+2)*a(n-2)+1` -/
def P501728142740839930.Spec : Prop :=
  ∀ n, (P501728142740839930.a n : ℤ) = A213720 n

end A213720

/-! ## A213720.P16572728733072057080

`1+(2+n)*a(n-2)+a(n-1)` with `a(0)=0, a(1)=0`
-/

namespace A213720.P16572728733072057080
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n a =>
  1 + (2 + n) * a (n - 2) + a (n - 1)

end

end A213720.P16572728733072057080

namespace A213720

/-- `1+(2+n)*a(n-2)+a(n-1)` -/
def P16572728733072057080.Spec : Prop :=
  ∀ n, (P16572728733072057080.a n : ℤ) = A213720 n

end A213720

/-! ## A213720.P10398345478240385177

`A185308(n+2)-A000932(n+2)/3`
-/

namespace A213720.P10398345478240385177
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A185308 (n + 2) : ℚ) - (A000932 (n + 2) : ℚ) / 3

end

end A213720.P10398345478240385177

namespace A213720

/-- `A185308(n+2)-A000932(n+2)/3` -/
def P10398345478240385177.Spec : Prop :=
  ∀ n, P10398345478240385177.a n = (A213720 n : ℚ)

end A213720

/-!
# A213721: Smallest prime that is the sum of four nonzero squares in exactly n ways, or -1 if there is no such prime.

The programs for A213721, there is no canonical definition to state claims against.
-/

/-! ## A213721.P9547585908010894084

`p?[A125716(2*(n+1))+A125692(2*n+1)]`
-/

namespace A213721.P9547585908010894084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125716 (2 * (n + 1)) + A125692 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A213721.P9547585908010894084

/-! ## A213721.P6527425700315788631

`p?[A085257(p?[A037456(n)])]`
-/

namespace A213721.P6527425700315788631
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037456 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085257 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A213721.P6527425700315788631

/-!
# A213722: a(n) = number of terms in A213717 whose magnitude is in range [(2^n)-1,(2^(n+1))-2] (or equally, in range [(2^n),(2^(n+1))-1]).

The programs for A213722, the canonical program `A213722.P18332226970150710010` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213722 has offset 0).

The definition of A213722 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213722.P18332226970150710010

`A011782(n)-A213709(n)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A213722

/-- `A011782(n)-A213709(n)` -/
def P18332226970150710010.Spec : Prop :=
  ∀ n, P18332226970150710010.a n = A213722 n

theorem P18332226970150710010.correct : P18332226970150710010.Spec := by
  intro n
  simp only [A213722]

end A213722

/-! ## A213722.P1845011735102021575

`∑{#}[2^(n+1)-1-2^n, A079559(#+2^n)-A213719(#+2^n)]`
-/

namespace A213722.P1845011735102021575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - 1 - (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (A079559 (k + 2 ^ n) - A213719 (k + 2 ^ n))

end

end A213722.P1845011735102021575

namespace A213722

/-- `∑{#}[2^(n+1)-1-2^n, A079559(#+2^n)-A213719(#+2^n)]` -/
def P1845011735102021575.Spec : Prop :=
  ∀ n, P1845011735102021575.a n = A213722 n

end A213722

/-! ## A213722.P707183065251046332

`Δ[floor(2^(n-1))-A213710(n)]`
-/

namespace A213722.P707183065251046332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ - A213710 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213722.P707183065251046332

namespace A213722

/-- `Δ[floor(2^(n-1))-A213710(n)]` -/
def P707183065251046332.Spec : Prop :=
  ∀ n, P707183065251046332.a n = A213722 n

end A213722

/-! ## A213722.P15909842778290281885

`ceil(2^(n-1))-Δ[A218600(n)]`
-/

namespace A213722.P15909842778290281885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218600 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ - (f1 (n + 1) - f1 n)

end

end A213722.P15909842778290281885

namespace A213722

/-- `ceil(2^(n-1))-Δ[A218600(n)]` -/
def P15909842778290281885.Spec : Prop :=
  ∀ n, P15909842778290281885.a n = A213722 n

end A213722

/-! ## A213722.P272909050331510228

`ceil(2^(n-1))-∑[A226060(abs(1-n))]`
-/

namespace A213722.P272909050331510228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226060 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213722.P272909050331510228

namespace A213722

/-- `ceil(2^(n-1))-∑[A226060(abs(1-n))]` -/
def P272909050331510228.Spec : Prop :=
  ∀ n, P272909050331510228.a n = A213722 n

end A213722

/-!
# A213723: a(n) = smallest natural number x such that x=n+A000120(x), otherwise zero.

The programs for A213723, the canonical program `A213723.P16906504039314298671` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213723 has offset 0).

The definition of A213723 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213723.P16906504039314298671

`2*A213714(n)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A213723

/-- `2*A213714(n)` -/
def P16906504039314298671.Spec : Prop :=
  ∀ n, P16906504039314298671.a n = A213723 n

theorem P16906504039314298671.correct : P16906504039314298671.Spec := by
  intro n
  simp only [A213723]

end A213723

/-! ## A213723.P13810655972052573224

`and(-2, A213724(n))`
-/

namespace A213723.P13810655972052573224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) (A213724 n)

end

end A213723.P13810655972052573224

namespace A213723

/-- `and(-2, A213724(n))` -/
def P13810655972052573224.Spec : Prop :=
  ∀ n, P13810655972052573224.a n = A213723 n

end A213723

/-! ## A213723.P57879842438076428

`Δ[2*C(A046699(1+n), 2)]`
-/

namespace A213723.P57879842438076428
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (A046699 (1 + n)).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A213723.P57879842438076428

namespace A213723

/-- `Δ[2*C(A046699(1+n), 2)]` -/
def P57879842438076428.Spec : Prop :=
  ∀ n, P57879842438076428.a n = A213723 n

end A213723

/-! ## A213723.P993297141104460164

`A213714(comp[a(floor(n/2))+n])` with `a(0)=1`
-/

namespace A213723.P993297141104460164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213714 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A213723.P993297141104460164

namespace A213723

/-- `A213714(comp[a(floor(n/2))+n])` -/
def P993297141104460164.Spec : Prop :=
  ∀ n, P993297141104460164.a n = A213723 n

end A213723

/-! ## A213723.P15017575442219543726

`(comp[a(floor(n/2))+n]-n)*A079559(n)` with `a(0)=1`
-/

namespace A213723.P15017575442219543726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)) * A079559 n

end

end A213723.P15017575442219543726

namespace A213723

/-- `(comp[a(floor(n/2))+n]-n)*A079559(n)` -/
def P15017575442219543726.Spec : Prop :=
  ∀ n, P15017575442219543726.a n = A213723 n

end A213723

/-! ## A213723.P5493122486507377974

`A005843(A213714(n))`
-/

namespace A213723.P5493122486507377974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A213714 n).toNat

end

end A213723.P5493122486507377974

namespace A213723

/-- `A005843(A213714(n))` -/
def P5493122486507377974.Spec : Prop :=
  ∀ n, P5493122486507377974.a n = A213723 n

end A213723

/-! ## A213723.P5066532740789034294

`A029578(A213724(n))`
-/

namespace A213723.P5066532740789034294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (A213724 n).toNat

end

end A213723.P5066532740789034294

namespace A213723

/-- `A029578(A213724(n))` -/
def P5066532740789034294.Spec : Prop :=
  ∀ n, P5066532740789034294.a n = A213723 n

end A213723

/-! ## A213723.P16954226787780794353

`A004524(2*A213724(n))`
-/

namespace A213723.P16954226787780794353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (2 * A213724 n).toNat

end

end A213723.P16954226787780794353

namespace A213723

/-- `A004524(2*A213724(n))` -/
def P16954226787780794353.Spec : Prop :=
  ∀ n, P16954226787780794353.a n = A213723 n

end A213723

/-! ## A213723.P10215374499278607435

`A213724(n)-A079559(n)`
-/

namespace A213723.P10215374499278607435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213724 n - A079559 n

end

end A213723.P10215374499278607435

namespace A213723

/-- `A213724(n)-A079559(n)` -/
def P10215374499278607435.Spec : Prop :=
  ∀ n, P10215374499278607435.a n = A213723 n

end A213723

/-! ## A213723.P15908373517215180459

`lcm(A007843(n), A213714(n))`
-/

namespace A213723.P15908373517215180459
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A007843 n) (A213714 n)

end

end A213723.P15908373517215180459

namespace A213723

/-- `lcm(A007843(n), A213714(n))` -/
def P15908373517215180459.Spec : Prop :=
  ∀ n, (P15908373517215180459.a n : ℤ) = A213723 n

end A213723

/-! ## A213723.P10551094942009406139

`A004277(A213714(n)+1)-2`
-/

namespace A213723.P10551094942009406139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A213714 n + 1).toNat - 2

end

end A213723.P10551094942009406139

namespace A213723

/-- `A004277(A213714(n)+1)-2` -/
def P10551094942009406139.Spec : Prop :=
  ∀ n, P10551094942009406139.a n = A213723 n

end A213723

/-! ## A213723.P15772855183923267686

`2*A339451(n*A079559(n))`
-/

namespace A213723.P15772855183923267686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A339451 ((n : ℤ) * A079559 n).toNat

end

end A213723.P15772855183923267686

namespace A213723

/-- `2*A339451(n*A079559(n))` -/
def P15772855183923267686.Spec : Prop :=
  ∀ n, P15772855183923267686.a n = A213723 n

end A213723

/-! ## A213723.P5866198043371027158

`(A108918(n+1)-1)*A079559(n)`
-/

namespace A213723.P5866198043371027158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A108918 (n + 1) - 1) * A079559 n

end

end A213723.P5866198043371027158

namespace A213723

/-- `(A108918(n+1)-1)*A079559(n)` -/
def P5866198043371027158.Spec : Prop :=
  ∀ n, P5866198043371027158.a n = A213723 n

end A213723

/-! ## A213723.P17773311127509676261

`(A080468(n+2)+n)*A079559(n)`
-/

namespace A213723.P17773311127509676261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A080468 (n + 2) + (n : ℤ)) * A079559 n

end

end A213723.P17773311127509676261

namespace A213723

/-- `(A080468(n+2)+n)*A079559(n)` -/
def P17773311127509676261.Spec : Prop :=
  ∀ n, P17773311127509676261.a n = A213723 n

end A213723

/-! ## A213723.P14527610210154055306

`char[A011371(2*(n+1))]*A007843(n)`
-/

namespace A213723.P14527610210154055306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 (2 * (n + 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A007843 n

end

end A213723.P14527610210154055306

namespace A213723

/-- `char[A011371(2*(n+1))]*A007843(n)` -/
def P14527610210154055306.Spec : Prop :=
  ∀ n, P14527610210154055306.a n = A213723 n

end A213723

/-! ## A213723.P14881249404368325517

`2*A046699(n+1)%∑[A079559(n)]`
-/

namespace A213723.P14881249404368325517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.tmod (A046699 (n + 1)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A213723.P14881249404368325517

namespace A213723

/-- `2*A046699(n+1)%∑[A079559(n)]` -/
def P14881249404368325517.Spec : Prop :=
  ∀ n, P14881249404368325517.a n = A213723 n

end A213723

/-! ## A213723.P14947728938265218874

`A007843(n)%A046699(comp[A005187(n)])`
-/

namespace A213723.P14947728938265218874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007843 n) (A046699 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n))

end

end A213723.P14947728938265218874

namespace A213723

/-- `A007843(n)%A046699(comp[A005187(n)])` -/
def P14947728938265218874.Spec : Prop :=
  ∀ n, P14947728938265218874.a n = A213723 n

end A213723

/-! ## A213723.P1711101563407877124

`A079559(n)*A129760(A108918(n+1))`
-/

namespace A213723.P1711101563407877124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079559 n * A129760 (A108918 (n + 1)).toNat

end

end A213723.P1711101563407877124

namespace A213723

/-- `A079559(n)*A129760(A108918(n+1))` -/
def P1711101563407877124.Spec : Prop :=
  ∀ n, P1711101563407877124.a n = A213723 n

end A213723

/-! ## A213723.P15103527239565751175

`(A046699(n+2)-A046699(n+1))*A007843(n)`
-/

namespace A213723.P15103527239565751175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A046699 (n + 2) - A046699 (n + 1)) * A007843 n

end

end A213723.P15103527239565751175

namespace A213723

/-- `(A046699(n+2)-A046699(n+1))*A007843(n)` -/
def P15103527239565751175.Spec : Prop :=
  ∀ n, P15103527239565751175.a n = A213723 n

end A213723

/-! ## A213723.P13895747643664975884

`A230423(A219650(A213714(A230413(A219650(n)))))`
-/

namespace A213723.P13895747643664975884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230423 (A219650 (A213714 (A230413 (A219650 n).toNat).toNat).toNat).toNat

end

end A213723.P13895747643664975884

namespace A213723

/-- `A230423(A219650(A213714(A230413(A219650(n)))))` -/
def P13895747643664975884.Spec : Prop :=
  ∀ n, P13895747643664975884.a n = A213723 n

end A213723

/-!
# A213724: Largest natural number x such that x = n + A000120(x), or zero if no such number exists.

The programs for A213724, the canonical program `A213724.P12963400970453454858` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213724 has offset 0).

The definition of A213724 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1025 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213724.P14920476575951385025

`Δ[∑[char[A101925(n)]]²]`
-/

namespace A213724.P14920476575951385025
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101925 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A213724.P14920476575951385025

namespace A213724

/-- `Δ[∑[char[A101925(n)]]²]` -/
def P14920476575951385025.Spec : Prop :=
  ∀ n, P14920476575951385025.a n = A213724 n

end A213724

/-! ## A213724.P7416422331828366707

`Δ[floor((A007843(n)/2)²)]`
-/

namespace A213724.P7416422331828366707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A007843 n : ℚ) / 2) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213724.P7416422331828366707

namespace A213724

/-- `Δ[floor((A007843(n)/2)²)]` -/
def P7416422331828366707.Spec : Prop :=
  ∀ n, P7416422331828366707.a n = A213724 n

end A213724

/-! ## A213724.P1003148859740494980

`Δ[∑[char[A005187(n)+1]]²]`
-/

namespace A213724.P1003148859740494980
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 n + 1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A213724.P1003148859740494980

namespace A213724

/-- `Δ[∑[char[A005187(n)+1]]²]` -/
def P1003148859740494980.Spec : Prop :=
  ∀ n, P1003148859740494980.a n = A213724 n

end A213724

/-! ## A213724.P4615272510083897960

`Δ[(n+1-A288934(n+1))²]`
-/

namespace A213724.P4615272510083897960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - A288934 (n + 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213724.P4615272510083897960

namespace A213724

/-- `Δ[(n+1-A288934(n+1))²]` -/
def P4615272510083897960.Spec : Prop :=
  ∀ n, P4615272510083897960.a n = A213724 n

end A213724

/-! ## A213724.P12963400970453454858

`Δ[(∑[A079559(abs(1-n))]-1)²]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A213724

/-- `Δ[(∑[A079559(abs(1-n))]-1)²]` -/
def P12963400970453454858.Spec : Prop :=
  ∀ n, P12963400970453454858.a n = A213724 n

theorem P12963400970453454858.correct : P12963400970453454858.Spec := by
  intro n
  simp only [A213724]

end A213724

/-! ## A213724.P8261088376780802640

`A213714(comp[a(floor(n/2))+n])` with `a(0)=0, a(1)=0`
-/

namespace A213724.P8261088376780802640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213714 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A213724.P8261088376780802640

namespace A213724

/-- `A213714(comp[a(floor(n/2))+n])` -/
def P8261088376780802640.Spec : Prop :=
  ∀ n, P8261088376780802640.a n = A213724 n

end A213724

/-! ## A213724.P6202100553095036759

`Δ[(C(2, n+2)-A046699(n+1))²]`
-/

namespace A213724.P6202100553095036759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose 2 (n + 2) : ℤ) - A046699 (n + 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213724.P6202100553095036759

namespace A213724

/-- `Δ[(C(2, n+2)-A046699(n+1))²]` -/
def P6202100553095036759.Spec : Prop :=
  ∀ n, P6202100553095036759.a n = A213724 n

end A213724

/-! ## A213724.P13528885691092059986

`(comp[a(floor(n/2))+n]+1-n)*A079559(n)` with `a(0)=1`
-/

namespace A213724.P13528885691092059986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1 : ℤ) - (n : ℤ)) * A079559 n

end

end A213724.P13528885691092059986

namespace A213724

/-- `(comp[a(floor(n/2))+n]+1-n)*A079559(n)` -/
def P13528885691092059986.Spec : Prop :=
  ∀ n, P13528885691092059986.a n = A213724 n

end A213724

/-! ## A213724.P17832049223352711056

`Δ[A002620(A007843(n))]`
-/

namespace A213724.P17832049223352711056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (A007843 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213724.P17832049223352711056

namespace A213724

/-- `Δ[A002620(A007843(n))]` -/
def P17832049223352711056.Spec : Prop :=
  ∀ n, P17832049223352711056.a n = A213724 n

end A213724

/-! ## A213724.P5035343657926830198

`A193356(A108918(n+1))`
-/

namespace A213724.P5035343657926830198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193356 (A108918 (n + 1)).toNat

end

end A213724.P5035343657926830198

namespace A213724

/-- `A193356(A108918(n+1))` -/
def P5035343657926830198.Spec : Prop :=
  ∀ n, P5035343657926830198.a n = A213724 n

end A213724

/-! ## A213724.P5057317632959533737

`A213723(n)+A079559(n)`
-/

namespace A213724.P5057317632959533737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213723 n + A079559 n

end

end A213724.P5057317632959533737

namespace A213724

/-- `A213723(n)+A079559(n)` -/
def P5057317632959533737.Spec : Prop :=
  ∀ n, P5057317632959533737.a n = A213724 n

end A213724

/-! ## A213724.P11937863332756998864

`A079559(n)*A108918(n+1)`
-/

namespace A213724.P11937863332756998864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079559 n * A108918 (n + 1)

end

end A213724.P11937863332756998864

namespace A213724

/-- `A079559(n)*A108918(n+1)` -/
def P11937863332756998864.Spec : Prop :=
  ∀ n, P11937863332756998864.a n = A213724 n

end A213724

/-! ## A213724.P4143328339750236393

`A079559(n)+2*A213714(n)`
-/

namespace A213724.P4143328339750236393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079559 n + 2 * A213714 n

end

end A213724.P4143328339750236393

namespace A213724

/-- `A079559(n)+2*A213714(n)` -/
def P4143328339750236393.Spec : Prop :=
  ∀ n, P4143328339750236393.a n = A213724 n

end A213724

/-! ## A213724.P5387034104780316463

`A046699(A055938(n+1))*A079559(n)`
-/

namespace A213724.P5387034104780316463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046699 (A055938 (n + 1)).toNat * A079559 n

end

end A213724.P5387034104780316463

namespace A213724

/-- `A046699(A055938(n+1))*A079559(n)` -/
def P5387034104780316463.Spec : Prop :=
  ∀ n, P5387034104780316463.a n = A213724 n

end A213724

/-!
# A213725: a(n)=0 if n is in the infinite trunk of Carl White's beanstalk (i.e., in A179016), otherwise 1 + number of steps to reach the farthest leaf in that finite branch of the beanstalk.

The programs for A213725, there is no canonical definition to state claims against.
-/

/-! ## A213725.P5994331930544177034

`A111972(5^A213726(n))`
-/

namespace A213725.P5994331930544177034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111972 (SequenceMachineLib.roundAway ((5 : ℚ) ^ (A213726 n : ℤ))).toNat

end

end A213725.P5994331930544177034

/-! ## A213725.P1833044806536929129

`A345936(5^A213726(n))`
-/

namespace A213725.P1833044806536929129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345936 (SequenceMachineLib.roundAway ((5 : ℚ) ^ (A213726 n : ℤ))).toNat

end

end A213725.P1833044806536929129

/-! ## A213725.P9502753663119496634

`A001222(A213726(n)+A213726(n)^A213726(n))`
-/

namespace A213725.P9502753663119496634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((A213726 n : ℚ) + (A213726 n : ℚ) ^ (A213726 n : ℤ))).toNat

end

end A213725.P9502753663119496634

/-! ## A213725.P4080851320575063614

`A129608(A213726(n)%A255552(n+1))`
-/

namespace A213725.P4080851320575063614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129608 (Int.tmod (A213726 n) (A255552 (n + 1))).toNat

end

end A213725.P4080851320575063614

/-! ## A213725.P11663131357625611758

`A100073(3^A213727(n))`
-/

namespace A213725.P11663131357625611758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100073 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A213727 n : ℤ))).toNat

end

end A213725.P11663131357625611758

/-! ## A213725.P6685775615275457023

`A139352(3^A213727(n))`
-/

namespace A213725.P6685775615275457023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139352 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A213727 n : ℤ))).toNat

end

end A213725.P6685775615275457023

/-! ## A213725.P11664088835785217772

`A001221(A000984(A213727(n)))`
-/

namespace A213725.P11664088835785217772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A000984 (A213727 n).toNat).toNat

end

end A213725.P11664088835785217772

/-!
# A213726: a(n)=0 if n is in the infinite trunk of the "beanstalk" (i.e., in A179016), otherwise number of terminal nodes (leaves) in that finite branch of the beanstalk.

The programs for A213726, there is no canonical definition to state claims against.
-/

/-! ## A213726.P4022112895024245945

`ceil(A213727(n)/2)`
-/

namespace A213726.P4022112895024245945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A213727 n : ℚ) / 2⌉

end

end A213726.P4022112895024245945

/-! ## A213726.P2428961429551790367

`A001057(A213727(n))`
-/

namespace A213726.P2428961429551790367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A213727 n).toNat

end

end A213726.P2428961429551790367

/-! ## A213726.P16799074548598490813

`A004526(A213727(n)+1)`
-/

namespace A213726.P16799074548598490813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A213727 n + 1).toNat

end

end A213726.P16799074548598490813

/-! ## A213726.P916056123292880158

`A025480(A213727(n)+1)`
-/

namespace A213726.P916056123292880158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A213727 n + 1).toNat

end

end A213726.P916056123292880158

/-! ## A213726.P12672097107457606805

`A123108(A213727(n)+1)`
-/

namespace A213726.P12672097107457606805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A213727 n + 1).toNat

end

end A213726.P12672097107457606805

/-! ## A213726.P16912406747201346570

`A028242(xor(1, A213727(n)))`
-/

namespace A213726.P16912406747201346570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (Int.xor 1 (A213727 n)).toNat

end

end A213726.P16912406747201346570

/-! ## A213726.P15042781646080295059

`A100073(2^(A213727(n)+2))`
-/

namespace A213726.P15042781646080295059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100073 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A213727 n + 2 : ℤ))).toNat

end

end A213726.P15042781646080295059

/-!
# A213727: a(n) = 0 if n is in the infinite trunk of the "binary beanstalk", otherwise number of nodes (including leaves and the node n itself) in that finite branch of the beanstalk.

The programs for A213727, there is no canonical definition to state claims against.
-/

/-! ## A213727.P17649328355104089283

`A004273(A213726(n))`
-/

namespace A213727.P17649328355104089283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A213726 n).toNat

end

end A213727.P17649328355104089283

/-! ## A213727.P13817821818294976058

`A014681(2*A213726(n))`
-/

namespace A213727.P13817821818294976058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (2 * A213726 n).toNat

end

end A213727.P13817821818294976058

/-! ## A213727.P16616372130347941829

`A274922(2*A213726(n))-1`
-/

namespace A213727.P16616372130347941829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274922 (2 * A213726 n).toNat - 1

end

end A213727.P16616372130347941829

/-! ## A213727.P14745306646595285213

`A065033(4*A213726(n))-1`
-/

namespace A213727.P14745306646595285213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (4 * A213726 n).toNat - 1

end

end A213727.P14745306646595285213

/-! ## A213727.P8731707341750159737

`A274922(A213726(n)+A213726(n))-1`
-/

namespace A213727.P8731707341750159737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274922 (A213726 n + A213726 n).toNat - 1

end

end A213727.P8731707341750159737

/-! ## A213727.P10242132437495150011

`A298268(2^A213726(n))-1`
-/

namespace A213727.P10242132437495150011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298268 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A213726 n : ℤ))).toNat - 1

end

end A213727.P10242132437495150011

/-! ## A213727.P12107731356565377269

`A003987(∑{d}[6^A213726(n), A213726(#)])`
-/

namespace A213727.P12107731356565377269
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 : ℚ) ^ (A213726 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003987 (∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, A213726 d).toNat

end

end A213727.P12107731356565377269

/-!
# A213728: Binary complement of A213729.

The programs for A213728, there is no canonical definition to state claims against.
-/

/-! ## A213728.P1445365403769965981

`1-A213729(n)`
-/

namespace A213728.P1445365403769965981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A213729 n

end

end A213728.P1445365403769965981

/-! ## A213728.P4523829767714251440

`log2(gcd(2, A179016(n)))`
-/

namespace A213728.P4523829767714251440
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 (A179016 n) : ℝ)

end

end A213728.P4523829767714251440

/-! ## A213728.P15217060304654575329

`1-char[A213733(1+n)]`
-/

namespace A213728.P15217060304654575329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213733 (1 + n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A213728.P15217060304654575329

/-! ## A213728.P16549462198670966419

`(∑[A213712(n)]+1)%2`
-/

namespace A213728.P16549462198670966419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213712 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j + 1) 2

end

end A213728.P16549462198670966419

/-! ## A213728.P7991260447711670229

`xor(1, char[A213733(n+1)])`
-/

namespace A213728.P7991260447711670229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213733 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A213728.P7991260447711670229

/-! ## A213728.P15406605335899615212

`(lt[A213725(n), 1]+1)%2`
-/

namespace A213728.P15406605335899615212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213725 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) % 2

end

end A213728.P15406605335899615212

/-! ## A213728.P5151853527837213905

`1-char[A218773(n+1)+1]`
-/

namespace A213728.P5151853527837213905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218773 (n + 1) + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A213728.P5151853527837213905

/-! ## A213728.P12037311955501516186

`A010059(A213715(n))`
-/

namespace A213728.P12037311955501516186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 (A213715 n).toNat

end

end A213728.P12037311955501516186

/-! ## A213728.P13312395185550754893

`A000007(n*A213729(n))`
-/

namespace A213728.P13312395185550754893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 ((n : ℤ) * A213729 n).toNat

end

end A213728.P13312395185550754893

/-! ## A213728.P9329704158781764859

`A257800(A218602(n+2)+2)`
-/

namespace A213728.P9329704158781764859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257800 (A218602 (n + 2) + 2).toNat

end

end A213728.P9329704158781764859

/-! ## A213728.P16964980123259905650

`and(1, A020639(A179016(n)+1))`
-/

namespace A213728.P16964980123259905650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A020639 (A179016 n + 1).toNat)

end

end A213728.P16964980123259905650

/-! ## A213728.P597472540293207891

`A130706((n+1)*A213729(n))`
-/

namespace A213728.P597472540293207891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 ((n + 1 : ℤ) * A213729 n).toNat

end

end A213728.P597472540293207891

/-! ## A213728.P11099251008847971461

`A285476((n+1)*A213729(n))`
-/

namespace A213728.P11099251008847971461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285476 ((n + 1 : ℤ) * A213729 n).toNat

end

end A213728.P11099251008847971461

/-! ## A213728.P1627757590902835587

`A000038(n*A213729(n))/2`
-/

namespace A213728.P1627757590902835587
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000038 ((n : ℤ) * A213729 n).toNat : ℚ) / 2

end

end A213728.P1627757590902835587

/-! ## A213728.P17571835367999198215

`and(1, A179016(n)+A158388(n))`
-/

namespace A213728.P17571835367999198215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A179016 n + A158388 n)

end

end A213728.P17571835367999198215

/-! ## A213728.P5425651079180881959

`A000035(A213729(n)+2*n+1)`
-/

namespace A213728.P5425651079180881959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A213729 n + (2 * n + 1 : ℤ)).toNat

end

end A213728.P5425651079180881959

/-! ## A213728.P2814156609945311380

`A059841(A179016(n))`
-/

namespace A213728.P2814156609945311380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A179016 n).toNat

end

end A213728.P2814156609945311380

/-! ## A213728.P7996054461818109178

`A179020(A213730(n))`
-/

namespace A213728.P7996054461818109178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179020 (A213730 n).toNat

end

end A213728.P7996054461818109178

/-!
# A213729: Sequence A179016 reduced modulo 2.

The programs for A213729, there is no canonical definition to state claims against.
-/

/-! ## A213729.P10850365475016250286

`A000035(A179016(n))`
-/

namespace A213729.P10850365475016250286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A179016 n).toNat

end

end A213729.P10850365475016250286

/-! ## A213729.P12305828564478153117

`1-A213728(n)`
-/

namespace A213729.P12305828564478153117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A213728 n

end

end A213729.P12305828564478153117

/-! ## A213729.P3296409597876041120

`A179016(n)%2`
-/

namespace A213729.P3296409597876041120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A179016 n) 2

end

end A213729.P3296409597876041120

/-! ## A213729.P15073525598817364605

`char[A213733(1+n)]`
-/

namespace A213729.P15073525598817364605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213733 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A213729.P15073525598817364605

/-! ## A213729.P7776177693095179921

`∑[A213712(n)]%2`
-/

namespace A213729.P7776177693095179921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213712 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A213729.P7776177693095179921

/-! ## A213729.P16102563675821361255

`char[A218773(n+1)+1]`
-/

namespace A213729.P16102563675821361255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218773 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A213729.P16102563675821361255

/-! ## A213729.P14003369529162104106

`A010060(A213715(n))`
-/

namespace A213729.P14003369529162104106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A213715 n).toNat

end

end A213729.P14003369529162104106

/-! ## A213729.P10147797805787887776

`and(A054977(n), A179016(n))`
-/

namespace A213729.P10147797805787887776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054977 n) (A179016 n)

end

end A213729.P10147797805787887776

/-! ## A213729.P9074380185028842514

`and(A057427(n), A179016(n))`
-/

namespace A213729.P9074380185028842514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057427 n) (A179016 n)

end

end A213729.P9074380185028842514

/-! ## A213729.P17579742331989130651

`and(A158388(n), A179016(n))`
-/

namespace A213729.P17579742331989130651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A158388 n) (A179016 n)

end

end A213729.P17579742331989130651

/-! ## A213729.P17182397484140553802

`and(A043545(2*n), A179016(n))`
-/

namespace A213729.P17182397484140553802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A043545 (2 * n)) (A179016 n)

end

end A213729.P17182397484140553802

/-! ## A213729.P9563051587798238838

`and(1, -(A179016(n)+A169967(n+1)))`
-/

namespace A213729.P9563051587798238838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (-(A179016 n + A169967 (n + 1)))

end

end A213729.P9563051587798238838

/-! ## A213729.P16771729439607753132

`and(1, A000040(val(A179016(n)+1, 2)+1))`
-/

namespace A213729.P16771729439607753132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A000040 (SequenceMachineLib.valuation (A179016 n + 1).toNat 2 + 1))

end

end A213729.P16771729439607753132

/-! ## A213729.P12366836429638356718

`A213728(gcd(n, A000040(n+1))*A213728(n))`
-/

namespace A213729.P12366836429638356718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213728 ((Int.gcd (n : ℤ) (A000040 (n + 1)) : ℤ) * A213728 n).toNat

end

end A213729.P12366836429638356718

/-! ## A213729.P14236044153704778975

`A095190(A213730(n))`
-/

namespace A213729.P14236044153704778975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095190 (A213730 n).toNat

end

end A213729.P14236044153704778975

/-! ## A213729.P13317431823497740875

`and(A176410(n), A179016(n))`
-/

namespace A213729.P13317431823497740875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A176410 n) (A179016 n)

end

end A213729.P13317431823497740875

/-! ## A213729.P10329515332681969672

`and(A176794(n), A179016(n))`
-/

namespace A213729.P10329515332681969672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A176794 n) (A179016 n)

end

end A213729.P10329515332681969672

/-! ## A213729.P1377762429919357492

`A213728(A213728(n)*A213733(n+1))`
-/

namespace A213729.P1377762429919357492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213728 (A213728 n * A213733 (n + 1)).toNat

end

end A213729.P1377762429919357492

/-! ## A213729.P6037101919528773355

`and(A000051(n), A179016(n))`
-/

namespace A213729.P6037101919528773355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000051 n) (A179016 n)

end

end A213729.P6037101919528773355

/-! ## A213729.P1106159517281897022

`and(A083318(n), A179016(n))`
-/

namespace A213729.P1106159517281897022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083318 n) (A179016 n)

end

end A213729.P1106159517281897022

/-!
# A213730: After zero, gives the numbers where finite "side-trees" (or "tendrils") of beanstalk branch off from its infinite trunk (A179016).

The programs for A213730, there is no canonical definition to state claims against.
-/

/-! ## A213730.P10106299287366087167

`A213723(A179016(n))+A213728(n+1)`
-/

namespace A213730.P10106299287366087167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213723 (A179016 n).toNat + A213728 (n + 1)

end

end A213730.P10106299287366087167

/-! ## A213730.P16482862068803609657

`xor(1, A179016(1+n))`
-/

namespace A213730.P16482862068803609657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A179016 (1 + n))

end

end A213730.P16482862068803609657

/-! ## A213730.P12827176270339002747

`xor(1, ∑[A213712(1+n)])`
-/

namespace A213730.P12827176270339002747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213712 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A213730.P12827176270339002747

/-! ## A213730.P5864847926454193552

`xor(1, lt[A213727(1+n), 1]+1)`
-/

namespace A213730.P5864847926454193552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213727 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1)

end

end A213730.P5864847926454193552

/-! ## A213730.P944785677781823808

`record[xor(1, xor(n+1, -A213726(n+1)))]`
-/

namespace A213730.P944785677781823808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (Int.xor (n + 1 : ℤ) (-A213726 (n + 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A213730.P944785677781823808

/-! ## A213730.P8012095543465635772

`A213728(n+1)+2*A213715(n)`
-/

namespace A213730.P8012095543465635772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213728 (n + 1) + 2 * A213715 n

end

end A213730.P8012095543465635772

/-! ## A213730.P7733096915672153472

`A179016(n+1)+A213728(n+1)-A213729(n+1)`
-/

namespace A213730.P7733096915672153472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179016 (n + 1) + (A213728 (n + 1) - A213729 (n + 1))

end

end A213730.P7733096915672153472

/-! ## A213730.P6791777598234011553

`A004442(A179016(n+1))`
-/

namespace A213730.P6791777598234011553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A179016 (n + 1)).toNat

end

end A213730.P6791777598234011553

/-! ## A213730.P1463365922906631670

`A179016(n+1)+A009001(2*A179016(n+1))`
-/

namespace A213730.P1463365922906631670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179016 (n + 1) + A009001 (2 * A179016 (n + 1)).toNat

end

end A213730.P1463365922906631670

/-! ## A213730.P11704849244436556552

`A213724(A179016(n))-A213729(n+1)`
-/

namespace A213730.P11704849244436556552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213724 (A179016 n).toNat - A213729 (n + 1)

end

end A213730.P11704849244436556552

/-!
# A213731: a(n)=0 if n is in A055938, a(n)=1 if n is in A179016, otherwise (i.e., n is in A213717), a(n)=2.

The programs for A213731, there is no canonical definition to state claims against.
-/

/-! ## A213731.P853240587098942477

`2*A079559(n)-A213719(n)`
-/

namespace A213731.P853240587098942477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A079559 n - A213719 n

end

end A213731.P853240587098942477

/-! ## A213731.P4657606026226879137

`2-C(2, A213727(n))`
-/

namespace A213731.P4657606026226879137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.choose 2 (A213727 n).toNat : ℤ)

end

end A213731.P4657606026226879137

/-! ## A213731.P8388628286295085497

`2-C(2, A213726(n)²)`
-/

namespace A213731.P8388628286295085497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.choose 2 (A213726 n ^ 2).toNat : ℤ)

end

end A213731.P8388628286295085497

/-! ## A213731.P4929599108592509444

`A257265(C(2, A213727(n)))`
-/

namespace A213731.P4929599108592509444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257265 (Nat.choose 2 (A213727 n).toNat)

end

end A213731.P4929599108592509444

/-! ## A213731.P17752841254458248416

`2*char[A005187(n)]-A213719(n)`
-/

namespace A213731.P17752841254458248416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (if ∃ j, f1 j = (n : ℤ) then 1 else 0) : ℕ) : ℤ) - A213719 n

end

end A213731.P17752841254458248416

/-! ## A213731.P7883807592719377625

`2*char[A011371(n)]-A213719(n)`
-/

namespace A213731.P7883807592719377625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (if ∃ j, f1 j = (n : ℤ) then 1 else 0) : ℕ) : ℤ) - A213719 n

end

end A213731.P7883807592719377625

/-! ## A213731.P12574147387491220648

`char[lt[1, A213727(n)]]+A257265(n)²%3`
-/

namespace A213731.P12574147387491220648
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213727 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + Int.tmod (A257265 n ^ 2) 3

end

end A213731.P12574147387491220648

/-! ## A213731.P10048106252203356742

`char[lt[1, A213727(n)]]+1-A308187(n+1)`
-/

namespace A213731.P10048106252203356742
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213727 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (1 - A308187 (n + 1))

end

end A213731.P10048106252203356742

/-! ## A213731.P1953411440419873209

`char[lt[1, A213727(n)]]+2-A308188(n+1)`
-/

namespace A213731.P1953411440419873209
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213727 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (2 - A308188 (n + 1))

end

end A213731.P1953411440419873209

/-! ## A213731.P15981352836849952567

`A257265(2^A213727(n))`
-/

namespace A213731.P15981352836849952567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257265 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A213727 n : ℤ))).toNat

end

end A213731.P15981352836849952567

/-! ## A213731.P10702399043363162320

`A255327(A213727(n)²²+1)`
-/

namespace A213731.P10702399043363162320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255327 ((A213727 n ^ 2) ^ 2 + 1).toNat

end

end A213731.P10702399043363162320

/-!
# A213732: Positions of even numbers greater than zero in A179016.

The programs for A213732, there is no canonical definition to state claims against.
-/

/-! ## A213732.P5683961484322952447

`A218772(n+1)+1`
-/

namespace A213732.P5683961484322952447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218772 (n + 1) + 1

end

end A213732.P5683961484322952447

/-! ## A213732.P16089527925213966678

`A218774(n)+a(n-1)` with `a(0)=3`
-/

namespace A213732.P16089527925213966678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A218774 n + a (n - 1)

end

end A213732.P16089527925213966678

/-! ## A213732.P11610031196110704344

`comp[A218773(n+1)]+1`
-/

namespace A213732.P11610031196110704344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218773 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A213732.P11610031196110704344

/-! ## A213732.P14017588099080002888

`lt[2, A020639(A179016(n)+1)]`
-/

namespace A213732.P14017588099080002888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A179016 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A213732.P14017588099080002888

/-! ## A213732.P321066866553258227

`A020725(A218772(n+1))`
-/

namespace A213732.P321066866553258227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A218772 (n + 1)).toNat

end

end A213732.P321066866553258227

/-! ## A213732.P14065583656008605034

`lt[A218618(n+1), 0]+2`
-/

namespace A213732.P14065583656008605034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218618 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A213732.P14065583656008605034

/-! ## A213732.P6803931089701820551

`eq[1, gcd(2, A218604(n))]`
-/

namespace A213732.P6803931089701820551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A218604 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213732.P6803931089701820551

/-! ## A213732.P16024076450314232620

`lt[2, A020639(lt[A213727(n), 1]+1)]`
-/

namespace A213732.P16024076450314232620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213727 n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (SequenceMachineLib.nth (fun j => f3 j < (f4 j : ℤ)) n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A213732.P16024076450314232620

/-! ## A213732.P12557256639562960268

`lt[acot(n), A213728(n)]`
-/

namespace A213732.P12557256639562960268
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213728 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A213732.P12557256639562960268

/-! ## A213732.P2086761647077938137

`lt[n*A213729(n), n]`
-/

namespace A213732.P2086761647077938137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A213729 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A213732.P2086761647077938137

/-! ## A213732.P8884687226243083787

`eq[1, A213728(n+1)]+1`
-/

namespace A213732.P8884687226243083787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213728 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A213732.P8884687226243083787

/-! ## A213732.P4826045233634076191

`lt[A213729(n+1), 1]+1`
-/

namespace A213732.P4826045233634076191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213729 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A213732.P4826045233634076191

/-! ## A213732.P11178978371422125860

`filter[A100727(n), A213728(#)]`
-/

namespace A213732.P11178978371422125860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100727 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A213728 (f1 j).toNat = 1) n)

end

end A213732.P11178978371422125860

/-! ## A213732.P17451709782824942895

`filter[A152271(n), A213728(#)]`
-/

namespace A213732.P17451709782824942895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A213728 (f1 j).toNat = 1) n)

end

end A213732.P17451709782824942895

/-! ## A213732.P2353849384136255472

`filter[A158416(n), A213728(#)]`
-/

namespace A213732.P2353849384136255472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A213728 (f1 j).toNat = 1) n)

end

end A213732.P2353849384136255472

/-! ## A213732.P3207836323046624755

`filter[A344180(n), A213728(#)]`
-/

namespace A213732.P3207836323046624755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A213728 (f1 j).toNat = 1) n)

end

end A213732.P3207836323046624755

/-! ## A213732.P6654300469675324645

`eq[A000007(n), A213729(n)]`
-/

namespace A213732.P6654300469675324645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213729 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213732.P6654300469675324645

/-! ## A213732.P8793130619023891486

`eq[A000038(n), A213729(n)]`
-/

namespace A213732.P8793130619023891486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213729 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213732.P8793130619023891486

/-! ## A213732.P2434199169450893603

`eq[A054977(n), A213728(n)]`
-/

namespace A213732.P2434199169450893603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213728 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213732.P2434199169450893603

/-! ## A213732.P1513466065731479761

`eq[A057427(n), A213728(n)]`
-/

namespace A213732.P1513466065731479761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213728 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213732.P1513466065731479761

/-!
# A213733: Positions of odd numbers in A179016.

The programs for A213733, there is no canonical definition to state claims against.
-/

/-! ## A213733.P11999440051055139156

`A218773(n+1)+1`
-/

namespace A213733.P11999440051055139156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218773 (n + 1) + 1

end

end A213733.P11999440051055139156

/-! ## A213733.P2240985398050473574

`comp[A218772(1+n)]+1`
-/

namespace A213733.P2240985398050473574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218772 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A213733.P2240985398050473574

/-! ## A213733.P5179959210258217938

`A218775(n)+a(n-1)` with `a(0)=1`
-/

namespace A213733.P5179959210258217938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A218775 n + a (n - 1)

end

end A213733.P5179959210258217938

/-! ## A213733.P11287179348495012231

`comp[A213732(n+1)-1]+1`
-/

namespace A213733.P11287179348495012231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213732 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A213733.P11287179348495012231

/-! ## A213733.P10847640347590364284

`∑[A218775(n+1)]+1-A218775(n+1)`
-/

namespace A213733.P10847640347590364284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218775 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A218775 (n + 1))

end

end A213733.P10847640347590364284

/-! ## A213733.P3031612520825452294

`lt[0, A179016(n)%2]`
-/

namespace A213733.P3031612520825452294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A179016 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A213733.P3031612520825452294

/-! ## A213733.P14480925968064668558

`eq[2, A020639(A179016(n)+1)]`
-/

namespace A213733.P14480925968064668558
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A179016 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A213733.P14480925968064668558

/-! ## A213733.P15069522088928577538

`lt[2, A020639(A179016(n)+2)]`
-/

namespace A213733.P15069522088928577538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A179016 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A213733.P15069522088928577538

/-! ## A213733.P14645114342417924235

`eq[0, A010059(A213715(n))]`
-/

namespace A213733.P14645114342417924235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 (A213715 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A213733.P14645114342417924235

/-! ## A213733.P13746162643317885517

`eq[0, A213728(n)]`
-/

namespace A213733.P13746162643317885517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213728 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A213733.P13746162643317885517

/-! ## A213733.P4494588248106123703

`lt[0, A213729(n)]`
-/

namespace A213733.P4494588248106123703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213729 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A213733.P4494588248106123703

/-! ## A213733.P17034177618378079518

`filter[A027656(n), A213729(#)]`
-/

namespace A213733.P17034177618378079518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A213729 (f1 j).toNat = 1) n)

end

end A213733.P17034177618378079518

/-! ## A213733.P10283760722394320382

`filter[A083926(n), A213729(#)]`
-/

namespace A213733.P10283760722394320382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083926 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A213729 (f1 j).toNat = 1) n)

end

end A213733.P10283760722394320382

/-! ## A213733.P10132388306305022741

`filter[A102389(n), A213729(#)]`
-/

namespace A213733.P10132388306305022741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102389 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A213729 (f1 j).toNat = 1) n)

end

end A213733.P10132388306305022741

/-! ## A213733.P15149966280551716542

`filter[A102390(n), A213729(#)]`
-/

namespace A213733.P15149966280551716542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102390 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A213729 (f1 j).toNat = 1) n)

end

end A213733.P15149966280551716542

/-! ## A213733.P14796733671413924756

`filter[A117909(n), A213729(#)]`
-/

namespace A213733.P14796733671413924756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117909 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A213729 (f1 j).toNat = 1) n)

end

end A213733.P14796733671413924756

/-! ## A213733.P8902147190446548870

`filter[A131360(n), A213729(#)]`
-/

namespace A213733.P8902147190446548870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131360 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A213729 (f1 j).toNat = 1) n)

end

end A213733.P8902147190446548870

/-! ## A213733.P13802322066059786918

`filter[A142150(n), A213729(#)]`
-/

namespace A213733.P13802322066059786918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A213729 (f1 j).toNat = 1) n)

end

end A213733.P13802322066059786918

/-! ## A213733.P8245930590901960588

`filter[A173517(n), A213729(#)]`
-/

namespace A213733.P8245930590901960588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173517 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A213729 (f1 j).toNat = 1) n)

end

end A213733.P8245930590901960588

/-! ## A213733.P15242605075519429595

`filter[A213714(n), A213729(#)]`
-/

namespace A213733.P15242605075519429595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213714 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A213729 (f1 j).toNat = 1) n)

end

end A213733.P15242605075519429595

/-!
# A213734: Primes in A213650.

The programs for A213734, the canonical program `A213734.P14902977437505676787` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213734 has offset 1).

The definition of A213734 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213734.P14902977437505676787

`p?[A213650(n+1)]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A213734

/-- `p?[A213650(n+1)]` -/
def P14902977437505676787.Spec : Prop :=
  ∀ n, P14902977437505676787.a n = A213734 (n + 1)

theorem P14902977437505676787.correct : P14902977437505676787.Spec := by
  intro n
  simp only [A213734, Nat.add_sub_cancel]

end A213734

/-! ## A213734.P13073859666825231332

`filter[A213650(n+1), A010051(#)]`
-/

namespace A213734.P13073859666825231332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213650 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A213734.P13073859666825231332

namespace A213734

/-- `filter[A213650(n+1), A010051(#)]` -/
def P13073859666825231332.Spec : Prop :=
  ∀ n, P13073859666825231332.a n = A213734 (n + 1)

end A213734

/-! ## A213734.P17315475195166523721

`∩[A000040(n+1), A213650(n+1)]`
-/

namespace A213734.P17315475195166523721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213650 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213734.P17315475195166523721

namespace A213734

/-- `∩[A000040(n+1), A213650(n+1)]` -/
def P17315475195166523721.Spec : Prop :=
  ∀ n, (P17315475195166523721.a n : ℤ) = A213734 (n + 1)

end A213734

/-! ## A213734.P17938628194804178812

`∩[A004139(n+1), A213650(n+1)]`
-/

namespace A213734.P17938628194804178812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213650 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213734.P17938628194804178812

namespace A213734

/-- `∩[A004139(n+1), A213650(n+1)]` -/
def P17938628194804178812.Spec : Prop :=
  ∀ n, (P17938628194804178812.a n : ℤ) = A213734 (n + 1)

end A213734

/-! ## A213734.P15365923852819629710

`∩[A006005(n+1), A213650(n+1)]`
-/

namespace A213734.P15365923852819629710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213650 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213734.P15365923852819629710

namespace A213734

/-- `∩[A006005(n+1), A213650(n+1)]` -/
def P15365923852819629710.Spec : Prop :=
  ∀ n, (P15365923852819629710.a n : ℤ) = A213734 (n + 1)

end A213734

/-! ## A213734.P4613066682252046832

`∩[A008578(n+1), A213650(n+1)]`
-/

namespace A213734.P4613066682252046832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213650 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213734.P4613066682252046832

namespace A213734

/-- `∩[A008578(n+1), A213650(n+1)]` -/
def P4613066682252046832.Spec : Prop :=
  ∀ n, (P4613066682252046832.a n : ℤ) = A213734 (n + 1)

end A213734

/-! ## A213734.P7758242713803153340

`∩[A033946(n+1), A213650(n+1)]`
-/

namespace A213734.P7758242713803153340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213650 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213734.P7758242713803153340

namespace A213734

/-- `∩[A033946(n+1), A213650(n+1)]` -/
def P7758242713803153340.Spec : Prop :=
  ∀ n, (P7758242713803153340.a n : ℤ) = A213734 (n + 1)

end A213734

/-! ## A213734.P457720251690463037

`∩[A045319(n+1), A213650(n+1)]`
-/

namespace A213734.P457720251690463037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213650 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213734.P457720251690463037

namespace A213734

/-- `∩[A045319(n+1), A213650(n+1)]` -/
def P457720251690463037.Spec : Prop :=
  ∀ n, (P457720251690463037.a n : ℤ) = A213734 (n + 1)

end A213734

/-! ## A213734.P16548194025766556992

`∩[A046022(n+1), A213650(n+1)]`
-/

namespace A213734.P16548194025766556992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213650 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213734.P16548194025766556992

namespace A213734

/-- `∩[A046022(n+1), A213650(n+1)]` -/
def P16548194025766556992.Spec : Prop :=
  ∀ n, (P16548194025766556992.a n : ℤ) = A213734 (n + 1)

end A213734

/-! ## A213734.P3856972878069021223

`∩[A065091(n+1), A213650(n+1)]`
-/

namespace A213734.P3856972878069021223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213650 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213734.P3856972878069021223

namespace A213734

/-- `∩[A065091(n+1), A213650(n+1)]` -/
def P3856972878069021223.Spec : Prop :=
  ∀ n, (P3856972878069021223.a n : ℤ) = A213734 (n + 1)

end A213734

/-!
# A213735: Triangle read by rows: row n is the expansion of x^n in terms of (x+k)!/x! for decreasing k.

The programs for A213735, there is no canonical definition to state claims against.
-/

/-! ## A213735.P13537226261780265886

`T(n-1,k)+(col(n)-(row(n)+1))*T(n-1,k-1)` with `a(0)=1`
-/

namespace A213735.P13537226261780265886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n + 1 : ℤ)) * SequenceMachineLib.triUpLeft a n

end

end A213735.P13537226261780265886

/-! ## A213735.P10062805493859739502

`T(n-1,k)-T(n-1,k-1)-A025581(n)*T(n-1,k-1)` with `a(0)=1`
-/

namespace A213735.P10062805493859739502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n - A025581 n * SequenceMachineLib.triUpLeft a n

end

end A213735.P10062805493859739502

/-! ## A213735.P16190714336030508481

`A075263(n)/(C(comp[∑[n]]-n, 2)-(n+1))!`
-/

namespace A213735.P16190714336030508481
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A075263 n : ℚ) / (Nat.factorial ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ)).toNat : ℚ)

end

end A213735.P16190714336030508481

/-! ## A213735.P8696768601402633256

`A075263(n)/A119502(n)`
-/

namespace A213735.P8696768601402633256
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A075263 n : ℚ) / (A119502 n : ℚ)

end

end A213735.P8696768601402633256

/-! ## A213735.P7649160361884753165

`A075263(n)/A025581(n)!`
-/

namespace A213735.P7649160361884753165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A075263 n : ℚ) / (Nat.factorial (A025581 n).toNat : ℚ)

end

end A213735.P7649160361884753165

/-! ## A213735.P16705493035480908789

`A145661(n)%2*A008278(n+1)`
-/

namespace A213735.P16705493035480908789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A145661 n) 2 * A008278 (n + 1)

end

end A213735.P16705493035480908789

/-! ## A213735.P1506731966256758176

`A075263(n)/A233543(A061579(n))`
-/

namespace A213735.P1506731966256758176
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A075263 n : ℚ) / (A233543 (A061579 n).toNat : ℚ)

end

end A213735.P1506731966256758176

/-! ## A213735.P1347495003364576184

`A008278(n+1)*A014451(A002262(n))`
-/

namespace A213735.P1347495003364576184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008278 (n + 1) * A014451 (A002262 n).toNat

end

end A213735.P1347495003364576184

/-! ## A213735.P9609861041051297415

`A008278(n+1)*A008836(A059268(n))`
-/

namespace A213735.P9609861041051297415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008278 (n + 1) * A008836 (A059268 n).toNat

end

end A213735.P9609861041051297415

/-! ## A213735.P3925352869069512919

`A008278(n+1)*A033999(A061885(n))`
-/

namespace A213735.P3925352869069512919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008278 (n + 1) * A033999 (A061885 n).toNat

end

end A213735.P3925352869069512919

/-!
# A213738: a(n) is the smallest prime of the form n*m^q + 1 where m is an integer and q >= 2.

The programs for A213738, there is no canonical definition to state claims against.
-/

/-! ## A213738.P6678794363406776217

`A208241(2*(n+1))+A173068(A010104(3*n+2)²)`
-/

namespace A213738.P6678794363406776217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208241 (2 * (n + 1)) + A173068 (A010104 (3 * n + 2) ^ 2).toNat

end

end A213738.P6678794363406776217

/-! ## A213738.P4062119808598610198

`A208241(2*(n+1))+A173068(A010103(2*(n+1))²)`
-/

namespace A213738.P4062119808598610198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208241 (2 * (n + 1)) + A173068 (A010103 (2 * (n + 1)) ^ 2).toNat

end

end A213738.P4062119808598610198

/-! ## A213738.P3022729649005776700

`A070848(A252754(n+2)%A139450(2*(n+1)))`
-/

namespace A213738.P3022729649005776700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070848 (Int.tmod (A252754 (n + 2)) (A139450 (2 * (n + 1)))).toNat

end

end A213738.P3022729649005776700

/-!
# A213739: Numbers n such that n and n^2 are sums of two successive primes.

The programs for A213739, there is no canonical definition to state claims against.
-/

/-! ## A213739.P1646903114562104375

`∩[A001043(n+1), A074924(n+1)]`
-/

namespace A213739.P1646903114562104375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074924 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213739.P1646903114562104375

/-! ## A213739.P16335800711599150511

`∩[A011974(n+1), A074924(n+1)]`
-/

namespace A213739.P16335800711599150511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074924 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213739.P16335800711599150511

/-! ## A213739.P4348140507054271242

`∩[A074924(n+1), A164653(n+1)]`
-/

namespace A213739.P4348140507054271242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164653 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213739.P4348140507054271242

/-! ## A213739.P4463841041652667570

`∩[A074924(n+1), A031131(n)+a(n-1)]` with `a(0)=5`
-/

namespace A213739.P4463841041652667570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f2 =>
  A031131 n + f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213739.P4463841041652667570

/-! ## A213739.P17524376980338952712

`∩[A074924(n+1), A096277(n)-a(n-1)]` with `a(0)=5`
-/

namespace A213739.P17524376980338952712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f2 =>
  A096277 n - f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213739.P17524376980338952712

/-! ## A213739.P15254863681829526655

`∩[A000040(n+1)+A000040(n+2), A074924(n+1)]`
-/

namespace A213739.P15254863681829526655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + A000040 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074924 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213739.P15254863681829526655

/-! ## A213739.P15444061822433563218

`∩[2*A139013(n+1), A001043(n+1)]`
-/

namespace A213739.P15444061822433563218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A139013 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213739.P15444061822433563218

/-! ## A213739.P1218845307635870716

`∩[2*A139013(n+1), A011974(n+1)]`
-/

namespace A213739.P1218845307635870716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A139013 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213739.P1218845307635870716

/-! ## A213739.P7966785871292303852

`∩[2*A139013(n+1), A000040(n+1)+A000040(n+2)]`
-/

namespace A213739.P7966785871292303852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A139013 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + A000040 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213739.P7966785871292303852

/-!
# A213740: a(n) is the smallest prime of the form n*m^q - 1 where m is an integer > 1 and q >= 2.

The programs for A213740, there is no canonical definition to state claims against.
-/

/-! ## A213740.P1889491587156401080

`A110359(A377852(n+1))`
-/

namespace A213740.P1889491587156401080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110359 (A377852 (n + 1)).toNat

end

end A213740.P1889491587156401080

/-!
# A213741: Numbers n such that the sum of the first n primes is divisible by exactly 3 prime powers (not including 1).

The programs for A213741, the canonical program `A213741.P4892750355617505857` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213741 has offset 1).

The definition of A213741 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2285 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213741.P4892750355617505857

`eq[3, A102862(1+n)]+1`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A213741

/-- `eq[3, A102862(1+n)]+1` -/
def P4892750355617505857.Spec : Prop :=
  ∀ n, (P4892750355617505857.a n : ℤ) = A213741 (n + 1)

theorem P4892750355617505857.correct : P4892750355617505857.Spec := by
  intro n
  simp only [A213741, Nat.add_sub_cancel]

end A213741

/-! ## A213741.P3624883732059650242

`eq[3, A102862(n^floor(atan(n)))]`
-/

namespace A213741.P3624883732059650242
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102862 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A213741.P3624883732059650242

namespace A213741

/-- `eq[3, A102862(n^floor(atan(n)))]` -/
def P3624883732059650242.Spec : Prop :=
  ∀ n, (P3624883732059650242.a n : ℤ) = A213741 (n + 1)

end A213741

/-! ## A213741.P7314961371546489104

`A020725(eq[3, A102862(n+1)])`
-/

namespace A213741.P7314961371546489104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102862 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A213741.P7314961371546489104

namespace A213741

/-- `A020725(eq[3, A102862(n+1)])` -/
def P7314961371546489104.Spec : Prop :=
  ∀ n, P7314961371546489104.a n = A213741 (n + 1)

end A213741

/-! ## A213741.P8432389224273810338

`eq[3, A102862(A000007(n)+n)]`
-/

namespace A213741.P8432389224273810338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102862 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A213741.P8432389224273810338

namespace A213741

/-- `eq[3, A102862(A000007(n)+n)]` -/
def P8432389224273810338.Spec : Prop :=
  ∀ n, (P8432389224273810338.a n : ℤ) = A213741 (n + 1)

end A213741

/-! ## A213741.P631629300686445833

`eq[3, A102862(A000038(n)+n)]`
-/

namespace A213741.P631629300686445833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102862 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A213741.P631629300686445833

namespace A213741

/-- `eq[3, A102862(A000038(n)+n)]` -/
def P631629300686445833.Spec : Prop :=
  ∀ n, (P631629300686445833.a n : ℤ) = A213741 (n + 1)

end A213741

/-! ## A213741.P16244042969227435333

`eq[3, A102862(xor(n, A000007(n)))]`
-/

namespace A213741.P16244042969227435333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102862 (Int.xor (n : ℤ) (A000007 n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A213741.P16244042969227435333

namespace A213741

/-- `eq[3, A102862(xor(n, A000007(n)))]` -/
def P16244042969227435333.Spec : Prop :=
  ∀ n, (P16244042969227435333.a n : ℤ) = A213741 (n + 1)

end A213741

/-! ## A213741.P6855225386647594074

`eq[3, A102862(A065033(2*n))]`
-/

namespace A213741.P6855225386647594074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102862 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A213741.P6855225386647594074

namespace A213741

/-- `eq[3, A102862(A065033(2*n))]` -/
def P6855225386647594074.Spec : Prop :=
  ∀ n, (P6855225386647594074.a n : ℤ) = A213741 (n + 1)

end A213741

/-! ## A213741.P4214619875810267232

`eq[3, A102862(A233583(n+1))]`
-/

namespace A213741.P4214619875810267232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102862 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A213741.P4214619875810267232

namespace A213741

/-- `eq[3, A102862(A233583(n+1))]` -/
def P4214619875810267232.Spec : Prop :=
  ∀ n, (P4214619875810267232.a n : ℤ) = A213741 (n + 1)

end A213741

/-! ## A213741.P17343829605814972328

`eq[3, ∑{e}[A007504(n), #]]`
-/

namespace A213741.P17343829605814972328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A213741.P17343829605814972328

namespace A213741

/-- `eq[3, ∑{e}[A007504(n), #]]` -/
def P17343829605814972328.Spec : Prop :=
  ∀ n, (P17343829605814972328.a n : ℤ) = A213741 (n + 1)

end A213741

/-!
# A213742: Triangle of numbers C^(3)(n,k) of combinations with repetitions from n different elements over k for each of them not more than three appearances allowed.

The programs for A213742, the canonical program `A213742.P11242666316907526962` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213742 has offset 0).

The definition of A213742 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2626 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213742.P6208052461117124276

`A008287(n-row(n)+A003056(n)²)`
-/

namespace A213742.P6208052461117124276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008287 ((n : ℤ) - (SequenceMachineLib.triRow n : ℤ) + A003056 n ^ 2).toNat

end

end A213742.P6208052461117124276

namespace A213742

/-- `A008287(n-row(n)+A003056(n)²)` -/
def P6208052461117124276.Spec : Prop :=
  ∀ n, P6208052461117124276.a n = A213742 n

end A213742

/-! ## A213742.P11242666316907526962

`A213887(A245300(n)+A025581(n))`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A213742

/-- `A213887(A245300(n)+A025581(n))` -/
def P11242666316907526962.Spec : Prop :=
  ∀ n, P11242666316907526962.a n = A213742 n

theorem P11242666316907526962.correct : P11242666316907526962.Spec := by
  intro n
  simp only [A213742]

end A213742

/-! ## A213742.P17540735221814003350

`A059481(n)-A058348(A055934(n))`
-/

namespace A213742.P17540735221814003350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059481 n - A058348 (A055934 n).toNat

end

end A213742.P17540735221814003350

namespace A213742

/-- `A059481(n)-A058348(A055934(n))` -/
def P17540735221814003350.Spec : Prop :=
  ∀ n, P17540735221814003350.a n = A213742 n

end A213742

/-! ## A213742.P12632297108640171254

`A213808(n)-A058348(A055934(n))`
-/

namespace A213742.P12632297108640171254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213808 n - A058348 (A055934 n).toNat

end

end A213742.P12632297108640171254

namespace A213742

/-- `A213808(n)-A058348(A055934(n))` -/
def P12632297108640171254.Spec : Prop :=
  ∀ n, P12632297108640171254.a n = A213742 n

end A213742

/-!
# A213743: Triangle T(n,k), read by rows, of numbers T(n,k)=C^(4)(n,k) of combinations with repetitions from n different elements over k for each of them not more than four appearances allowed.

The programs for A213743, there is no canonical definition to state claims against.
-/

/-! ## A213743.P16493827819156809944

`A213888(A245300(n)+A025581(n))`
-/

namespace A213743.P16493827819156809944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213888 (A245300 n + A025581 n).toNat

end

end A213743.P16493827819156809944

/-!
# A213748: Principal diagonal of the convolution array A213747.

The programs for A213748, the canonical program `A213748.P11431545761734243680` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213748 has offset 1).

The definition of A213748 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213748.P11431545761734243680

`2-2^(n+1)+4^(n+1)*n+n+1`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213748

/-- `2-2^(n+1)+4^(n+1)*n+n+1` -/
def P11431545761734243680.Spec : Prop :=
  ∀ n, P11431545761734243680.a n = A213748 (n + 1)

theorem P11431545761734243680.correct : P11431545761734243680.Spec := by
  intro n
  simp only [A213748, Nat.add_sub_cancel]

end A213748

/-! ## A213748.P12510071792942461268

`A213747((n+1)²+n²)`
-/

namespace A213748.P12510071792942461268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213747 ((n + 1) ^ 2 + n ^ 2)

end

end A213748.P12510071792942461268

namespace A213748

/-- `A213747((n+1)²+n²)` -/
def P12510071792942461268.Spec : Prop :=
  ∀ n, P12510071792942461268.a n = A213748 (n + 1)

end A213748

/-!
# A213749: Antidiagonal sums of the convolution array A213747.

The programs for A213749, the canonical program `A213749.P6238143543725308238` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213749 has offset 1).

The definition of A213749 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213749.P7286692653027181760

`1/2*(1+n+1)*(4-2^(2+n+1)+n+1+2^(1+n+1)*(n+1))`
-/

namespace A213749.P7286692653027181760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * ((1 + (n + 1) : ℤ) * (4 - (2 ^ (2 + (n + 1)) : ℤ) + (n + 1 : ℤ) + (2 ^ (1 + (n + 1)) * (n + 1) : ℤ)) : ℚ)

end

end A213749.P7286692653027181760

namespace A213749

/-- `1/2*(1+n+1)*(4-2^(2+n+1)+n+1+2^(1+n+1)*(n+1))` -/
def P7286692653027181760.Spec : Prop :=
  ∀ n, P7286692653027181760.a n = (A213749 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7286692653027181760.correct : P7286692653027181760.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A213749, Nat.add_sub_cancel, A213749.P7286692653027181760.a, A213749.P6238143543725308238.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A213749

/-! ## A213749.P6238143543725308238

`ogf((1-2x^2)/(1-9x+33x^2-63x^3+66x^4-36x^5+8x^6))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213749

/-- `ogf((1-2x^2)/(1-9x+33x^2-63x^3+66x^4-36x^5+8x^6))` -/
def P6238143543725308238.Spec : Prop :=
  ∀ n, P6238143543725308238.a n = A213749 (n + 1)

theorem P6238143543725308238.correct : P6238143543725308238.Spec := by
  intro n
  simp only [A213749, Nat.add_sub_cancel]

end A213749

/-! ## A213749.P5405083127719410341

`∑[∑[n*A129954(1+n)+1]]`
-/

namespace A213749.P5405083127719410341
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A129954 (1 + n) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213749.P5405083127719410341

namespace A213749

/-- `∑[∑[n*A129954(1+n)+1]]` -/
def P5405083127719410341.Spec : Prop :=
  ∀ n, P5405083127719410341.a n = A213749 (n + 1)

end A213749

/-! ## A213749.P14249331750364485777

`A091135(n)-A045618(n)`
-/

namespace A213749.P14249331750364485777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091135 n - A045618 n

end

end A213749.P14249331750364485777

namespace A213749

/-- `A091135(n)-A045618(n)` -/
def P14249331750364485777.Spec : Prop :=
  ∀ n, P14249331750364485777.a n = A213749 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P14249331750364485777.correct : P14249331750364485777.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A213749, Nat.add_sub_cancel, A213749.P14249331750364485777.a, A213749.P6238143543725308238.a, A045618, A045618.P16738991353215400118.a, A091135, A091135.P6015780726055354531.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, -2] [1, -9, 33, -63, 66, -36, 8] [1] [1, -9, 33, -63, 66, -36, 8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [2, -3] [1, -9, 33, -63, 66, -36, 8] [1] [1, -9, 33, -63, 66, -36, 8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A213749

/-! ## A213749.P15036579846370407289

`∑[A055580(n)+∑[A000337(n)]]`
-/

namespace A213749.P15036579846370407289
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000337 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055580 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213749.P15036579846370407289

namespace A213749

/-- `∑[A055580(n)+∑[A000337(n)]]` -/
def P15036579846370407289.Spec : Prop :=
  ∀ n, P15036579846370407289.a n = A213749 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15036579846370407289.correct : P15036579846370407289.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213749] [A213749.P15036579846370407289.f2, A213749.P15036579846370407289.f1, A213749.P15036579846370407289.a, A213749.P6238143543725308238.a] [A000337, A000337.P10298485350018343423.a, A055580, A055580.P7902495367089633892.a]

end A213749

/-! ## A213749.P9317268772018359414

`A068605(n+2)-A213583(n+1)`
-/

namespace A213749.P9317268772018359414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068605 (n + 2) - A213583 (n + 1)

end

end A213749.P9317268772018359414

namespace A213749

/-- `A068605(n+2)-A213583(n+1)` -/
def P9317268772018359414.Spec : Prop :=
  ∀ n, P9317268772018359414.a n = A213749 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9317268772018359414.correct : P9317268772018359414.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213749] [A213749.P9317268772018359414.a, A213749.P6238143543725308238.a] [A068605, A068605.P17851244163823024288.a, A213583, A213583.P1619613721083656805.a]

end A213749

/-! ## A213749.P3840142213244888459

`A045889(n)+A055581(n)-A045618(n)`
-/

namespace A213749.P3840142213244888459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045889 n + (A055581 n - A045618 n)

end

end A213749.P3840142213244888459

namespace A213749

/-- `A045889(n)+A055581(n)-A045618(n)` -/
def P3840142213244888459.Spec : Prop :=
  ∀ n, P3840142213244888459.a n = A213749 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P3840142213244888459.correct : P3840142213244888459.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A213749, Nat.add_sub_cancel, A213749.P3840142213244888459.a, A213749.P6238143543725308238.a, A045618, A045618.P16738991353215400118.a, A045889, A045889.P15056144200961314614.a, A055581, A055581.P13846569690494246256.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, -2] [1, -9, 33, -63, 66, -36, 8] [1] [1, -9, 33, -63, 66, -36, 8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -7, 19, -25, 16, -4] [1, -2] [1, -9, 33, -63, 66, -36, 8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A213749

/-! ## A213749.P3143626226373723139

`A090981(∑[n+2]+3)`
-/

namespace A213749.P3143626226373723139
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090981 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A213749.P3143626226373723139

namespace A213749

/-- `A090981(∑[n+2]+3)` -/
def P3143626226373723139.Spec : Prop :=
  ∀ n, P3143626226373723139.a n = A213749 (n + 1)

end A213749

/-! ## A213749.P1332925566066775295

`A246187((n+1)²+(n+2)²)`
-/

namespace A213749.P1332925566066775295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246187 ((n + 1) ^ 2 + (n + 2) ^ 2)

end

end A213749.P1332925566066775295

namespace A213749

/-- `A246187((n+1)²+(n+2)²)` -/
def P1332925566066775295.Spec : Prop :=
  ∀ n, P1332925566066775295.a n = A213749 (n + 1)

end A213749

/-!
# A213750: Rectangular array: (row n) = b**c, where b(h) = h, c(h) = 2*(n-1+h)-1, n>=1, h>=1, and ** = convolution.

The programs for A213750, the canonical program `A213750.P11543633709042919296` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213750 has offset 1).

The definition of A213750 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213750.P2748823132850816196

`2*(T(n-1,k)+row(n))+1-T(n-2,k)` with `a(0)=1`
-/

namespace A213750.P2748823132850816196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n : ℤ)) + 1 - SequenceMachineLib.triUp2 a n

end

end A213750.P2748823132850816196

namespace A213750

/-- `2*(T(n-1,k)+row(n))+1-T(n-2,k)` -/
def P2748823132850816196.Spec : Prop :=
  ∀ n, P2748823132850816196.a n = A213750 (n + 1)

end A213750

/-! ## A213750.P5980430713079293946

`T(n-1,k)+(row(n)+1)²-col(n)²` with `a(0)=1`
-/

namespace A213750.P5980430713079293946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (((SequenceMachineLib.triRow n + 1) ^ 2 : ℤ) - (SequenceMachineLib.triCol n ^ 2 : ℤ))

end

end A213750.P5980430713079293946

namespace A213750

/-- `T(n-1,k)+(row(n)+1)²-col(n)²` -/
def P5980430713079293946.Spec : Prop :=
  ∀ n, P5980430713079293946.a n = A213750 (n + 1)

end A213750

/-! ## A213750.P14547585580358366261

`A094728(1+n)+T(n-1,k)` with `a(0)=1`
-/

namespace A213750.P14547585580358366261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A094728 (1 + n) + SequenceMachineLib.triUp a n

end

end A213750.P14547585580358366261

namespace A213750

/-- `A094728(1+n)+T(n-1,k)` -/
def P14547585580358366261.Spec : Prop :=
  ∀ n, P14547585580358366261.a n = A213750 (n + 1)

end A213750

/-! ## A213750.P5785677507074671280

`A213752(n+1)-T(n-1,k)` with `a(0)=1`
-/

namespace A213750.P5785677507074671280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A213752 (n + 1) - SequenceMachineLib.triUp a n

end

end A213750.P5785677507074671280

namespace A213750

/-- `A213752(n+1)-T(n-1,k)` -/
def P5785677507074671280.Spec : Prop :=
  ∀ n, P5785677507074671280.a n = A213750 (n + 1)

end A213750

/-! ## A213750.P18176528916194088140

`2*(n+1)-A092283(n+1)+T(n-1,k)+row(n)+row(n)+1` with `a(0)=1`
-/

namespace A213750.P18176528916194088140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 * (n + 1) : ℤ) - A092283 (n + 1) + (SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n : ℤ) + (SequenceMachineLib.triRow n + 1 : ℤ))

end

end A213750.P18176528916194088140

namespace A213750

/-- `2*(n+1)-A092283(n+1)+T(n-1,k)+row(n)+row(n)+1` -/
def P18176528916194088140.Spec : Prop :=
  ∀ n, P18176528916194088140.a n = A213750 (n + 1)

end A213750

/-! ## A213750.P13408660141824552380

`A213819(n+1)-A213500(n+1)`
-/

namespace A213750.P13408660141824552380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213819 (n + 1) - A213500 (n + 1)

end

end A213750.P13408660141824552380

namespace A213750

/-- `A213819(n+1)-A213500(n+1)` -/
def P13408660141824552380.Spec : Prop :=
  ∀ n, P13408660141824552380.a n = A213750 (n + 1)

end A213750

/-! ## A213750.P11543633709042919296

`2*A213500(n+1)-abs(A122432(n))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A213750

/-- `2*A213500(n+1)-abs(A122432(n))` -/
def P11543633709042919296.Spec : Prop :=
  ∀ n, P11543633709042919296.a n = A213750 (n + 1)

theorem P11543633709042919296.correct : P11543633709042919296.Spec := by
  intro n
  simp only [A213750, Nat.add_sub_cancel]

end A213750

/-! ## A213750.P8007776846714937648

`(A213761(n+1)+A213500(n+1))/2`
-/

namespace A213750.P8007776846714937648
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213761 (n + 1) + A213500 (n + 1) : ℚ) / 2

end

end A213750.P8007776846714937648

namespace A213750

/-- `(A213761(n+1)+A213500(n+1))/2` -/
def P8007776846714937648.Spec : Prop :=
  ∀ n, P8007776846714937648.a n = (A213750 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8007776846714937648.correct : P8007776846714937648.Spec := by
  intro n
  simp only [A213750, Nat.add_sub_cancel, A213750.P8007776846714937648.a, A213750.P11543633709042919296.a, A122432, A122432.P16515211422386222308.a, A213500, A213500.P10415559373979276509.a, A213761, A213761.P7356628059179805218.a, A000292, A000292.P18322089543142633594.a, A004736, A004736.P10337537277358081527.a, A025581, A025581.P16112744757063613497.a, A089594, A089594.P11384896157500879908.a, A104633, A104633.P310418357099449208.a, A000217, A000217.P10269402890581615239.a, A002024, A002024.P11700297927830783882.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213750

/-! ## A213750.P11180868881956118108

`2*A213752(n+1)-A213833(n+1)`
-/

namespace A213750.P11180868881956118108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213752 (n + 1) - A213833 (n + 1)

end

end A213750.P11180868881956118108

namespace A213750

/-- `2*A213752(n+1)-A213833(n+1)` -/
def P11180868881956118108.Spec : Prop :=
  ∀ n, P11180868881956118108.a n = A213750 (n + 1)

end A213750

/-! ## A213750.P16876660453031067032

`2*A213761(n+1)-A213835(n+1)`
-/

namespace A213750.P16876660453031067032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213761 (n + 1) - A213835 (n + 1)

end

end A213750.P16876660453031067032

namespace A213750

/-- `2*A213761(n+1)-A213835(n+1)` -/
def P16876660453031067032.Spec : Prop :=
  ∀ n, P16876660453031067032.a n = A213750 (n + 1)

end A213750

/-! ## A213750.P4209502672381987657

`(A213847(n+1)-A213752(n+1))/2`
-/

namespace A213750.P4209502672381987657
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213847 (n + 1) - A213752 (n + 1) : ℚ) / 2

end

end A213750.P4209502672381987657

namespace A213750

/-- `(A213847(n+1)-A213752(n+1))/2` -/
def P4209502672381987657.Spec : Prop :=
  ∀ n, P4209502672381987657.a n = (A213750 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4209502672381987657.correct : P4209502672381987657.Spec := by
  intro n
  simp only [A213750, Nat.add_sub_cancel, A213750.P4209502672381987657.a, A213750.P11543633709042919296.a, A122432, A122432.P16515211422386222308.a, A213500, A213500.P10415559373979276509.a, A213752, A213752.P6712457032791748921.a, A213847, A213847.P13086117806875613018.a, A000292, A000292.P18322089543142633594.a, A004736, A004736.P10337537277358081527.a, A025581, A025581.P16112744757063613497.a, A055461, A055461.P13333228572909301680.a, A089594, A089594.P11384896157500879908.a, A104633, A104633.P310418357099449208.a, A213751, A213751.P16813503874429268793.a, A000217, A000217.P10269402890581615239.a, A002024, A002024.P11700297927830783882.a, A062707, A062707.P16581809348093358218.a, A104634, A104634.P15724108096827104955.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213750

/-! ## A213750.P8505335263758246375

`2*A213500(n+1)-A000217(A004736(n+1))`
-/

namespace A213750.P8505335263758246375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213500 (n + 1) - A000217 (A004736 (n + 1)).toNat

end

end A213750.P8505335263758246375

namespace A213750

/-- `2*A213500(n+1)-A000217(A004736(n+1))` -/
def P8505335263758246375.Spec : Prop :=
  ∀ n, P8505335263758246375.a n = A213750 (n + 1)

end A213750

/-! ## A213750.P596939085468039360

`A104634(n+1)+A062707(A007401(n+1))`
-/

namespace A213750.P596939085468039360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104634 (n + 1) + A062707 (A007401 (n + 1)).toNat

end

end A213750.P596939085468039360

namespace A213750

/-- `A104634(n+1)+A062707(A007401(n+1))` -/
def P596939085468039360.Spec : Prop :=
  ∀ n, P596939085468039360.a n = A213750 (n + 1)

end A213750

/-! ## A213750.P3715714452652972731

`A213751(n+1)+A004247(A007401(n+1))`
-/

namespace A213750.P3715714452652972731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213751 (n + 1) + A004247 (A007401 (n + 1)).toNat

end

end A213750.P3715714452652972731

namespace A213750

/-- `A213751(n+1)+A004247(A007401(n+1))` -/
def P3715714452652972731.Spec : Prop :=
  ∀ n, P3715714452652972731.a n = A213750 (n + 1)

end A213750

/-! ## A213750.P15324670070241057700

`A104634(A245300(n)+A002260(n+1))`
-/

namespace A213750.P15324670070241057700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104634 (A245300 n + A002260 (n + 1)).toNat

end

end A213750.P15324670070241057700

namespace A213750

/-- `A104634(A245300(n)+A002260(n+1))` -/
def P15324670070241057700.Spec : Prop :=
  ∀ n, P15324670070241057700.a n = A213750 (n + 1)

end A213750

/-! ## A213750.P3762717660843457850

`A271916(A292565(n+1))`
-/

namespace A213750.P3762717660843457850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271916 (A292565 (n + 1)).toNat

end

end A213750.P3762717660843457850

namespace A213750

/-- `A271916(A292565(n+1))` -/
def P3762717660843457850.Spec : Prop :=
  ∀ n, P3762717660843457850.a n = A213750 (n + 1)

end A213750

/-! ## A213750.P8000837157130402232

`A213835(n+1)-A005843(A213835(n+1)-A213761(n+1))`
-/

namespace A213750.P8000837157130402232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213835 (n + 1) - A005843 (A213835 (n + 1) - A213761 (n + 1)).toNat

end

end A213750.P8000837157130402232

namespace A213750

/-- `A213835(n+1)-A005843(A213835(n+1)-A213761(n+1))` -/
def P8000837157130402232.Spec : Prop :=
  ∀ n, P8000837157130402232.a n = A213750 (n + 1)

end A213750

/-! ## A213750.P4155220804985278109

`A005843(A213500(n+1))-abs(A122432(n))`
-/

namespace A213750.P4155220804985278109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A213500 (n + 1)).toNat - |A122432 n|

end

end A213750.P4155220804985278109

namespace A213750

/-- `A005843(A213500(n+1))-abs(A122432(n))` -/
def P4155220804985278109.Spec : Prop :=
  ∀ n, P4155220804985278109.a n = A213750 (n + 1)

end A213750

/-! ## A213750.P1345581622341658484

`A213500(n+1)+A029578(A213761(n+1)-A213500(n+1))`
-/

namespace A213750.P1345581622341658484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213500 (n + 1) + A029578 (A213761 (n + 1) - A213500 (n + 1)).toNat

end

end A213750.P1345581622341658484

namespace A213750

/-- `A213500(n+1)+A029578(A213761(n+1)-A213500(n+1))` -/
def P1345581622341658484.Spec : Prop :=
  ∀ n, P1345581622341658484.a n = A213750 (n + 1)

end A213750

/-!
# A213751: Rectangular array: (row n) = b**c, where b(h) = 2*h-1, c(h) = n-1+h, n>=1, h>=1, and ** = convolution.

The programs for A213751, the canonical program `A213751.P16813503874429268793` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213751 has offset 1).

The definition of A213751 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213751.P16813503874429268793

`A104634(1+n)+A062707(n)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A213751

/-- `A104634(1+n)+A062707(n)` -/
def P16813503874429268793.Spec : Prop :=
  ∀ n, P16813503874429268793.a n = A213751 (n + 1)

theorem P16813503874429268793.correct : P16813503874429268793.Spec := by
  intro n
  simp only [A213751, Nat.add_sub_cancel]

end A213751

/-! ## A213751.P9524528668274621580

`A213821(n+1)-A213500(n+1)`
-/

namespace A213751.P9524528668274621580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213821 (n + 1) - A213500 (n + 1)

end

end A213751.P9524528668274621580

namespace A213751

/-- `A213821(n+1)-A213500(n+1)` -/
def P9524528668274621580.Spec : Prop :=
  ∀ n, P9524528668274621580.a n = A213751 (n + 1)

end A213751

/-! ## A213751.P6679845947471394334

`2*A213500(n+1)-A049777(n+1)`
-/

namespace A213751.P6679845947471394334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213500 (n + 1) - A049777 (n + 1)

end

end A213751.P6679845947471394334

namespace A213751

/-- `2*A213500(n+1)-A049777(n+1)` -/
def P6679845947471394334.Spec : Prop :=
  ∀ n, P6679845947471394334.a n = A213751 (n + 1)

end A213751

/-! ## A213751.P12949762739344102540

`(A213836(n+1)+A049777(n+1))/2`
-/

namespace A213751.P12949762739344102540
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213836 (n + 1) + A049777 (n + 1) : ℚ) / 2

end

end A213751.P12949762739344102540

namespace A213751

/-- `(A213836(n+1)+A049777(n+1))/2` -/
def P12949762739344102540.Spec : Prop :=
  ∀ n, P12949762739344102540.a n = (A213751 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12949762739344102540.correct : P12949762739344102540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213751] [A213751.P12949762739344102540.a, A213751.P16813503874429268793.a] [A049777, A049777.P4000231892958571332.a, A062707, A062707.P16581809348093358218.a, A104634, A104634.P15724108096827104955.a, A213836, A213836.P17768799626868477303.a]

end A213751

/-! ## A213751.P15690389594529095257

`(A213752(n+1)+A055461(n+1))/2`
-/

namespace A213751.P15690389594529095257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213752 (n + 1) + A055461 (n + 1) : ℚ) / 2

end

end A213751.P15690389594529095257

namespace A213751

/-- `(A213752(n+1)+A055461(n+1))/2` -/
def P15690389594529095257.Spec : Prop :=
  ∀ n, P15690389594529095257.a n = (A213751 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15690389594529095257.correct : P15690389594529095257.Spec := by
  intro n
  simp only [A213751, Nat.add_sub_cancel, A213751.P15690389594529095257.a, A213751.P16813503874429268793.a, A055461, A055461.P13333228572909301680.a, A062707, A062707.P16581809348093358218.a, A104634, A104634.P15724108096827104955.a, A213752, A213752.P6712457032791748921.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213751

/-! ## A213751.P3646390844537922551

`(A213771(n+1)+A213500(n+1))/2`
-/

namespace A213751.P3646390844537922551
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213771 (n + 1) + A213500 (n + 1) : ℚ) / 2

end

end A213751.P3646390844537922551

namespace A213751

/-- `(A213771(n+1)+A213500(n+1))/2` -/
def P3646390844537922551.Spec : Prop :=
  ∀ n, P3646390844537922551.a n = (A213751 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3646390844537922551.correct : P3646390844537922551.Spec := by
  intro n
  simp only [A213751, Nat.add_sub_cancel, A213751.P3646390844537922551.a, A213751.P16813503874429268793.a, A062707, A062707.P16581809348093358218.a, A104634, A104634.P15724108096827104955.a, A213500, A213500.P10415559373979276509.a, A213771, A213771.P15097200566803793023.a, A000292, A000292.P18322089543142633594.a, A025581, A025581.P16112744757063613497.a, A104633, A104633.P310418357099449208.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213751

/-! ## A213751.P17223539063294779518

`2*A213771(n+1)-A213836(n+1)`
-/

namespace A213751.P17223539063294779518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213771 (n + 1) - A213836 (n + 1)

end

end A213751.P17223539063294779518

namespace A213751

/-- `2*A213771(n+1)-A213836(n+1)` -/
def P17223539063294779518.Spec : Prop :=
  ∀ n, P17223539063294779518.a n = A213751 (n + 1)

end A213751

/-! ## A213751.P10187604306255851369

`(A213844(n+1)-A213752(n+1))/2`
-/

namespace A213751.P10187604306255851369
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213844 (n + 1) - A213752 (n + 1) : ℚ) / 2

end

end A213751.P10187604306255851369

namespace A213751

/-- `(A213844(n+1)-A213752(n+1))/2` -/
def P10187604306255851369.Spec : Prop :=
  ∀ n, P10187604306255851369.a n = (A213751 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10187604306255851369.correct : P10187604306255851369.Spec := by
  intro n
  simp only [A213751, Nat.add_sub_cancel, A213751.P10187604306255851369.a, A213751.P16813503874429268793.a, A062707, A062707.P16581809348093358218.a, A104634, A104634.P15724108096827104955.a, A213752, A213752.P6712457032791748921.a, A213844, A213844.P11503971655518464143.a, A055461, A055461.P13333228572909301680.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213751

/-! ## A213751.P2770411523933648620

`A082652(A038722(n+1))+A062707(n)`
-/

namespace A213751.P2770411523933648620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082652 (A038722 (n + 1)).toNat + A062707 n

end

end A213751.P2770411523933648620

namespace A213751

/-- `A082652(A038722(n+1))+A062707(n)` -/
def P2770411523933648620.Spec : Prop :=
  ∀ n, P2770411523933648620.a n = A213751 (n + 1)

end A213751

/-! ## A213751.P16975523731726206798

`A274602(n+1)+A047732(A025581(n))`
-/

namespace A213751.P16975523731726206798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274602 (n + 1) + A047732 (A025581 n).toNat

end

end A213751.P16975523731726206798

namespace A213751

/-- `A274602(n+1)+A047732(A025581(n))` -/
def P16975523731726206798.Spec : Prop :=
  ∀ n, P16975523731726206798.a n = A213751 (n + 1)

end A213751

/-! ## A213751.P15013029497574922198

`A213849(A185868(n+1))`
-/

namespace A213751.P15013029497574922198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213849 (A185868 (n + 1)).toNat

end

end A213751.P15013029497574922198

namespace A213751

/-- `A213849(A185868(n+1))` -/
def P15013029497574922198.Spec : Prop :=
  ∀ n, P15013029497574922198.a n = A213751 (n + 1)

end A213751

/-! ## A213751.P1959261509297645880

`A213752(n+1)-A014682(A213841(n+1)-A213752(n+1))`
-/

namespace A213751.P1959261509297645880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213752 (n + 1) - A014682 (A213841 (n + 1) - A213752 (n + 1)).toNat

end

end A213751.P1959261509297645880

namespace A213751

/-- `A213752(n+1)-A014682(A213841(n+1)-A213752(n+1))` -/
def P1959261509297645880.Spec : Prop :=
  ∀ n, P1959261509297645880.a n = A213751 (n + 1)

end A213751

/-! ## A213751.P146762861990777858

`A014682((A213844(n+1)+A055461(n+1))/2)`
-/

namespace A213751.P146762861990777858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (SequenceMachineLib.roundAway ((A213844 (n + 1) + A055461 (n + 1) : ℚ) / 2)).toNat

end

end A213751.P146762861990777858

namespace A213751

/-- `A014682((A213844(n+1)+A055461(n+1))/2)` -/
def P146762861990777858.Spec : Prop :=
  ∀ n, P146762861990777858.a n = A213751 (n + 1)

end A213751

/-! ## A213751.P11028738990576588232

`A005843(A213500(n+1))-A049777(n+1)`
-/

namespace A213751.P11028738990576588232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A213500 (n + 1)).toNat - A049777 (n + 1)

end

end A213751.P11028738990576588232

namespace A213751

/-- `A005843(A213500(n+1))-A049777(n+1)` -/
def P11028738990576588232.Spec : Prop :=
  ∀ n, P11028738990576588232.a n = A213751 (n + 1)

end A213751

/-! ## A213751.P12888974736314596037

`A213752(n+1)-A004525(A213841(n+1)-A213752(n+1))`
-/

namespace A213751.P12888974736314596037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213752 (n + 1) - A004525 (A213841 (n + 1) - A213752 (n + 1)).toNat

end

end A213751.P12888974736314596037

namespace A213751

/-- `A213752(n+1)-A004525(A213841(n+1)-A213752(n+1))` -/
def P12888974736314596037.Spec : Prop :=
  ∀ n, P12888974736314596037.a n = A213751 (n + 1)

end A213751

/-! ## A213751.P10219788644713768197

`A213752(n+1)-A026741(A213841(n+1)-A213752(n+1))`
-/

namespace A213751.P10219788644713768197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213752 (n + 1) - A026741 (A213841 (n + 1) - A213752 (n + 1)).toNat

end

end A213751.P10219788644713768197

namespace A213751

/-- `A213752(n+1)-A026741(A213841(n+1)-A213752(n+1))` -/
def P10219788644713768197.Spec : Prop :=
  ∀ n, P10219788644713768197.a n = A213751 (n + 1)

end A213751

/-! ## A213751.P1856315368135021765

`A004525(A213836(n+1)+A049777(n+1))`
-/

namespace A213751.P1856315368135021765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A213836 (n + 1) + A049777 (n + 1)).toNat

end

end A213751.P1856315368135021765

namespace A213751

/-- `A004525(A213836(n+1)+A049777(n+1))` -/
def P1856315368135021765.Spec : Prop :=
  ∀ n, P1856315368135021765.a n = A213751 (n + 1)

end A213751

/-! ## A213751.P15978769402888260982

`A110654(A213836(n+1)+A049777(n+1))`
-/

namespace A213751.P15978769402888260982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A213836 (n + 1) + A049777 (n + 1)).toNat

end

end A213751.P15978769402888260982

namespace A213751

/-- `A110654(A213836(n+1)+A049777(n+1))` -/
def P15978769402888260982.Spec : Prop :=
  ∀ n, P15978769402888260982.a n = A213751 (n + 1)

end A213751

/-! ## A213751.P3947407442156874971

`A026741((A213844(n+1)+A055461(n+1))/2)`
-/

namespace A213751.P3947407442156874971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (SequenceMachineLib.roundAway ((A213844 (n + 1) + A055461 (n + 1) : ℚ) / 2)).toNat

end

end A213751.P3947407442156874971

namespace A213751

/-- `A026741((A213844(n+1)+A055461(n+1))/2)` -/
def P3947407442156874971.Spec : Prop :=
  ∀ n, P3947407442156874971.a n = A213751 (n + 1)

end A213751

/-!
# A213752: Rectangular array: (row n) = b**c, where b(h) = 2*h-1, c(h) = b(n-1+h), n>=1, h>=1, and ** = convolution.

The programs for A213752, the canonical program `A213752.P6712457032791748921` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213752 has offset 1).

The definition of A213752 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213752.P6712457032791748921

`2*A213751(n+1)-A055461(n+1)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A213752

/-- `2*A213751(n+1)-A055461(n+1)` -/
def P6712457032791748921.Spec : Prop :=
  ∀ n, P6712457032791748921.a n = A213752 (n + 1)

theorem P6712457032791748921.correct : P6712457032791748921.Spec := by
  intro n
  simp only [A213752, Nat.add_sub_cancel]

end A213752

/-! ## A213752.P1758552170149435626

`(A213841(n+1)+A055461(n+1))/2`
-/

namespace A213752.P1758552170149435626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213841 (n + 1) + A055461 (n + 1) : ℚ) / 2

end

end A213752.P1758552170149435626

namespace A213752

/-- `(A213841(n+1)+A055461(n+1))/2` -/
def P1758552170149435626.Spec : Prop :=
  ∀ n, P1758552170149435626.a n = (A213752 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1758552170149435626.correct : P1758552170149435626.Spec := by
  intro n
  simp only [A213752, Nat.add_sub_cancel, A213752.P1758552170149435626.a, A213752.P6712457032791748921.a, A055461, A055461.P13333228572909301680.a, A213751, A213751.P16813503874429268793.a, A213841, A213841.P5709133087758580350.a, A062707, A062707.P16581809348093358218.a, A104634, A104634.P15724108096827104955.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213752

/-! ## A213752.P7853133110555924157

`(A213833(n+1)+A213750(n+1))/2`
-/

namespace A213752.P7853133110555924157
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213833 (n + 1) + A213750 (n + 1) : ℚ) / 2

end

end A213752.P7853133110555924157

namespace A213752

/-- `(A213833(n+1)+A213750(n+1))/2` -/
def P7853133110555924157.Spec : Prop :=
  ∀ n, P7853133110555924157.a n = (A213752 (n + 1) : ℚ)

end A213752

/-! ## A213752.P17082180909153037317

`A213844(n+1)-2*A213751(n+1)`
-/

namespace A213752.P17082180909153037317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213844 (n + 1) - 2 * A213751 (n + 1)

end

end A213752.P17082180909153037317

namespace A213752

/-- `A213844(n+1)-2*A213751(n+1)` -/
def P17082180909153037317.Spec : Prop :=
  ∀ n, P17082180909153037317.a n = A213752 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17082180909153037317.correct : P17082180909153037317.Spec := by
  intro n
  simp only [A213752, Nat.add_sub_cancel, A213752.P17082180909153037317.a, A213752.P6712457032791748921.a, A055461, A055461.P13333228572909301680.a, A213751, A213751.P16813503874429268793.a, A213844, A213844.P11503971655518464143.a, A062707, A062707.P16581809348093358218.a, A104634, A104634.P15724108096827104955.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213752

/-! ## A213752.P15690174602926162804

`2*A213833(n+1)-A213838(n+1)`
-/

namespace A213752.P15690174602926162804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213833 (n + 1) - A213838 (n + 1)

end

end A213752.P15690174602926162804

namespace A213752

/-- `2*A213833(n+1)-A213838(n+1)` -/
def P15690174602926162804.Spec : Prop :=
  ∀ n, P15690174602926162804.a n = A213752 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15690174602926162804.correct : P15690174602926162804.Spec := by
  intro n
  simp only [A213752, Nat.add_sub_cancel, A213752.P15690174602926162804.a, A213752.P6712457032791748921.a, A055461, A055461.P13333228572909301680.a, A213751, A213751.P16813503874429268793.a, A213833, A213833.P11720029780015950055.a, A213838, A213838.P5056239296157228720.a, A062707, A062707.P16581809348093358218.a, A104634, A104634.P15724108096827104955.a, A213771, A213771.P15097200566803793023.a, A213828, A213828.P3849809020802599352.a, A096037, A096037.P3181478143696326318.a, A213500, A213500.P10415559373979276509.a, A213822, A213822.P7065334176716146466.a, A000292, A000292.P18322089543142633594.a, A025581, A025581.P16112744757063613497.a, A104633, A104633.P310418357099449208.a, A213750, A213750.P11543633709042919296.a, A213821, A213821.P14526560658920758028.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213752

/-! ## A213752.P2998645206010789569

`(A213844(n+1)-A055461(n+1))/2`
-/

namespace A213752.P2998645206010789569
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213844 (n + 1) - A055461 (n + 1) : ℚ) / 2

end

end A213752.P2998645206010789569

namespace A213752

/-- `(A213844(n+1)-A055461(n+1))/2` -/
def P2998645206010789569.Spec : Prop :=
  ∀ n, P2998645206010789569.a n = (A213752 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2998645206010789569.correct : P2998645206010789569.Spec := by
  intro n
  simp only [A213752, Nat.add_sub_cancel, A213752.P2998645206010789569.a, A213752.P6712457032791748921.a, A055461, A055461.P13333228572909301680.a, A213751, A213751.P16813503874429268793.a, A213844, A213844.P11503971655518464143.a, A062707, A062707.P16581809348093358218.a, A104634, A104634.P15724108096827104955.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213752

/-! ## A213752.P7562926640358182793

`2*A213751(n+1)-A004736(n+1)²`
-/

namespace A213752.P7562926640358182793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213751 (n + 1) - A004736 (n + 1) ^ 2

end

end A213752.P7562926640358182793

namespace A213752

/-- `2*A213751(n+1)-A004736(n+1)²` -/
def P7562926640358182793.Spec : Prop :=
  ∀ n, P7562926640358182793.a n = A213752 (n + 1)

end A213752

/-! ## A213752.P2969971773848802515

`(A213841(n+1)+A004736(n+1)²)/2`
-/

namespace A213752.P2969971773848802515
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213841 (n + 1) + A004736 (n + 1) ^ 2 : ℚ) / 2

end

end A213752.P2969971773848802515

namespace A213752

/-- `(A213841(n+1)+A004736(n+1)²)/2` -/
def P2969971773848802515.Spec : Prop :=
  ∀ n, P2969971773848802515.a n = (A213752 (n + 1) : ℚ)

end A213752

/-! ## A213752.P8278916030651799263

`(A213844(n+1)-A004736(n+1)²)/2`
-/

namespace A213752.P8278916030651799263
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213844 (n + 1) - A004736 (n + 1) ^ 2 : ℚ) / 2

end

end A213752.P8278916030651799263

namespace A213752

/-- `(A213844(n+1)-A004736(n+1)²)/2` -/
def P8278916030651799263.Spec : Prop :=
  ∀ n, P8278916030651799263.a n = (A213752 (n + 1) : ℚ)

end A213752

/-! ## A213752.P5720575572163926097

`A103219(n)-A210440(A025581(n))`
-/

namespace A213752.P5720575572163926097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103219 n - A210440 (A025581 n).toNat

end

end A213752.P5720575572163926097

namespace A213752

/-- `A103219(n)-A210440(A025581(n))` -/
def P5720575572163926097.Spec : Prop :=
  ∀ n, P5720575572163926097.a n = A213752 (n + 1)

end A213752

/-! ## A213752.P17694388022665062586

`A213822(n+1)-(A213819(n+1)+A213751(n+1))`
-/

namespace A213752.P17694388022665062586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213822 (n + 1) - (A213819 (n + 1) + A213751 (n + 1))

end

end A213752.P17694388022665062586

namespace A213752

/-- `A213822(n+1)-(A213819(n+1)+A213751(n+1))` -/
def P17694388022665062586.Spec : Prop :=
  ∀ n, P17694388022665062586.a n = A213752 (n + 1)

end A213752

/-! ## A213752.P14752192321272543187

`A213822(n+1)-(A213821(n+1)+A213750(n+1))`
-/

namespace A213752.P14752192321272543187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213822 (n + 1) - (A213821 (n + 1) + A213750 (n + 1))

end

end A213752.P14752192321272543187

namespace A213752

/-- `A213822(n+1)-(A213821(n+1)+A213750(n+1))` -/
def P14752192321272543187.Spec : Prop :=
  ∀ n, P14752192321272543187.a n = A213752 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14752192321272543187.correct : P14752192321272543187.Spec := by
  intro n
  simp only [A213752, Nat.add_sub_cancel, A213752.P14752192321272543187.a, A213752.P6712457032791748921.a, A055461, A055461.P13333228572909301680.a, A213750, A213750.P11543633709042919296.a, A213751, A213751.P16813503874429268793.a, A213821, A213821.P14526560658920758028.a, A213822, A213822.P7065334176716146466.a, A049777, A049777.P4000231892958571332.a, A062707, A062707.P16581809348093358218.a, A104634, A104634.P15724108096827104955.a, A122432, A122432.P16515211422386222308.a, A213500, A213500.P10415559373979276509.a, A213771, A213771.P15097200566803793023.a, A000292, A000292.P18322089543142633594.a, A004736, A004736.P10337537277358081527.a, A025581, A025581.P16112744757063613497.a, A089594, A089594.P11384896157500879908.a, A104633, A104633.P310418357099449208.a, A000217, A000217.P10269402890581615239.a, A002024, A002024.P11700297927830783882.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213752

/-! ## A213752.P14286183374508901202

`A014682(A213841(n+1)+A055461(n+1))`
-/

namespace A213752.P14286183374508901202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A213841 (n + 1) + A055461 (n + 1)).toNat

end

end A213752.P14286183374508901202

namespace A213752

/-- `A014682(A213841(n+1)+A055461(n+1))` -/
def P14286183374508901202.Spec : Prop :=
  ∀ n, P14286183374508901202.a n = A213752 (n + 1)

end A213752

/-! ## A213752.P14288764791095674489

`A055461(n+1)+A005843(A213751(n+1)-A055461(n+1))`
-/

namespace A213752.P14288764791095674489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055461 (n + 1) + A005843 (A213751 (n + 1) - A055461 (n + 1)).toNat

end

end A213752.P14288764791095674489

namespace A213752

/-- `A055461(n+1)+A005843(A213751(n+1)-A055461(n+1))` -/
def P14288764791095674489.Spec : Prop :=
  ∀ n, P14288764791095674489.a n = A213752 (n + 1)

end A213752

/-! ## A213752.P2183660384191474079

`A005843(A213751(n+1))-A055461(n+1)`
-/

namespace A213752.P2183660384191474079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A213751 (n + 1)).toNat - A055461 (n + 1)

end

end A213752.P2183660384191474079

namespace A213752

/-- `A005843(A213751(n+1))-A055461(n+1)` -/
def P2183660384191474079.Spec : Prop :=
  ∀ n, P2183660384191474079.a n = A213752 (n + 1)

end A213752

/-! ## A213752.P10822952304193285620

`A213844(n+1)-A005843(A213751(n+1))`
-/

namespace A213752.P10822952304193285620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213844 (n + 1) - A005843 (A213751 (n + 1)).toNat

end

end A213752.P10822952304193285620

namespace A213752

/-- `A213844(n+1)-A005843(A213751(n+1))` -/
def P10822952304193285620.Spec : Prop :=
  ∀ n, P10822952304193285620.a n = A213752 (n + 1)

end A213752

/-! ## A213752.P10095098101612012322

`A055461(n+1)+A004525(A213841(n+1)-A055461(n+1))`
-/

namespace A213752.P10095098101612012322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055461 (n + 1) + A004525 (A213841 (n + 1) - A055461 (n + 1)).toNat

end

end A213752.P10095098101612012322

namespace A213752

/-- `A055461(n+1)+A004525(A213841(n+1)-A055461(n+1))` -/
def P10095098101612012322.Spec : Prop :=
  ∀ n, P10095098101612012322.a n = A213752 (n + 1)

end A213752

/-! ## A213752.P2086580255550299450

`A004525(A213841(n+1)+A055461(n+1))`
-/

namespace A213752.P2086580255550299450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A213841 (n + 1) + A055461 (n + 1)).toNat

end

end A213752.P2086580255550299450

namespace A213752

/-- `A004525(A213841(n+1)+A055461(n+1))` -/
def P2086580255550299450.Spec : Prop :=
  ∀ n, P2086580255550299450.a n = A213752 (n + 1)

end A213752

/-!
# A213754: Principal diagonal of the convolution array A213753.

The programs for A213754, the canonical program `A213754.P8480363023296275666` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213754 has offset 1).

The definition of A213754 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 165 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213754.P8480363023296275666

`Δ[A286778(n)-∑[n²]]`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A213754

/-- `Δ[A286778(n)-∑[n²]]` -/
def P8480363023296275666.Spec : Prop :=
  ∀ n, P8480363023296275666.a n = A213754 (n + 1)

theorem P8480363023296275666.correct : P8480363023296275666.Spec := by
  intro n
  simp only [A213754, Nat.add_sub_cancel]

end A213754

/-! ## A213754.P1012115625386241475

`A047520(n)+Δ[A000295(n+1)²]`
-/

namespace A213754.P1012115625386241475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000295 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047520 n + (f1 (n + 1) - f1 n)

end

end A213754.P1012115625386241475

namespace A213754

/-- `A047520(n)+Δ[A000295(n+1)²]` -/
def P1012115625386241475.Spec : Prop :=
  ∀ n, P1012115625386241475.a n = A213754 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1012115625386241475.correct : P1012115625386241475.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213754] [A213754.P1012115625386241475.f1, A213754.P1012115625386241475.a, A213754.P8480363023296275666.f2, A213754.P8480363023296275666.f1, A213754.P8480363023296275666.a] [A000295, A000295.P9955939544913215267.a, A047520, A047520.P11197245051998526120.a, A286778, A286778.P15594599367603054838.a]

end A213754

/-! ## A213754.P913219027835212457

`A286778(n+1)-(A286778(n)+(n+1)²)`
-/

namespace A213754.P913219027835212457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286778 (n + 1) - (A286778 n + ((n + 1) ^ 2 : ℤ))

end

end A213754.P913219027835212457

namespace A213754

/-- `A286778(n+1)-(A286778(n)+(n+1)²)` -/
def P913219027835212457.Spec : Prop :=
  ∀ n, P913219027835212457.a n = A213754 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P913219027835212457.correct : P913219027835212457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213754] [A213754.P913219027835212457.a, A213754.P8480363023296275666.f2, A213754.P8480363023296275666.f1, A213754.P8480363023296275666.a] [A286778, A286778.P15594599367603054838.a]

end A213754

/-! ## A213754.P9370474081182144800

`A000079(n+1)*A050488(n+1)-(n+1)²`
-/

namespace A213754.P9370474081182144800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A050488 (n + 1) - ((n + 1) ^ 2 : ℤ)

end

end A213754.P9370474081182144800

namespace A213754

/-- `A000079(n+1)*A050488(n+1)-(n+1)²` -/
def P9370474081182144800.Spec : Prop :=
  ∀ n, P9370474081182144800.a n = A213754 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9370474081182144800.correct : P9370474081182144800.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213754] [A213754.P9370474081182144800.a, A213754.P8480363023296275666.f2, A213754.P8480363023296275666.f1, A213754.P8480363023296275666.a] [A000079, A000079.P10855139691139572931.a, A050488, A050488.P4828719649079771572.a, A286778, A286778.P15594599367603054838.a]

end A213754

/-! ## A213754.P13379382116955264883

`A047520(n)+A000225(n+1)*A050488(n+1)`
-/

namespace A213754.P13379382116955264883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047520 n + A000225 (n + 1) * A050488 (n + 1)

end

end A213754.P13379382116955264883

namespace A213754

/-- `A047520(n)+A000225(n+1)*A050488(n+1)` -/
def P13379382116955264883.Spec : Prop :=
  ∀ n, P13379382116955264883.a n = A213754 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13379382116955264883.correct : P13379382116955264883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213754] [A213754.P13379382116955264883.a, A213754.P8480363023296275666.f2, A213754.P8480363023296275666.f1, A213754.P8480363023296275666.a] [A000225, A000225.P6535533121115206393.a, A047520, A047520.P11197245051998526120.a, A050488, A050488.P4828719649079771572.a, A286778, A286778.P15594599367603054838.a]

end A213754

/-! ## A213754.P14104559141262472172

`A000225(n+1)+A000295(n+1)*A275970(n+1)`
-/

namespace A213754.P14104559141262472172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) + A000295 (n + 1) * A275970 (n + 1)

end

end A213754.P14104559141262472172

namespace A213754

/-- `A000225(n+1)+A000295(n+1)*A275970(n+1)` -/
def P14104559141262472172.Spec : Prop :=
  ∀ n, P14104559141262472172.a n = A213754 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14104559141262472172.correct : P14104559141262472172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213754] [A213754.P14104559141262472172.a, A213754.P8480363023296275666.f2, A213754.P8480363023296275666.f1, A213754.P8480363023296275666.a] [A000225, A000225.P6535533121115206393.a, A000295, A000295.P9955939544913215267.a, A275970, A275970.P12107323919332335685.a, A286778, A286778.P15594599367603054838.a]

end A213754

/-! ## A213754.P9993011431411828554

`A213753((n+1)²+n²)`
-/

namespace A213754.P9993011431411828554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213753 ((n + 1) ^ 2 + n ^ 2)

end

end A213754.P9993011431411828554

namespace A213754

/-- `A213753((n+1)²+n²)` -/
def P9993011431411828554.Spec : Prop :=
  ∀ n, P9993011431411828554.a n = A213754 (n + 1)

end A213754

/-!
# A213755: Antidiagonal sums of the convolution array A213753.

The programs for A213755, the canonical program `A213755.P14938991153294945988` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213755 has offset 1).

The definition of A213755 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 321 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213755.P14938991153294945988

`∑[∑[A288038(n+1)-2*(n+1)]]`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A213755

/-- `∑[∑[A288038(n+1)-2*(n+1)]]` -/
def P14938991153294945988.Spec : Prop :=
  ∀ n, P14938991153294945988.a n = A213755 (n + 1)

theorem P14938991153294945988.correct : P14938991153294945988.Spec := by
  intro n
  simp only [A213755, Nat.add_sub_cancel]

end A213755

/-! ## A213755.P10292957517333794517

`∑[∑[2*(A053220(n+1)-n)-1]]`
-/

namespace A213755.P10292957517333794517
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A053220 (n + 1) - (n : ℤ)) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213755.P10292957517333794517

namespace A213755

/-- `∑[∑[2*(A053220(n+1)-n)-1]]` -/
def P10292957517333794517.Spec : Prop :=
  ∀ n, P10292957517333794517.a n = A213755 (n + 1)

end A213755

/-! ## A213755.P2897358292916880156

`∑[∑[A066524(n+1)+A066524(n)]]`
-/

namespace A213755.P2897358292916880156
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066524 (n + 1) + A066524 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213755.P2897358292916880156

namespace A213755

/-- `∑[∑[A066524(n+1)+A066524(n)]]` -/
def P2897358292916880156.Spec : Prop :=
  ∀ n, P2897358292916880156.a n = A213755 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2897358292916880156.correct : P2897358292916880156.Spec := by
  intro n
  simp only [A213755, Nat.add_sub_cancel, A213755.P2897358292916880156.f2, A213755.P2897358292916880156.f1, A213755.P2897358292916880156.a, A213755.P14938991153294945988.f2, A213755.P14938991153294945988.f1, A213755.P14938991153294945988.a, A066524, A066524.P7942145865934771605.a, A288038, A288038.P16181383783703015949.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A213755

/-! ## A213755.P12653306034227974152

`∑[A045618(n)+(n+1)*A000295(n+1)]`
-/

namespace A213755.P12653306034227974152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045618 n + (n + 1 : ℤ) * A000295 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213755.P12653306034227974152

namespace A213755

/-- `∑[A045618(n)+(n+1)*A000295(n+1)]` -/
def P12653306034227974152.Spec : Prop :=
  ∀ n, P12653306034227974152.a n = A213755 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12653306034227974152.correct : P12653306034227974152.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213755] [A213755.P12653306034227974152.f1, A213755.P12653306034227974152.a, A213755.P14938991153294945988.f2, A213755.P14938991153294945988.f1, A213755.P14938991153294945988.a] [A000295, A000295.P9955939544913215267.a, A045618, A045618.P16738991353215400118.a, A288038, A288038.P16181383783703015949.a]

end A213755

/-! ## A213755.P16338408677766189195

`∑[A036799(n+1)+A036799(n)-(n+1)²]`
-/

namespace A213755.P16338408677766189195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036799 (n + 1) + (A036799 n - ((n + 1) ^ 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213755.P16338408677766189195

namespace A213755

/-- `∑[A036799(n+1)+A036799(n)-(n+1)²]` -/
def P16338408677766189195.Spec : Prop :=
  ∀ n, P16338408677766189195.a n = A213755 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16338408677766189195.correct : P16338408677766189195.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213755] [A213755.P16338408677766189195.f1, A213755.P16338408677766189195.a, A213755.P14938991153294945988.f2, A213755.P14938991153294945988.f1, A213755.P14938991153294945988.a] [A036799, A036799.P11890976520549442909.a, A288038, A288038.P16181383783703015949.a]

end A213755

/-!
# A213756: Rectangular array: (row n) = b**c, where b(h) = -1 + 2^h, c(h) = 2*n - 3 + 2*h, n>=1, h>=1, and ** = convolution.

The programs for A213756, the canonical program `A213756.P14578729246576135678` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213756 has offset 1).

The definition of A213756 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213756.P14578729246576135678

`T(n-1,k)+2*(T(n-1,k)+row(n)-T(n-2,k))+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213756

/-- `T(n-1,k)+2*(T(n-1,k)+row(n)-T(n-2,k))+1` -/
def P14578729246576135678.Spec : Prop :=
  ∀ n, P14578729246576135678.a n = A213756 (n + 1)

theorem P14578729246576135678.correct : P14578729246576135678.Spec := by
  intro n
  simp only [A213756, Nat.add_sub_cancel]

end A213756

/-! ## A213756.P1823515950393511786

`A213762(1+n)+T(n-1,k)` with `a(0)=1`
-/

namespace A213756.P1823515950393511786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A213762 (1 + n) + SequenceMachineLib.triUp a n

end

end A213756.P1823515950393511786

namespace A213756

/-- `A213762(1+n)+T(n-1,k)` -/
def P1823515950393511786.Spec : Prop :=
  ∀ n, P1823515950393511786.a n = A213756 (n + 1)

end A213756

/-! ## A213756.P14768263117998626777

`A094728(n+1)+2*T(n-1,k)` with `a(0)=1`
-/

namespace A213756.P14768263117998626777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A094728 (n + 1) + 2 * SequenceMachineLib.triUp a n

end

end A213756.P14768263117998626777

namespace A213756

/-- `A094728(n+1)+2*T(n-1,k)` -/
def P14768263117998626777.Spec : Prop :=
  ∀ n, P14768263117998626777.a n = A213756 (n + 1)

end A213756

/-!
# A213757: Principal diagonal of the convolution array A213756.

The programs for A213757, the canonical program `A213757.P16311074821919734922` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213757 has offset 1).

The definition of A213757 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 321 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213757.P16311074821919734922

`∑[∑[Δ[A128135(n+2)]-6]]`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A213757

/-- `∑[∑[Δ[A128135(n+2)]-6]]` -/
def P16311074821919734922.Spec : Prop :=
  ∀ n, P16311074821919734922.a n = A213757 (n + 1)

theorem P16311074821919734922.correct : P16311074821919734922.Spec := by
  intro n
  simp only [A213757, Nat.add_sub_cancel]

end A213757

/-! ## A213757.P9999841166756828845

`∑[A213763(n+1)+A145654(n+1)]`
-/

namespace A213757.P9999841166756828845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213763 (n + 1) + A145654 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213757.P9999841166756828845

namespace A213757

/-- `∑[A213763(n+1)+A145654(n+1)]` -/
def P9999841166756828845.Spec : Prop :=
  ∀ n, P9999841166756828845.a n = A213757 (n + 1)

end A213757

/-! ## A213757.P775308020454392579

`∑[A118414(1+n)+∑[A028399(n+2)]]`
-/

namespace A213757.P775308020454392579
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028399 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118414 (1 + n) + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213757.P775308020454392579

namespace A213757

/-- `∑[A118414(1+n)+∑[A028399(n+2)]]` -/
def P775308020454392579.Spec : Prop :=
  ∀ n, P775308020454392579.a n = A213757 (n + 1)

end A213757

/-! ## A213757.P6730185912073665380

`A213574(n+1)-n*A059672(n)`
-/

namespace A213757.P6730185912073665380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213574 (n + 1) - (n : ℤ) * A059672 n

end

end A213757.P6730185912073665380

namespace A213757

/-- `A213574(n+1)-n*A059672(n)` -/
def P6730185912073665380.Spec : Prop :=
  ∀ n, P6730185912073665380.a n = A213757 (n + 1)

end A213757

/-! ## A213757.P7353298783859553729

`Δ[A004273(n)*A055248(A167614(n+1))]`
-/

namespace A213757.P7353298783859553729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 n * A055248 (A167614 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213757.P7353298783859553729

namespace A213757

/-- `Δ[A004273(n)*A055248(A167614(n+1))]` -/
def P7353298783859553729.Spec : Prop :=
  ∀ n, P7353298783859553729.a n = A213757 (n + 1)

end A213757

/-! ## A213757.P5917771961809368864

`A213756((n+1)²+n²)`
-/

namespace A213757.P5917771961809368864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213756 ((n + 1) ^ 2 + n ^ 2)

end

end A213757.P5917771961809368864

namespace A213757

/-- `A213756((n+1)²+n²)` -/
def P5917771961809368864.Spec : Prop :=
  ∀ n, P5917771961809368864.a n = A213757 (n + 1)

end A213757

/-!
# A213758: Antidiagonal sums of the convolution array A213756.

The programs for A213758, the canonical program `A213758.P4241879048330554058` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213758 has offset 1).

The definition of A213758 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 327 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213758.P4241879048330554058

`∑[∑[∑[5*2^n-4]]]`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213758

/-- `∑[∑[∑[5*2^n-4]]]` -/
def P4241879048330554058.Spec : Prop :=
  ∀ n, P4241879048330554058.a n = A213758 (n + 1)

theorem P4241879048330554058.correct : P4241879048330554058.Spec := by
  intro n
  simp only [A213758, Nat.add_sub_cancel]

end A213758

/-! ## A213758.P10209442476811075841

`∑[∑[∑[2*(a(n-1)+2)]]]` with `a(0)=1`
-/

namespace A213758.P10209442476811075841
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f3 =>
  2 * (f3 (n - 1) + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213758.P10209442476811075841

namespace A213758

/-- `∑[∑[∑[2*(a(n-1)+2)]]]` -/
def P10209442476811075841.Spec : Prop :=
  ∀ n, (P10209442476811075841.a n : ℤ) = A213758 (n + 1)

end A213758

/-! ## A213758.P7693976264730363282

`∑[∑[∑[∑[2*a(n-1)]]]]` with `a(0)=1, a(1)=5`
-/

namespace A213758.P7693976264730363282
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f4 =>
  2 * f4 (n - 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213758.P7693976264730363282

namespace A213758

/-- `∑[∑[∑[∑[2*a(n-1)]]]]` -/
def P7693976264730363282.Spec : Prop :=
  ∀ n, (P7693976264730363282.a n : ℤ) = A213758 (n + 1)

end A213758

/-! ## A213758.P6849876033887245704

`floor(∑[∑[∑[a(n-1)+a(n-1)+4]]])` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A213758.P6849876033887245704
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f3 =>
  f3 (n - 1) + (f3 (n - 1) + 4)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213758.P6849876033887245704

namespace A213758

/-- `floor(∑[∑[∑[a(n-1)+a(n-1)+4]]])` -/
def P6849876033887245704.Spec : Prop :=
  ∀ n, (P6849876033887245704.a n : ℤ) = A213758 (n + 1)

end A213758

/-! ## A213758.P5554521705311777740

`∑[∑[a(n-1)+a(n-1)+4]]+a(n-1)` with `a(0)=1`
-/

namespace A213758.P5554521705311777740
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + (f2 (n - 1) + 4)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1)

end

end A213758.P5554521705311777740

namespace A213758

/-- `∑[∑[a(n-1)+a(n-1)+4]]+a(n-1)` -/
def P5554521705311777740.Spec : Prop :=
  ∀ n, (P5554521705311777740.a n : ℤ) = A213758 (n + 1)

end A213758

/-! ## A213758.P12355529155431979570

`A213764(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A213758.P12355529155431979570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A213764 (n + 1) + a (n - 1)

end

end A213758.P12355529155431979570

namespace A213758

/-- `A213764(n+1)+a(n-1)` -/
def P12355529155431979570.Spec : Prop :=
  ∀ n, P12355529155431979570.a n = A213758 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12355529155431979570.correct : P12355529155431979570.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213758] [A213758.P12355529155431979570.a, A213758.P4241879048330554058.f3, A213758.P4241879048330554058.f2, A213758.P4241879048330554058.f1, A213758.P4241879048330554058.a] [A213764, A213764.P5320050557074539896.a]

end A213758

/-! ## A213758.P1593137572644030664

`A213764(n+2)-A002412(n+2)`
-/

namespace A213758.P1593137572644030664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213764 (n + 2) - A002412 (n + 2)

end

end A213758.P1593137572644030664

namespace A213758

/-- `A213764(n+2)-A002412(n+2)` -/
def P1593137572644030664.Spec : Prop :=
  ∀ n, P1593137572644030664.a n = A213758 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1593137572644030664.correct : P1593137572644030664.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213758] [A213758.P1593137572644030664.a, A213758.P4241879048330554058.f3, A213758.P4241879048330554058.f2, A213758.P4241879048330554058.f1, A213758.P4241879048330554058.a] [A002412, A002412.P686406262473725018.a, A213764, A213764.P5320050557074539896.a]

end A213758

/-! ## A213758.P10651700979472651747

`A126284(n+3)-A002412(n+3)`
-/

namespace A213758.P10651700979472651747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126284 (n + 3) - A002412 (n + 3)

end

end A213758.P10651700979472651747

namespace A213758

/-- `A126284(n+3)-A002412(n+3)` -/
def P10651700979472651747.Spec : Prop :=
  ∀ n, P10651700979472651747.a n = A213758 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10651700979472651747.correct : P10651700979472651747.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213758] [A213758.P10651700979472651747.a, A213758.P4241879048330554058.f3, A213758.P4241879048330554058.f2, A213758.P4241879048330554058.f1, A213758.P4241879048330554058.a] [A002412, A002412.P686406262473725018.a, A126284, A126284.P7116744339461656326.a]

end A213758

/-!
# A213759: Principal diagonal of the convolution array A213783.

The programs for A213759, the canonical program `A213759.P6509183296340595488` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213759 has offset 1).

The definition of A213759 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213759.P2424610478577745643

`ogf((1+x+x^2-x^3)/(1-3x+2x^2+2x^3-3x^4+x^5))`
-/

namespace A213759.P2424610478577745643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, -1] [1, -3, 2, 2, -3, 1] n

end

end A213759.P2424610478577745643

namespace A213759

/-- `ogf((1+x+x^2-x^3)/(1-3x+2x^2+2x^3-3x^4+x^5))` -/
def P2424610478577745643.Spec : Prop :=
  ∀ n, P2424610478577745643.a n = A213759 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2424610478577745643.correct : P2424610478577745643.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A213759, Nat.add_sub_cancel, A213759.P2424610478577745643.a, A213759.P6509183296340595488.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A213759

/-! ## A213759.P6846031366135259499

`(3-3*(-1)^(n+1)-4*(n+1)+18*(n+1)²+4*(n+1)^3)/24`
-/

namespace A213759.P6846031366135259499
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 - 3 * (-1) ^ (n + 1) - (4 * (n + 1) : ℤ) + (18 * (n + 1) ^ 2 : ℤ) + (4 * (n + 1) ^ 3 : ℤ) : ℚ) / 24

end

end A213759.P6846031366135259499

namespace A213759

/-- `(3-3*(-1)^(n+1)-4*(n+1)+18*(n+1)²+4*(n+1)^3)/24` -/
def P6846031366135259499.Spec : Prop :=
  ∀ n, P6846031366135259499.a n = (A213759 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P6846031366135259499.correct : P6846031366135259499.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A213759, Nat.add_sub_cancel, A213759.P6846031366135259499.a, A213759.P6509183296340595488.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A213759, Nat.add_sub_cancel, A213759.P6846031366135259499.a, A213759.P6509183296340595488.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A213759

/-! ## A213759.P6509183296340595488

`3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` with `a(0)=1, a(1)=4, a(2)=11, a(3)=22, a(4)=39`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213759

/-- `3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` -/
def P6509183296340595488.Spec : Prop :=
  ∀ n, P6509183296340595488.a n = A213759 (n + 1)

theorem P6509183296340595488.correct : P6509183296340595488.Spec := by
  intro n
  simp only [A213759, Nat.add_sub_cancel]

end A213759

/-! ## A213759.P10172578247232588493

`A212964(n+3)-(n+1)`
-/

namespace A213759.P10172578247232588493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212964 (n + 3) - (n + 1 : ℤ)

end

end A213759.P10172578247232588493

namespace A213759

/-- `A212964(n+3)-(n+1)` -/
def P10172578247232588493.Spec : Prop :=
  ∀ n, P10172578247232588493.a n = A213759 (n + 1)

end A213759

/-! ## A213759.P7614153955164334440

`∑[∑[or(1, n)]+n]`
-/

namespace A213759.P7614153955164334440
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213759.P7614153955164334440

namespace A213759

/-- `∑[∑[or(1, n)]+n]` -/
def P7614153955164334440.Spec : Prop :=
  ∀ n, (P7614153955164334440.a n : ℤ) = A213759 (n + 1)

end A213759

/-! ## A213759.P13777499488698822853

`∑[∑[gcd(2, n)+n]-1]`
-/

namespace A213759.P13777499488698822853
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213759.P13777499488698822853

namespace A213759

/-- `∑[∑[gcd(2, n)+n]-1]` -/
def P13777499488698822853.Spec : Prop :=
  ∀ n, P13777499488698822853.a n = A213759 (n + 1)

end A213759

/-! ## A213759.P15001442972233687561

`∑[∑[a(n-2)+2]]` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A213759.P15001442972233687561
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n f2 =>
  f2 (n - 2) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213759.P15001442972233687561

namespace A213759

/-- `∑[∑[a(n-2)+2]]` -/
def P15001442972233687561.Spec : Prop :=
  ∀ n, (P15001442972233687561.a n : ℤ) = A213759 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15001442972233687561.correct : P15001442972233687561.Spec := by
  sequence_tactic Tactics.keepers_merged [A213759] [A213759.P15001442972233687561.f2, A213759.P15001442972233687561.f1, A213759.P15001442972233687561.a, A213759.P6509183296340595488.a] []

end A213759

/-! ## A213759.P15616404497543404560

`floor((n/2)²)+C(n+3, 3)`
-/

namespace A213759.P15616404497543404560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℚ) / 2) ^ 2⌋ + (Nat.choose (n + 3) 3 : ℤ)

end

end A213759.P15616404497543404560

namespace A213759

/-- `floor((n/2)²)+C(n+3, 3)` -/
def P15616404497543404560.Spec : Prop :=
  ∀ n, P15616404497543404560.a n = A213759 (n + 1)

end A213759

/-! ## A213759.P16500036089155193013

`∑[∑[∑[2-a(n-1)]]]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A213759.P16500036089155193013
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n f3 =>
  2 - f3 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213759.P16500036089155193013

namespace A213759

/-- `∑[∑[∑[2-a(n-1)]]]` -/
def P16500036089155193013.Spec : Prop :=
  ∀ n, P16500036089155193013.a n = A213759 (n + 1)

end A213759

/-! ## A213759.P16076023083661322857

`a(n-2)+n*(n+3)` with `a(0)=1, a(1)=4`
-/

namespace A213759.P16076023083661322857
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 2) + n * (n + 3)

end

end A213759.P16076023083661322857

namespace A213759

/-- `a(n-2)+n*(n+3)` -/
def P16076023083661322857.Spec : Prop :=
  ∀ n, (P16076023083661322857.a n : ℤ) = A213759 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16076023083661322857.correct : P16076023083661322857.Spec := by
  sequence_tactic Tactics.keepers_merged [A213759] [A213759.P16076023083661322857.a, A213759.P6509183296340595488.a] []

end A213759

/-! ## A213759.P2569917555353522689

`∑[∑[fp[and(n, n+1)]]]-(n+1)`
-/

namespace A213759.P2569917555353522689
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f3 j) 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n + 1 : ℤ)

end

end A213759.P2569917555353522689

namespace A213759

/-- `∑[∑[fp[and(n, n+1)]]]-(n+1)` -/
def P2569917555353522689.Spec : Prop :=
  ∀ n, P2569917555353522689.a n = A213759 (n + 1)

end A213759

/-! ## A213759.P2754315906206325452

`∑[∑[n+2-and(1, n)]]-(n+1)`
-/

namespace A213759.P2754315906206325452
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - (Nat.land 1 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)

end

end A213759.P2754315906206325452

namespace A213759

/-- `∑[∑[n+2-and(1, n)]]-(n+1)` -/
def P2754315906206325452.Spec : Prop :=
  ∀ n, P2754315906206325452.a n = A213759 (n + 1)

end A213759

/-! ## A213759.P1687918276237522717

`(n+1)²-1+a(n-2)+n` with `a(0)=1, a(1)=4`
-/

namespace A213759.P1687918276237522717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  ((n + 1) ^ 2 : ℤ) - 1 + (a (n - 2) + (n : ℤ))

end

end A213759.P1687918276237522717

namespace A213759

/-- `(n+1)²-1+a(n-2)+n` -/
def P1687918276237522717.Spec : Prop :=
  ∀ n, P1687918276237522717.a n = A213759 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1687918276237522717.correct : P1687918276237522717.Spec := by
  sequence_tactic Tactics.keepers_merged [A213759] [A213759.P1687918276237522717.a, A213759.P6509183296340595488.a] []

end A213759

/-! ## A213759.P6610570352238864222

`∑[A047838(n+2)]`
-/

namespace A213759.P6610570352238864222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047838 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213759.P6610570352238864222

namespace A213759

/-- `∑[A047838(n+2)]` -/
def P6610570352238864222.Spec : Prop :=
  ∀ n, P6610570352238864222.a n = A213759 (n + 1)

end A213759

/-! ## A213759.P8309158052456933091

`A055232(n)-∑[n²]`
-/

namespace A213759.P8309158052456933091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055232 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A213759.P8309158052456933091

namespace A213759

/-- `A055232(n)-∑[n²]` -/
def P8309158052456933091.Spec : Prop :=
  ∀ n, P8309158052456933091.a n = A213759 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8309158052456933091.correct : P8309158052456933091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213759] [A213759.P8309158052456933091.f1, A213759.P8309158052456933091.a, A213759.P6509183296340595488.a] [A055232, A055232.P7558294619880354767.a]

end A213759

/-! ## A213759.P13261639515952249009

`∑[A212959(n)-n²]`
-/

namespace A213759.P13261639515952249009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212959 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213759.P13261639515952249009

namespace A213759

/-- `∑[A212959(n)-n²]` -/
def P13261639515952249009.Spec : Prop :=
  ∀ n, P13261639515952249009.a n = A213759 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13261639515952249009.correct : P13261639515952249009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213759] [A213759.P13261639515952249009.f1, A213759.P13261639515952249009.a, A213759.P6509183296340595488.a] [A212959, A212959.P16860923990420999479.a]

end A213759

/-! ## A213759.P13794673779838014499

`∑[A183575(n+1)+1]`
-/

namespace A213759.P13794673779838014499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183575 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213759.P13794673779838014499

namespace A213759

/-- `∑[A183575(n+1)+1]` -/
def P13794673779838014499.Spec : Prop :=
  ∀ n, P13794673779838014499.a n = A213759 (n + 1)

end A213759

/-! ## A213759.P5384082986273037201

`A131941(n+1)+∑[n]`
-/

namespace A213759.P5384082986273037201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131941 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A213759.P5384082986273037201

namespace A213759

/-- `A131941(n+1)+∑[n]` -/
def P5384082986273037201.Spec : Prop :=
  ∀ n, P5384082986273037201.a n = A213759 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5384082986273037201.correct : P5384082986273037201.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213759] [A213759.P5384082986273037201.f1, A213759.P5384082986273037201.a, A213759.P6509183296340595488.a] [A131941, A131941.P12263898297089635697.a]

end A213759

/-! ## A213759.P210342961318356147

`∑[n]+A173154(n)-n`
-/

namespace A213759.P210342961318356147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A173154 n - (n : ℤ))

end

end A213759.P210342961318356147

namespace A213759

/-- `∑[n]+A173154(n)-n` -/
def P210342961318356147.Spec : Prop :=
  ∀ n, P210342961318356147.a n = A213759 (n + 1)

end A213759

/-! ## A213759.P6265570228215411181

`2*A005744(n)+n+1`
-/

namespace A213759.P6265570228215411181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005744 n + (n + 1 : ℤ)

end

end A213759.P6265570228215411181

namespace A213759

/-- `2*A005744(n)+n+1` -/
def P6265570228215411181.Spec : Prop :=
  ∀ n, P6265570228215411181.a n = A213759 (n + 1)

end A213759

/-!
# A213760: Antidiagonal sums of the convolution array A213783.

The programs for A213760, the canonical program `A213760.P13577969311337118050` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213760 has offset 1).

The definition of A213760 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213760.P13577969311337118050

`∑[∑[A093005(1+n)-A245288(n)]]`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A213760

/-- `∑[∑[A093005(1+n)-A245288(n)]]` -/
def P13577969311337118050.Spec : Prop :=
  ∀ n, P13577969311337118050.a n = A213760 (n + 1)

theorem P13577969311337118050.correct : P13577969311337118050.Spec := by
  intro n
  simp only [A213760, Nat.add_sub_cancel]

end A213760

/-! ## A213760.P7872591979441725005

`A049778(n+1)+∑[A049778(n+1)]-A213850(n+1)`
-/

namespace A213760.P7872591979441725005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049778 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049778 (n + 1) + (∑ j ∈ Finset.range (n + 1), f1 j - A213850 (n + 1))

end

end A213760.P7872591979441725005

namespace A213760

/-- `A049778(n+1)+∑[A049778(n+1)]-A213850(n+1)` -/
def P7872591979441725005.Spec : Prop :=
  ∀ n, P7872591979441725005.a n = A213760 (n + 1)

end A213760

/-! ## A213760.P17958104807886248103

`A213850(n+1)+∑[A245288(n+1)]`
-/

namespace A213760.P17958104807886248103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245288 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213850 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213760.P17958104807886248103

namespace A213760

/-- `A213850(n+1)+∑[A245288(n+1)]` -/
def P17958104807886248103.Spec : Prop :=
  ∀ n, P17958104807886248103.a n = A213760 (n + 1)

end A213760

/-! ## A213760.P408374105190128427

`Δ[∑[A213850(n+1)]-A049778(n+1)]`
-/

namespace A213760.P408374105190128427
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213850 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A049778 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213760.P408374105190128427

namespace A213760

/-- `Δ[∑[A213850(n+1)]-A049778(n+1)]` -/
def P408374105190128427.Spec : Prop :=
  ∀ n, P408374105190128427.a n = A213760 (n + 1)

end A213760

/-! ## A213760.P17274442769612658409

`A049778(n+1)+A213850(n+2)-A049778(n+2)`
-/

namespace A213760.P17274442769612658409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049778 (n + 1) + (A213850 (n + 2) - A049778 (n + 2))

end

end A213760.P17274442769612658409

namespace A213760

/-- `A049778(n+1)+A213850(n+2)-A049778(n+2)` -/
def P17274442769612658409.Spec : Prop :=
  ∀ n, P17274442769612658409.a n = A213760 (n + 1)

end A213760

/-! ## A213760.P17269333956787324583

`∑[A245288(n+1)+∑[A245288(n+2)]]`
-/

namespace A213760.P17269333956787324583
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245288 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245288 (n + 1) + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213760.P17269333956787324583

namespace A213760

/-- `∑[A245288(n+1)+∑[A245288(n+2)]]` -/
def P17269333956787324583.Spec : Prop :=
  ∀ n, P17269333956787324583.a n = A213760 (n + 1)

end A213760

/-! ## A213760.P7795277692667509422

`∑[A245288(n+1)+∑{#}[ceil((n+1)/2)-1, (#+1)*(n+1-#)]]`
-/

namespace A213760.P7795277692667509422
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) / 2⌉ - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245288 (n + 1) + ∑ k ∈ Finset.range (f2 n + 1).toNat, (k + 1 : ℤ) * ((n + 1 : ℤ) - (k : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213760.P7795277692667509422

namespace A213760

/-- `∑[A245288(n+1)+∑{#}[ceil((n+1)/2)-1, (#+1)*(n+1-#)]]` -/
def P7795277692667509422.Spec : Prop :=
  ∀ n, P7795277692667509422.a n = A213760 (n + 1)

end A213760

/-!
# A213761: Rectangular array: (row n) = b**c, where b(h) = h, c(h) = 3*n-5+3*h, n>=1, h>=1, and ** = convolution.

The programs for A213761, the canonical program `A213761.P7356628059179805218` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213761 has offset 1).

The definition of A213761 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213761.P790769363046232648

`row(n)+2*(T(n-1,k)+row(n))+1-T(n-2,k)` with `a(0)=1`
-/

namespace A213761.P790769363046232648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triRow n : ℤ) + 2 * (SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n : ℤ)) + 1 - SequenceMachineLib.triUp2 a n

end

end A213761.P790769363046232648

namespace A213761

/-- `row(n)+2*(T(n-1,k)+row(n))+1-T(n-2,k)` -/
def P790769363046232648.Spec : Prop :=
  ∀ n, P790769363046232648.a n = A213761 (n + 1)

end A213761

/-! ## A213761.P7227751808558145981

`T(n-1,k)+(row(n)+1)*(3*(row(n)+1)-1)/2-col(n)*(3*col(n)-1)/2` with `a(0)=1`
-/

namespace A213761.P7227751808558145981
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (((SequenceMachineLib.triRow n + 1 : ℤ) * ((3 * (SequenceMachineLib.triRow n + 1) : ℤ) - 1) : ℚ) / 2 - ((SequenceMachineLib.triCol n : ℤ) * ((3 * SequenceMachineLib.triCol n : ℤ) - 1) : ℚ) / 2)

end

end A213761.P7227751808558145981

namespace A213761

/-- `T(n-1,k)+(row(n)+1)*(3*(row(n)+1)-1)/2-col(n)*(3*col(n)-1)/2` -/
def P7227751808558145981.Spec : Prop :=
  ∀ n, P7227751808558145981.a n = (A213761 (n + 1) : ℚ)

end A213761

/-! ## A213761.P8782702347797413706

`A095871(n+1)+T(n-1,k)` with `a(0)=1`
-/

namespace A213761.P8782702347797413706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A095871 (n + 1) + SequenceMachineLib.triUp a n

end

end A213761.P8782702347797413706

namespace A213761

/-- `A095871(n+1)+T(n-1,k)` -/
def P8782702347797413706.Spec : Prop :=
  ∀ n, P8782702347797413706.a n = A213761 (n + 1)

end A213761

/-! ## A213761.P63163004303291641

`A213831(n+1)-T(n-1,k)` with `a(0)=1`
-/

namespace A213761.P63163004303291641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A213831 (n + 1) - SequenceMachineLib.triUp a n

end

end A213761.P63163004303291641

namespace A213761

/-- `A213831(n+1)-T(n-1,k)` -/
def P63163004303291641.Spec : Prop :=
  ∀ n, P63163004303291641.a n = A213761 (n + 1)

end A213761

/-! ## A213761.P2574291283467490774

`A213819(n+1)-abs(A122432(n))`
-/

namespace A213761.P2574291283467490774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213819 (n + 1) - |A122432 n|

end

end A213761.P2574291283467490774

namespace A213761

/-- `A213819(n+1)-abs(A122432(n))` -/
def P2574291283467490774.Spec : Prop :=
  ∀ n, P2574291283467490774.a n = A213761 (n + 1)

end A213761

/-! ## A213761.P17052226337278724058

`A213825(n+1)-A213831(n+1)`
-/

namespace A213761.P17052226337278724058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213825 (n + 1) - A213831 (n + 1)

end

end A213761.P17052226337278724058

namespace A213761

/-- `A213825(n+1)-A213831(n+1)` -/
def P17052226337278724058.Spec : Prop :=
  ∀ n, P17052226337278724058.a n = A213761 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17052226337278724058.correct : P17052226337278724058.Spec := by
  intro n
  simp only [A213761, Nat.add_sub_cancel, A213761.P17052226337278724058.a, A213761.P7356628059179805218.a, A213500, A213500.P10415559373979276509.a, A213750, A213750.P11543633709042919296.a, A213825, A213825.P10893518524547997828.a, A213831, A213831.P8395432424309219939.a, A000292, A000292.P18322089543142633594.a, A004736, A004736.P10337537277358081527.a, A005449, A005449.P12864083839943164145.a, A025581, A025581.P16112744757063613497.a, A104633, A104633.P310418357099449208.a, A122432, A122432.P16515211422386222308.a, A213822, A213822.P7065334176716146466.a, A000217, A000217.P10269402890581615239.a, A002024, A002024.P11700297927830783882.a, A089594, A089594.P11384896157500879908.a, A213752, A213752.P6712457032791748921.a, A213821, A213821.P14526560658920758028.a, A049777, A049777.P4000231892958571332.a, A055461, A055461.P13333228572909301680.a, A213751, A213751.P16813503874429268793.a, A213771, A213771.P15097200566803793023.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213761

/-! ## A213761.P7356628059179805218

`2*A213750(n+1)-A213500(n+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A213761

/-- `2*A213750(n+1)-A213500(n+1)` -/
def P7356628059179805218.Spec : Prop :=
  ∀ n, P7356628059179805218.a n = A213761 (n + 1)

theorem P7356628059179805218.correct : P7356628059179805218.Spec := by
  intro n
  simp only [A213761, Nat.add_sub_cancel]

end A213761

/-! ## A213761.P5896292964125715894

`2*A213831(n+1)-A213773(n+1)`
-/

namespace A213761.P5896292964125715894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213831 (n + 1) - A213773 (n + 1)

end

end A213761.P5896292964125715894

namespace A213761

/-- `2*A213831(n+1)-A213773(n+1)` -/
def P5896292964125715894.Spec : Prop :=
  ∀ n, P5896292964125715894.a n = A213761 (n + 1)

end A213761

/-! ## A213761.P6826367839244935662

`A213819(n+1)-A000217(A004736(n+1))`
-/

namespace A213761.P6826367839244935662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213819 (n + 1) - A000217 (A004736 (n + 1)).toNat

end

end A213761.P6826367839244935662

namespace A213761

/-- `A213819(n+1)-A000217(A004736(n+1))` -/
def P6826367839244935662.Spec : Prop :=
  ∀ n, P6826367839244935662.a n = A213761 (n + 1)

end A213761

/-! ## A213761.P15959265926842723302

`A213771(n+1)+A213841(n+1)-A213838(n+1)`
-/

namespace A213761.P15959265926842723302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213771 (n + 1) + (A213841 (n + 1) - A213838 (n + 1))

end

end A213761.P15959265926842723302

namespace A213761

/-- `A213771(n+1)+A213841(n+1)-A213838(n+1)` -/
def P15959265926842723302.Spec : Prop :=
  ∀ n, P15959265926842723302.a n = A213761 (n + 1)

end A213761

/-! ## A213761.P17529323256129958200

`(A051162(n)+A002260(n+1))*A000217(A004736(n+1))`
-/

namespace A213761.P17529323256129958200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A051162 n + A002260 (n + 1)) * A000217 (A004736 (n + 1)).toNat

end

end A213761.P17529323256129958200

namespace A213761

/-- `(A051162(n)+A002260(n+1))*A000217(A004736(n+1))` -/
def P17529323256129958200.Spec : Prop :=
  ∀ n, P17529323256129958200.a n = A213761 (n + 1)

end A213761

/-! ## A213761.P6418276906401787028

`2*A213819(n+1)-A008486(A213500(n+1))`
-/

namespace A213761.P6418276906401787028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213819 (n + 1) - A008486 (A213500 (n + 1)).toNat

end

end A213761.P6418276906401787028

namespace A213761

/-- `2*A213819(n+1)-A008486(A213500(n+1))` -/
def P6418276906401787028.Spec : Prop :=
  ∀ n, P6418276906401787028.a n = A213761 (n + 1)

end A213761

/-! ## A213761.P15938003645772164895

`A005843(A213750(n+1))-A213500(n+1)`
-/

namespace A213761.P15938003645772164895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A213750 (n + 1)).toNat - A213500 (n + 1)

end

end A213761.P15938003645772164895

namespace A213761

/-- `A005843(A213750(n+1))-A213500(n+1)` -/
def P15938003645772164895.Spec : Prop :=
  ∀ n, P15938003645772164895.a n = A213761 (n + 1)

end A213761

/-! ## A213761.P8005629146068854404

`A213750(n+1)+A004277(A213750(n+1))-A213819(n+1)`
-/

namespace A213761.P8005629146068854404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213750 (n + 1) + (A004277 (A213750 (n + 1)).toNat - A213819 (n + 1))

end

end A213761.P8005629146068854404

namespace A213761

/-- `A213750(n+1)+A004277(A213750(n+1))-A213819(n+1)` -/
def P8005629146068854404.Spec : Prop :=
  ∀ n, P8005629146068854404.a n = A213761 (n + 1)

end A213761

/-! ## A213761.P10782174563919999889

`A005843(A213819(n+1)-A213500(n+1))-A213500(n+1)`
-/

namespace A213761.P10782174563919999889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A213819 (n + 1) - A213500 (n + 1)).toNat - A213500 (n + 1)

end

end A213761.P10782174563919999889

namespace A213761

/-- `A005843(A213819(n+1)-A213500(n+1))-A213500(n+1)` -/
def P10782174563919999889.Spec : Prop :=
  ∀ n, P10782174563919999889.a n = A213761 (n + 1)

end A213761

/-! ## A213761.P8233780727948094905

`A008486(A213819(n+1)-A213500(n+1))-A213819(n+1)`
-/

namespace A213761.P8233780727948094905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A213819 (n + 1) - A213500 (n + 1)).toNat - A213819 (n + 1)

end

end A213761.P8233780727948094905

namespace A213761

/-- `A008486(A213819(n+1)-A213500(n+1))-A213819(n+1)` -/
def P8233780727948094905.Spec : Prop :=
  ∀ n, P8233780727948094905.a n = A213761 (n + 1)

end A213761

/-! ## A213761.P14602803274416142417

`A005843(A213819(n+1))-A008486(A213500(n+1))`
-/

namespace A213761.P14602803274416142417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A213819 (n + 1)).toNat - A008486 (A213500 (n + 1)).toNat

end

end A213761.P14602803274416142417

namespace A213761

/-- `A005843(A213819(n+1))-A008486(A213500(n+1))` -/
def P14602803274416142417.Spec : Prop :=
  ∀ n, P14602803274416142417.a n = A213761 (n + 1)

end A213761

/-! ## A213761.P8195598811438456865

`A002264(2*A213825(n+1)-A213773(n+1))`
-/

namespace A213761.P8195598811438456865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (2 * A213825 (n + 1) - A213773 (n + 1)).toNat

end

end A213761.P8195598811438456865

namespace A213761

/-- `A002264(2*A213825(n+1)-A213773(n+1))` -/
def P8195598811438456865.Spec : Prop :=
  ∀ n, P8195598811438456865.a n = A213761 (n + 1)

end A213761

/-!
# A213762: Rectangular array: (row n) = b**c, where b(h) = 2^(h-1), c(h) = 2*n-3+2*h, n>=1, h>=1, and ** = convolution.

The programs for A213762, the canonical program `A213762.P7435540126741328739` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213762 has offset 1).

The definition of A213762 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213762.P7435540126741328739

`1+2*(T(n-1,k)+row(n))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213762

/-- `1+2*(T(n-1,k)+row(n))` -/
def P7435540126741328739.Spec : Prop :=
  ∀ n, (P7435540126741328739.a n : ℤ) = A213762 (n + 1)

theorem P7435540126741328739.correct : P7435540126741328739.Spec := by
  intro n
  simp only [A213762, Nat.add_sub_cancel]

end A213762

/-! ## A213762.P16744309639626172663

`1+T(n-1,k)+row(n)+T(n-1,k)+row(n)` with `a(0)=1`
-/

namespace A213762.P16744309639626172663
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  1 + SequenceMachineLib.triUp a n + SequenceMachineLib.triRow n + SequenceMachineLib.triUp a n + SequenceMachineLib.triRow n

end

end A213762.P16744309639626172663

namespace A213762

/-- `1+T(n-1,k)+row(n)+T(n-1,k)+row(n)` -/
def P16744309639626172663.Spec : Prop :=
  ∀ n, (P16744309639626172663.a n : ℤ) = A213762 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P16744309639626172663.correct : P16744309639626172663.Spec := by
  intro n
  simp only [A213762, Nat.add_sub_cancel, A213762.P16744309639626172663.a, A213762.P7435540126741328739.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A213762

/-! ## A213762.P17944231754686893423

`∑[char[∑[n]]]*2+2*T(n-1,k)-1` with `a(0)=1`
-/

namespace A213762.P17944231754686893423
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) * 2 : ℕ) : ℤ) + 2 * SequenceMachineLib.triUp a n - 1

end

end A213762.P17944231754686893423

namespace A213762

/-- `∑[char[∑[n]]]*2+2*T(n-1,k)-1` -/
def P17944231754686893423.Spec : Prop :=
  ∀ n, P17944231754686893423.a n = A213762 (n + 1)

end A213762

/-! ## A213762.P17416062140120937822

`A131507(n)+2*T(n-1,k)` with `a(0)=1`
-/

namespace A213762.P17416062140120937822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A131507 n + 2 * SequenceMachineLib.triUp a n

end

end A213762.P17416062140120937822

namespace A213762

/-- `A131507(n)+2*T(n-1,k)` -/
def P17416062140120937822.Spec : Prop :=
  ∀ n, P17416062140120937822.a n = A213762 (n + 1)

end A213762

/-! ## A213762.P7635015983272243568

`A005408(row(n))+2*T(n-1,k)` with `a(0)=1`
-/

namespace A213762.P7635015983272243568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A005408 (SequenceMachineLib.triRow n) + 2 * SequenceMachineLib.triUp a n

end

end A213762.P7635015983272243568

namespace A213762

/-- `A005408(row(n))+2*T(n-1,k)` -/
def P7635015983272243568.Spec : Prop :=
  ∀ n, P7635015983272243568.a n = A213762 (n + 1)

end A213762

/-! ## A213762.P11247907091364749785

`A004280(A003057(n+2))+2*T(n-1,k)` with `a(0)=1`
-/

namespace A213762.P11247907091364749785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004280 (A003057 (n + 2)).toNat + 2 * SequenceMachineLib.triUp a n

end

end A213762.P11247907091364749785

namespace A213762

/-- `A004280(A003057(n+2))+2*T(n-1,k)` -/
def P11247907091364749785.Spec : Prop :=
  ∀ n, P11247907091364749785.a n = A213762 (n + 1)

end A213762

/-! ## A213762.P8384699518519268283

`A060747(1+T(n-1,k)+row(n))` with `a(0)=1`
-/

namespace A213762.P8384699518519268283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A060747 (1 + SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n : ℤ)).toNat

end

end A213762.P8384699518519268283

namespace A213762

/-- `A060747(1+T(n-1,k)+row(n))` -/
def P8384699518519268283.Spec : Prop :=
  ∀ n, P8384699518519268283.a n = A213762 (n + 1)

end A213762

/-! ## A213762.P13271272705620533777

`A176271(T(n-1,k)+row(n)+1)` with `a(0)=1`
-/

namespace A213762.P13271272705620533777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A176271 (SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n + 1 : ℤ)).toNat

end

end A213762.P13271272705620533777

namespace A213762

/-- `A176271(T(n-1,k)+row(n)+1)` -/
def P13271272705620533777.Spec : Prop :=
  ∀ n, P13271272705620533777.a n = A213762 (n + 1)

end A213762

/-! ## A213762.P3146659876630837011

`2+A004273(T(n-1,k)+row(n))` with `a(0)=1`
-/

namespace A213762.P3146659876630837011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 + A004273 (SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n : ℤ)).toNat

end

end A213762.P3146659876630837011

namespace A213762

/-- `2+A004273(T(n-1,k)+row(n))` -/
def P3146659876630837011.Spec : Prop :=
  ∀ n, P3146659876630837011.a n = A213762 (n + 1)

end A213762

/-!
# A213763: Principal diagonal of the convolution array A213762.

The programs for A213763, the canonical program `A213763.P12833680941205307654` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213763 has offset 1).

The definition of A213763 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213763.P15574192257097202707

`ogf((1+5x-10x^2)/(1-6x+13x^2-12x^3+4x^4))`
-/

namespace A213763.P15574192257097202707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -10] [1, -6, 13, -12, 4] n

end

end A213763.P15574192257097202707

namespace A213763

/-- `ogf((1+5x-10x^2)/(1-6x+13x^2-12x^3+4x^4))` -/
def P15574192257097202707.Spec : Prop :=
  ∀ n, P15574192257097202707.a n = A213763 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15574192257097202707.correct : P15574192257097202707.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A213763, Nat.add_sub_cancel, A213763.P15574192257097202707.a, A213763.P12833680941205307654.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A213763

/-! ## A213763.P12833680941205307654

`6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=11, a(2)=43, a(3)=127`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213763

/-- `6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` -/
def P12833680941205307654.Spec : Prop :=
  ∀ n, P12833680941205307654.a n = A213763 (n + 1)

theorem P12833680941205307654.correct : P12833680941205307654.Spec := by
  intro n
  simp only [A213763, Nat.add_sub_cancel]

end A213763

/-! ## A213763.P2641400558922039497

`∑[(2*n+5)*2^n-4]`
-/

namespace A213763.P2641400558922039497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 5) * 2 ^ n : ℤ) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213763.P2641400558922039497

namespace A213763

/-- `∑[(2*n+5)*2^n-4]` -/
def P2641400558922039497.Spec : Prop :=
  ∀ n, P2641400558922039497.a n = A213763 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2641400558922039497.correct : P2641400558922039497.Spec := by
  sequence_tactic Tactics.keepers_merged [A213763] [A213763.P2641400558922039497.f1, A213763.P2641400558922039497.a, A213763.P12833680941205307654.a] []

end A213763

/-! ## A213763.P4193148189391866980

`record[lcm(2, 3-n)]*(2^n-1)+1`
-/

namespace A213763.P4193148189391866980
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (3 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) * ((2 ^ n : ℤ) - 1) + 1

end

end A213763.P4193148189391866980

namespace A213763

/-- `record[lcm(2, 3-n)]*(2^n-1)+1` -/
def P4193148189391866980.Spec : Prop :=
  ∀ n, P4193148189391866980.a n = A213763 (n + 1)

end A213763

/-! ## A213763.P18281571171039794480

`A208658(n+2)-3*(n+1)`
-/

namespace A213763.P18281571171039794480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208658 (n + 2) - (3 * (n + 1) : ℤ)

end

end A213763.P18281571171039794480

namespace A213763

/-- `A208658(n+2)-3*(n+1)` -/
def P18281571171039794480.Spec : Prop :=
  ∀ n, P18281571171039794480.a n = A213763 (n + 1)

end A213763

/-! ## A213763.P3447352414630767028

`A014480(n+1)-(4*n+5)`
-/

namespace A213763.P3447352414630767028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014480 (n + 1) - (4 * n + 5 : ℤ)

end

end A213763.P3447352414630767028

namespace A213763

/-- `A014480(n+1)-(4*n+5)` -/
def P3447352414630767028.Spec : Prop :=
  ∀ n, P3447352414630767028.a n = A213763 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3447352414630767028.correct : P3447352414630767028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213763] [A213763.P3447352414630767028.a, A213763.P12833680941205307654.a] [A014480, A014480.P10023141099273982588.a]

end A213763

/-! ## A213763.P246414090800374732

`(4*n+6)*A000225(n)+1`
-/

namespace A213763.P246414090800374732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n + 6 : ℤ) * A000225 n + 1

end

end A213763.P246414090800374732

namespace A213763

/-- `(4*n+6)*A000225(n)+1` -/
def P246414090800374732.Spec : Prop :=
  ∀ n, P246414090800374732.a n = A213763 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P246414090800374732.correct : P246414090800374732.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A213763, Nat.add_sub_cancel, A213763.P246414090800374732.a, A213763.P12833680941205307654.a, A000225, A000225.P6535533121115206393.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A213763, Nat.add_sub_cancel, A213763.P246414090800374732.a, A213763.P12833680941205307654.a, A000225, A000225.P6535533121115206393.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A213763

/-! ## A213763.P10608151594831548360

`(A004767(n)+3)*(2^n-1)+1`
-/

namespace A213763.P10608151594831548360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004767 n + 3) * ((2 ^ n : ℤ) - 1) + 1

end

end A213763.P10608151594831548360

namespace A213763

/-- `(A004767(n)+3)*(2^n-1)+1` -/
def P10608151594831548360.Spec : Prop :=
  ∀ n, P10608151594831548360.a n = A213763 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P10608151594831548360.correct : P10608151594831548360.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A213763, Nat.add_sub_cancel, A213763.P10608151594831548360.a, A213763.P12833680941205307654.a, A004767, A004767.P13352534504447192883.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A213763, Nat.add_sub_cancel, A213763.P10608151594831548360.a, A213763.P12833680941205307654.a, A004767, A004767.P13352534504447192883.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A213763

/-! ## A213763.P18277527967459944202

`(2*n+3)*(A000079(n+1)-2)+1`
-/

namespace A213763.P18277527967459944202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 3 : ℤ) * (A000079 (n + 1) - 2) + 1

end

end A213763.P18277527967459944202

namespace A213763

/-- `(2*n+3)*(A000079(n+1)-2)+1` -/
def P18277527967459944202.Spec : Prop :=
  ∀ n, P18277527967459944202.a n = A213763 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P18277527967459944202.correct : P18277527967459944202.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A213763, Nat.add_sub_cancel, A213763.P18277527967459944202.a, A213763.P12833680941205307654.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A213763, Nat.add_sub_cancel, A213763.P18277527967459944202.a, A213763.P12833680941205307654.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A213763

/-! ## A213763.P689065399799355090

`A051667(n)+A048479(n)`
-/

namespace A213763.P689065399799355090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051667 n + A048479 n

end

end A213763.P689065399799355090

namespace A213763

/-- `A051667(n)+A048479(n)` -/
def P689065399799355090.Spec : Prop :=
  ∀ n, P689065399799355090.a n = A213763 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P689065399799355090.correct : P689065399799355090.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213763] [A213763.P689065399799355090.a, A213763.P12833680941205307654.a] [A048479, A048479.P1911745015479396287.a, A051667, A051667.P4584506369535307113.a]

end A213763

/-! ## A213763.P12111850363616048134

`A131438(n+1)+A059672(n)`
-/

namespace A213763.P12111850363616048134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131438 (n + 1) + A059672 n

end

end A213763.P12111850363616048134

namespace A213763

/-- `A131438(n+1)+A059672(n)` -/
def P12111850363616048134.Spec : Prop :=
  ∀ n, P12111850363616048134.a n = A213763 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P12111850363616048134.correct : P12111850363616048134.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A213763, Nat.add_sub_cancel, A213763.P12111850363616048134.a, A213763.P12833680941205307654.a, A059672, A059672.P12148314090275833649.a, A131438, A131438.P11960610347211127072.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A213763, Nat.add_sub_cancel, A213763.P12111850363616048134.a, A213763.P12833680941205307654.a, A059672, A059672.P12148314090275833649.a, A131438, A131438.P11960610347211127072.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213763

/-! ## A213763.P12644156491712255871

`A362526(n+1)+A276659(n)`
-/

namespace A213763.P12644156491712255871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362526 (n + 1) + A276659 n

end

end A213763.P12644156491712255871

namespace A213763

/-- `A362526(n+1)+A276659(n)` -/
def P12644156491712255871.Spec : Prop :=
  ∀ n, P12644156491712255871.a n = A213763 (n + 1)

end A213763

/-! ## A213763.P17114356880702501713

`A142964(n)+2*A059672(n)`
-/

namespace A213763.P17114356880702501713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142964 n + 2 * A059672 n

end

end A213763.P17114356880702501713

namespace A213763

/-- `A142964(n)+2*A059672(n)` -/
def P17114356880702501713.Spec : Prop :=
  ∀ n, P17114356880702501713.a n = A213763 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P17114356880702501713.correct : P17114356880702501713.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A213763, Nat.add_sub_cancel, A213763.P17114356880702501713.a, A213763.P12833680941205307654.a, A059672, A059672.P12148314090275833649.a, A142964, A142964.P13021207393841812729.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A213763, Nat.add_sub_cancel, A213763.P17114356880702501713.a, A213763.P12833680941205307654.a, A059672, A059672.P12148314090275833649.a, A142964, A142964.P13021207393841812729.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213763

/-! ## A213763.P11942304185922834216

`∑[A033484(n)]+n*A134067(n)`
-/

namespace A213763.P11942304185922834216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033484 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ) * A134067 n

end

end A213763.P11942304185922834216

namespace A213763

/-- `∑[A033484(n)]+n*A134067(n)` -/
def P11942304185922834216.Spec : Prop :=
  ∀ n, P11942304185922834216.a n = A213763 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11942304185922834216.correct : P11942304185922834216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213763] [A213763.P11942304185922834216.f1, A213763.P11942304185922834216.a, A213763.P12833680941205307654.a] [A033484, A033484.P10856640375789116383.a, A134067, A134067.P7250719761547310803.a]

end A213763

/-! ## A213763.P10356915157607879697

`A145654(n+1)+A118414(n+1)`
-/

namespace A213763.P10356915157607879697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145654 (n + 1) + A118414 (n + 1)

end

end A213763.P10356915157607879697

namespace A213763

/-- `A145654(n+1)+A118414(n+1)` -/
def P10356915157607879697.Spec : Prop :=
  ∀ n, P10356915157607879697.a n = A213763 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P10356915157607879697.correct : P10356915157607879697.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A213763, Nat.add_sub_cancel, A213763.P10356915157607879697.a, A213763.P12833680941205307654.a, A118414, A118414.P17819982263612519796.a, A145654, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A213763, Nat.add_sub_cancel, A213763.P10356915157607879697.a, A213763.P12833680941205307654.a, A118414, A118414.P17819982263612519796.a, A145654, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213763

/-! ## A213763.P4939751831927395398

`A002064(n+2)-A100315(n+1)`
-/

namespace A213763.P4939751831927395398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002064 (n + 2) - A100315 (n + 1)

end

end A213763.P4939751831927395398

namespace A213763

/-- `A002064(n+2)-A100315(n+1)` -/
def P4939751831927395398.Spec : Prop :=
  ∀ n, P4939751831927395398.a n = A213763 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4939751831927395398.correct : P4939751831927395398.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213763] [A213763.P4939751831927395398.a, A213763.P12833680941205307654.a] [A002064, A002064.P16424863031535762998.a, A100315, A100315.P7336412497841908468.a]

end A213763

/-! ## A213763.P3213230365060843404

`A339771(n)+2*A145654(n+1)`
-/

namespace A213763.P3213230365060843404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339771 n + 2 * A145654 (n + 1)

end

end A213763.P3213230365060843404

namespace A213763

/-- `A339771(n)+2*A145654(n+1)` -/
def P3213230365060843404.Spec : Prop :=
  ∀ n, P3213230365060843404.a n = A213763 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P3213230365060843404.correct : P3213230365060843404.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A213763, Nat.add_sub_cancel, A213763.P3213230365060843404.a, A213763.P12833680941205307654.a, A145654, A145654.P7427582297389313429.a, A339771, A339771.P5084121294361121818.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A213763, Nat.add_sub_cancel, A213763.P3213230365060843404.a, A213763.P12833680941205307654.a, A145654, A145654.P7427582297389313429.a, A339771, A339771.P5084121294361121818.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213763

/-! ## A213763.P11399328265339234567

`A048488(n)+n*A028399(n+2)`
-/

namespace A213763.P11399328265339234567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048488 n + (n : ℤ) * A028399 (n + 2)

end

end A213763.P11399328265339234567

namespace A213763

/-- `A048488(n)+n*A028399(n+2)` -/
def P11399328265339234567.Spec : Prop :=
  ∀ n, P11399328265339234567.a n = A213763 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P11399328265339234567.correct : P11399328265339234567.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A213763, Nat.add_sub_cancel, A213763.P11399328265339234567.a, A213763.P12833680941205307654.a, A028399, A028399.P13231387857369289055.a, A048488, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A213763, Nat.add_sub_cancel, A213763.P11399328265339234567.a, A213763.P12833680941205307654.a, A028399, A028399.P13231387857369289055.a, A048488, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213763

/-! ## A213763.P4438323365756134745

`A213569(n+1)+A213569(n+1)-A000225(n+1)`
-/

namespace A213763.P4438323365756134745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213569 (n + 1) + A213569 (n + 1) - A000225 (n + 1)

end

end A213763.P4438323365756134745

namespace A213763

/-- `A213569(n+1)+A213569(n+1)-A000225(n+1)` -/
def P4438323365756134745.Spec : Prop :=
  ∀ n, P4438323365756134745.a n = A213763 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P4438323365756134745.correct : P4438323365756134745.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A213763, Nat.add_sub_cancel, A213763.P4438323365756134745.a, A213763.P12833680941205307654.a, A000225, A000225.P6535533121115206393.a, A213569, A213569.P17228227837292811730.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A213763, Nat.add_sub_cancel, A213763.P4438323365756134745.a, A213763.P12833680941205307654.a, A000225, A000225.P6535533121115206393.a, A213569, A213569.P17228227837292811730.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213763

/-! ## A213763.P2603347031716484300

`Δ[∑[A000225(n)]*A004273(n)]`
-/

namespace A213763.P2603347031716484300
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A004273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213763.P2603347031716484300

namespace A213763

/-- `Δ[∑[A000225(n)]*A004273(n)]` -/
def P2603347031716484300.Spec : Prop :=
  ∀ n, P2603347031716484300.a n = A213763 (n + 1)

end A213763

/-!
# A213764: Antidiagonal sums of the convolution array A213762.

The programs for A213764, the canonical program `A213764.P5320050557074539896` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213764 has offset 1).

The definition of A213764 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213764.P5320050557074539896

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=8, a(2)=31, a(3)=90`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213764

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P5320050557074539896.Spec : Prop :=
  ∀ n, P5320050557074539896.a n = A213764 (n + 1)

theorem P5320050557074539896.correct : P5320050557074539896.Spec := by
  intro n
  simp only [A213764, Nat.add_sub_cancel]

end A213764

/-! ## A213764.P16705996093898151055

`∑[∑[5*2^n-4]]`
-/

namespace A213764.P16705996093898151055
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * 2 ^ n : ℤ) - 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213764.P16705996093898151055

namespace A213764

/-- `∑[∑[5*2^n-4]]` -/
def P16705996093898151055.Spec : Prop :=
  ∀ n, P16705996093898151055.a n = A213764 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16705996093898151055.correct : P16705996093898151055.Spec := by
  sequence_tactic Tactics.keepers_merged [A213764] [A213764.P16705996093898151055.f2, A213764.P16705996093898151055.f1, A213764.P16705996093898151055.a, A213764.P5320050557074539896.a] []

end A213764

/-! ## A213764.P17281697169848999401

`ogf((1+3x)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A213764.P17281697169848999401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -5, 9, -7, 2] n

end

end A213764.P17281697169848999401

namespace A213764

/-- `ogf((1+3x)/(1-5x+9x^2-7x^3+2x^4))` -/
def P17281697169848999401.Spec : Prop :=
  ∀ n, P17281697169848999401.a n = A213764 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17281697169848999401.correct : P17281697169848999401.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A213764, Nat.add_sub_cancel, A213764.P17281697169848999401.a, A213764.P5320050557074539896.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A213764

/-! ## A213764.P5411966674455699928

`∑[∑[2*(a(n-1)+2)]]` with `a(0)=1`
-/

namespace A213764.P5411966674455699928
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  2 * (f2 (n - 1) + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213764.P5411966674455699928

namespace A213764

/-- `∑[∑[2*(a(n-1)+2)]]` -/
def P5411966674455699928.Spec : Prop :=
  ∀ n, (P5411966674455699928.a n : ℤ) = A213764 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5411966674455699928.correct : P5411966674455699928.Spec := by
  sequence_tactic Tactics.offset_window_closers [A213764] [A213764.P5411966674455699928.f2, A213764.P5411966674455699928.f1, A213764.P5411966674455699928.a, A213764.P5320050557074539896.a] []

end A213764

/-! ## A213764.P1240191729785986176

`∑[∑[∑[2*a(n-1)]]]` with `a(0)=1, a(1)=5`
-/

namespace A213764.P1240191729785986176
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f3 =>
  2 * f3 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213764.P1240191729785986176

namespace A213764

/-- `∑[∑[∑[2*a(n-1)]]]` -/
def P1240191729785986176.Spec : Prop :=
  ∀ n, (P1240191729785986176.a n : ℤ) = A213764 (n + 1)

end A213764

/-! ## A213764.P3426104914088903442

`floor(∑[∑[a(n-1)+a(n-1)+4]])` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A213764.P3426104914088903442
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + (f2 (n - 1) + 4)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213764.P3426104914088903442

namespace A213764

/-- `floor(∑[∑[a(n-1)+a(n-1)+4]])` -/
def P3426104914088903442.Spec : Prop :=
  ∀ n, (P3426104914088903442.a n : ℤ) = A213764 (n + 1)

end A213764

/-! ## A213764.P14941840842885702441

`2*(a(n-1)+(n+1)²)-(n+1)` with `a(0)=1`
-/

namespace A213764.P14941840842885702441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) + ((n + 1) ^ 2 : ℤ)) - (n + 1 : ℤ)

end

end A213764.P14941840842885702441

namespace A213764

/-- `2*(a(n-1)+(n+1)²)-(n+1)` -/
def P14941840842885702441.Spec : Prop :=
  ∀ n, P14941840842885702441.a n = A213764 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14941840842885702441.correct : P14941840842885702441.Spec := by
  sequence_tactic Tactics.keepers_merged [A213764] [A213764.P14941840842885702441.a, A213764.P5320050557074539896.a] []

end A213764

/-! ## A213764.P16596849928416463143

`lcm(2, a(n-1)+(n+1)²)-(n+1)` with `a(0)=1`
-/

namespace A213764.P16596849928416463143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lcm 2 (a (n - 1) + ((n + 1) ^ 2 : ℤ)) : ℤ) - (n + 1 : ℤ)

end

end A213764.P16596849928416463143

namespace A213764

/-- `lcm(2, a(n-1)+(n+1)²)-(n+1)` -/
def P16596849928416463143.Spec : Prop :=
  ∀ n, P16596849928416463143.a n = A213764 (n + 1)

end A213764

/-! ## A213764.P2502529757195175324

`2*a(n-1)+(2*n+1)*(n+1)` with `a(0)=1`
-/

namespace A213764.P2502529757195175324
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + (2 * n + 1) * (n + 1)

end

end A213764.P2502529757195175324

namespace A213764

/-- `2*a(n-1)+(2*n+1)*(n+1)` -/
def P2502529757195175324.Spec : Prop :=
  ∀ n, (P2502529757195175324.a n : ℤ) = A213764 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2502529757195175324.correct : P2502529757195175324.Spec := by
  sequence_tactic Tactics.keepers_merged [A213764] [A213764.P2502529757195175324.a, A213764.P5320050557074539896.a] []

end A213764

/-! ## A213764.P13313141114344825568

`∑[a(n-1)+4]+a(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A213764.P13313141114344825568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (a (n - 1) + a (n - 1))

end

end A213764.P13313141114344825568

namespace A213764

/-- `∑[a(n-1)+4]+a(n-1)+a(n-1)` -/
def P13313141114344825568.Spec : Prop :=
  ∀ n, (P13313141114344825568.a n : ℤ) = A213764 (n + 1)

end A213764

/-! ## A213764.P16971109698910480150

`a(n-1)+A247904(n)+n` with `a(0)=1`
-/

namespace A213764.P16971109698910480150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A247904 n + (n : ℤ))

end

end A213764.P16971109698910480150

namespace A213764

/-- `a(n-1)+A247904(n)+n` -/
def P16971109698910480150.Spec : Prop :=
  ∀ n, P16971109698910480150.a n = A213764 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16971109698910480150.correct : P16971109698910480150.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213764] [A213764.P16971109698910480150.a, A213764.P5320050557074539896.a] [A247904, A247904.P15407429314126461153.a]

end A213764

/-! ## A213764.P17474334216439540014

`a(n-1)+A169831(n)-n` with `a(0)=1`
-/

namespace A213764.P17474334216439540014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A169831 n - (n : ℤ))

end

end A213764.P17474334216439540014

namespace A213764

/-- `a(n-1)+A169831(n)-n` -/
def P17474334216439540014.Spec : Prop :=
  ∀ n, P17474334216439540014.a n = A213764 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17474334216439540014.correct : P17474334216439540014.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213764] [A213764.P17474334216439540014.a, A213764.P5320050557074539896.a] [A169831, A169831.P10133078793643380953.a]

end A213764

/-! ## A213764.P1120648617887981832

`A001844(n)+2*a(n-1)+n` with `a(0)=1`
-/

namespace A213764.P1120648617887981832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001844 n + 2 * a (n - 1) + (n : ℤ)

end

end A213764.P1120648617887981832

namespace A213764

/-- `A001844(n)+2*a(n-1)+n` -/
def P1120648617887981832.Spec : Prop :=
  ∀ n, P1120648617887981832.a n = A213764 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1120648617887981832.correct : P1120648617887981832.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213764] [A213764.P1120648617887981832.a, A213764.P5320050557074539896.a] [A001844, A001844.P5037395199076350534.a]

end A213764

/-! ## A213764.P16793611944272094003

`A257448(n+1)-A047520(n)`
-/

namespace A213764.P16793611944272094003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257448 (n + 1) - A047520 n

end

end A213764.P16793611944272094003

namespace A213764

/-- `A257448(n+1)-A047520(n)` -/
def P16793611944272094003.Spec : Prop :=
  ∀ n, P16793611944272094003.a n = A213764 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16793611944272094003.correct : P16793611944272094003.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213764] [A213764.P16793611944272094003.a, A213764.P5320050557074539896.a] [A047520, A047520.P11197245051998526120.a, A257448, A257448.P1466205608425500141.a]

end A213764

/-! ## A213764.P10295178582827118304

`A247904(n+1)-A001844(n+1)`
-/

namespace A213764.P10295178582827118304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247904 (n + 1) - A001844 (n + 1)

end

end A213764.P10295178582827118304

namespace A213764

/-- `A247904(n+1)-A001844(n+1)` -/
def P10295178582827118304.Spec : Prop :=
  ∀ n, P10295178582827118304.a n = A213764 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P10295178582827118304.correct : P10295178582827118304.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A213764, Nat.add_sub_cancel, A213764.P10295178582827118304.a, A213764.P5320050557074539896.a, A001844, A001844.P5037395199076350534.a, A247904, A247904.P15407429314126461153.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A213764, Nat.add_sub_cancel, A213764.P10295178582827118304.a, A213764.P5320050557074539896.a, A001844, A001844.P5037395199076350534.a, A247904, A247904.P15407429314126461153.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A213764

/-! ## A213764.P1107475560904100107

`A126284(n+2)-A000384(n+2)`
-/

namespace A213764.P1107475560904100107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126284 (n + 2) - A000384 (n + 2)

end

end A213764.P1107475560904100107

namespace A213764

/-- `A126284(n+2)-A000384(n+2)` -/
def P1107475560904100107.Spec : Prop :=
  ∀ n, P1107475560904100107.a n = A213764 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P1107475560904100107.correct : P1107475560904100107.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A213764, Nat.add_sub_cancel, A213764.P1107475560904100107.a, A213764.P5320050557074539896.a, A000384, A000384.P5392390561999168282.a, A126284, A126284.P7116744339461656326.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A213764, Nat.add_sub_cancel, A213764.P1107475560904100107.a, A213764.P5320050557074539896.a, A000384, A000384.P5392390561999168282.a, A126284, A126284.P7116744339461656326.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A213764

/-! ## A213764.P7054682854149639150

`A095264(n+1)+2*A047520(n)`
-/

namespace A213764.P7054682854149639150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095264 (n + 1) + 2 * A047520 n

end

end A213764.P7054682854149639150

namespace A213764

/-- `A095264(n+1)+2*A047520(n)` -/
def P7054682854149639150.Spec : Prop :=
  ∀ n, P7054682854149639150.a n = A213764 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7054682854149639150.correct : P7054682854149639150.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213764] [A213764.P7054682854149639150.a, A213764.P5320050557074539896.a] [A047520, A047520.P11197245051998526120.a, A095264, A095264.P12701636073278294309.a]

end A213764

/-! ## A213764.P7433052802709843605

`A047520(n+1)+A047520(n)+A000295(n+1)`
-/

namespace A213764.P7433052802709843605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047520 (n + 1) + A047520 n + A000295 (n + 1)

end

end A213764.P7433052802709843605

namespace A213764

/-- `A047520(n+1)+A047520(n)+A000295(n+1)` -/
def P7433052802709843605.Spec : Prop :=
  ∀ n, P7433052802709843605.a n = A213764 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7433052802709843605.correct : P7433052802709843605.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213764] [A213764.P7433052802709843605.a, A213764.P5320050557074539896.a] [A000295, A000295.P9955939544913215267.a, A047520, A047520.P11197245051998526120.a]

end A213764

/-! ## A213764.P11520538387513117805

`A047520(n+1)+A047520(n+1)-A125128(n+1)`
-/

namespace A213764.P11520538387513117805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047520 (n + 1) + A047520 (n + 1) - A125128 (n + 1)

end

end A213764.P11520538387513117805

namespace A213764

/-- `A047520(n+1)+A047520(n+1)-A125128(n+1)` -/
def P11520538387513117805.Spec : Prop :=
  ∀ n, P11520538387513117805.a n = A213764 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11520538387513117805.correct : P11520538387513117805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213764] [A213764.P11520538387513117805.a, A213764.P5320050557074539896.a] [A047520, A047520.P11197245051998526120.a, A125128, A125128.P15302475142462672969.a]

end A213764

/-! ## A213764.P9657640598643385961

`A298564(n+1)-2*A285361(n)`
-/

namespace A213764.P9657640598643385961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298564 (n + 1) - 2 * A285361 n

end

end A213764.P9657640598643385961

namespace A213764

/-- `A298564(n+1)-2*A285361(n)` -/
def P9657640598643385961.Spec : Prop :=
  ∀ n, P9657640598643385961.a n = A213764 (n + 1)

end A213764

/-!
# A213765: Rectangular array: (row n) = b**c, where b(h) = 2*n-1, c(h) = F(n-1+h), F=A000045 (Fibonacci numbers), n>=1, h>=1, and ** = convolution.

The programs for A213765, the canonical program `A213765.P15708373216718192462` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213765 has offset 1).

The definition of A213765 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213765.P15708373216718192462

`2*A213576(n+1)-A204922(n+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A213765

/-- `2*A213576(n+1)-A204922(n+1)` -/
def P15708373216718192462.Spec : Prop :=
  ∀ n, P15708373216718192462.a n = A213765 (n + 1)

theorem P15708373216718192462.correct : P15708373216718192462.Spec := by
  intro n
  simp only [A213765, Nat.add_sub_cancel]

end A213765

/-! ## A213765.P11303757743726727991

`2*A213576(n+1)-A005206(A193999(n+1))`
-/

namespace A213765.P11303757743726727991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213576 (n + 1) - A005206 (A193999 (n + 1)).toNat

end

end A213765.P11303757743726727991

namespace A213765

/-- `2*A213576(n+1)-A005206(A193999(n+1))` -/
def P11303757743726727991.Spec : Prop :=
  ∀ n, P11303757743726727991.a n = A213765 (n + 1)

end A213765

/-! ## A213765.P11424248440641486633

`A005843(A213576(n+1))-A204922(n+1)`
-/

namespace A213765.P11424248440641486633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A213576 (n + 1)).toNat - A204922 (n + 1)

end

end A213765.P11424248440641486633

namespace A213765

/-- `A005843(A213576(n+1))-A204922(n+1)` -/
def P11424248440641486633.Spec : Prop :=
  ∀ n, P11424248440641486633.a n = A213765 (n + 1)

end A213765

/-! ## A213765.P18294247164957082531

`A005843(A213576(n+1))-A005206(A193999(n+1))`
-/

namespace A213765.P18294247164957082531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A213576 (n + 1)).toNat - A005206 (A193999 (n + 1)).toNat

end

end A213765.P18294247164957082531

namespace A213765

/-- `A005843(A213576(n+1))-A005206(A193999(n+1))` -/
def P18294247164957082531.Spec : Prop :=
  ∀ n, P18294247164957082531.a n = A213765 (n + 1)

end A213765

/-!
# A213766: Principal diagonal of the convolution array A213765.

The programs for A213766, the canonical program `A213766.P6351395033382649602` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213766 has offset 1).

The definition of A213766 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 238 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213766.P6351395033382649602

`A023860(2*(1+n))-A099920(n)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A213766

/-- `A023860(2*(1+n))-A099920(n)` -/
def P6351395033382649602.Spec : Prop :=
  ∀ n, P6351395033382649602.a n = A213766 (n + 1)

theorem P6351395033382649602.correct : P6351395033382649602.Spec := by
  intro n
  simp only [A213766, Nat.add_sub_cancel]

end A213766

/-! ## A213766.P16406735444257010433

`A023864(1+2*n)-A099920(n)`
-/

namespace A213766.P16406735444257010433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023864 (1 + 2 * n) - A099920 n

end

end A213766.P16406735444257010433

namespace A213766

/-- `A023864(1+2*n)-A099920(n)` -/
def P16406735444257010433.Spec : Prop :=
  ∀ n, P16406735444257010433.a n = A213766 (n + 1)

end A213766

/-! ## A213766.P16162659521316670272

`A023860(2*n+1)+A023860(2*n+1)-A129361(2*n)`
-/

namespace A213766.P16162659521316670272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023860 (2 * n + 1) + (A023860 (2 * n + 1) - A129361 (2 * n))

end

end A213766.P16162659521316670272

namespace A213766

/-- `A023860(2*n+1)+A023860(2*n+1)-A129361(2*n)` -/
def P16162659521316670272.Spec : Prop :=
  ∀ n, P16162659521316670272.a n = A213766 (n + 1)

end A213766

/-! ## A213766.P4961624140244127329

`2*A023860(2*n+1)-A129361(2*n)`
-/

namespace A213766.P4961624140244127329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023860 (2 * n + 1) - A129361 (2 * n)

end

end A213766.P4961624140244127329

namespace A213766

/-- `2*A023860(2*n+1)-A129361(2*n)` -/
def P4961624140244127329.Spec : Prop :=
  ∀ n, P4961624140244127329.a n = A213766 (n + 1)

end A213766

/-! ## A213766.P9706801140229784649

`A213765(1+∑[4*n])`
-/

namespace A213766.P9706801140229784649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213765 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A213766.P9706801140229784649

namespace A213766

/-- `A213765(1+∑[4*n])` -/
def P9706801140229784649.Spec : Prop :=
  ∀ n, P9706801140229784649.a n = A213766 (n + 1)

end A213766

/-!
# A213767: Antidiagonal sums of the convolution array A213765.

The programs for A213767, the canonical program `A213767.P7252667460162350283` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213767 has offset 1).

The definition of A213767 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213767.P6679393219280527628

`(n+1)*A000045(n+6)-A000032(n+7)+2*(2*(n+1)+9)`
-/

namespace A213767.P6679393219280527628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000045 (n + 6) - A000032 (n + 7) + (2 * (2 * (n + 1) + 9) : ℤ)

end

end A213767.P6679393219280527628

namespace A213767

/-- `(n+1)*A000045(n+6)-A000032(n+7)+2*(2*(n+1)+9)` -/
def P6679393219280527628.Spec : Prop :=
  ∀ n, P6679393219280527628.a n = A213767 (n + 1)

end A213767

/-! ## A213767.P7252667460162350283

`4*a(n-1)-4*a(n-2)-2*a(n-3)+4*a(n-4)-a(n-6)` with `a(0)=1, a(1)=5, a(2)=17, a(3)=47, a(4)=114, a(5)=254`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213767

/-- `4*a(n-1)-4*a(n-2)-2*a(n-3)+4*a(n-4)-a(n-6)` -/
def P7252667460162350283.Spec : Prop :=
  ∀ n, P7252667460162350283.a n = A213767 (n + 1)

theorem P7252667460162350283.correct : P7252667460162350283.Spec := by
  intro n
  simp only [A213767, Nat.add_sub_cancel]

end A213767

/-! ## A213767.P5164675671397366534

`∑[∑[ogf((1+x+x^2+x^3)/(1-2x-x^2+2x^3+x^4))]]`
-/

namespace A213767.P5164675671397366534
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 1] [1, -2, -1, 2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213767.P5164675671397366534

namespace A213767

/-- `∑[∑[ogf((1+x+x^2+x^3)/(1-2x-x^2+2x^3+x^4))]]` -/
def P5164675671397366534.Spec : Prop :=
  ∀ n, P5164675671397366534.a n = A213767 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5164675671397366534.correct : P5164675671397366534.Spec := by
  sequence_tactic Tactics.keepers_merged [A213767] [A213767.P5164675671397366534.f2, A213767.P5164675671397366534.f1, A213767.P5164675671397366534.a, A213767.P7252667460162350283.a] []

end A213767

/-! ## A213767.P13646691675996596685

`∑[∑[A136376(1+n)]]`
-/

namespace A213767.P13646691675996596685
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136376 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213767.P13646691675996596685

namespace A213767

/-- `∑[∑[A136376(1+n)]]` -/
def P13646691675996596685.Spec : Prop :=
  ∀ n, P13646691675996596685.a n = A213767 (n + 1)

end A213767

/-! ## A213767.P10946732818476557352

`∑[(n-1)*A020701(n)+4]`
-/

namespace A213767.P10946732818476557352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A020701 n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213767.P10946732818476557352

namespace A213767

/-- `∑[(n-1)*A020701(n)+4]` -/
def P10946732818476557352.Spec : Prop :=
  ∀ n, P10946732818476557352.a n = A213767 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10946732818476557352.correct : P10946732818476557352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213767] [A213767.P10946732818476557352.f1, A213767.P10946732818476557352.a, A213767.P7252667460162350283.a] [A020701, A020701.P3023773977330208485.a]

end A213767

/-! ## A213767.P9738712837678006318

`∑[∑[A000032(n+1)+a(n-2)+a(n-1)]]` with `a(0)=1, a(1)=3`
-/

namespace A213767.P9738712837678006318
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f2 =>
  A000032 (n + 1) + (f2 (n - 2) + f2 (n - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213767.P9738712837678006318

namespace A213767

/-- `∑[∑[A000032(n+1)+a(n-2)+a(n-1)]]` -/
def P9738712837678006318.Spec : Prop :=
  ∀ n, P9738712837678006318.a n = A213767 (n + 1)

end A213767

/-! ## A213767.P11142853271247507536

`∑[∑[A014739(n)+A014286(n)]]`
-/

namespace A213767.P11142853271247507536
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014739 n + A014286 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213767.P11142853271247507536

namespace A213767

/-- `∑[∑[A014739(n)+A014286(n)]]` -/
def P11142853271247507536.Spec : Prop :=
  ∀ n, P11142853271247507536.a n = A213767 (n + 1)

end A213767

/-! ## A213767.P6926856817851113877

`∑[A014286(n+1)+A014286(n)]`
-/

namespace A213767.P6926856817851113877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014286 (n + 1) + A014286 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213767.P6926856817851113877

namespace A213767

/-- `∑[A014286(n+1)+A014286(n)]` -/
def P6926856817851113877.Spec : Prop :=
  ∀ n, P6926856817851113877.a n = A213767 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6926856817851113877.correct : P6926856817851113877.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213767] [A213767.P6926856817851113877.f1, A213767.P6926856817851113877.a, A213767.P7252667460162350283.a] [A014286, A014286.P3857901398610574397.a]

end A213767

/-! ## A213767.P1827957098027292157

`∑[∑[A023607(n)+A007502(n+1)]]`
-/

namespace A213767.P1827957098027292157
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023607 n + A007502 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213767.P1827957098027292157

namespace A213767

/-- `∑[∑[A023607(n)+A007502(n+1)]]` -/
def P1827957098027292157.Spec : Prop :=
  ∀ n, P1827957098027292157.a n = A213767 (n + 1)

end A213767

/-! ## A213767.P683552222297114838

`∑[∑[A000045(n+1)+n*A000045(n+2)]]`
-/

namespace A213767.P683552222297114838
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (n : ℤ) * A000045 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213767.P683552222297114838

namespace A213767

/-- `∑[∑[A000045(n+1)+n*A000045(n+2)]]` -/
def P683552222297114838.Spec : Prop :=
  ∀ n, P683552222297114838.a n = A213767 (n + 1)

end A213767

/-!
# A213768: Rectangular array: (row n) = b**c, where b(h) = F(h), c(h) = 2*n-3+2*h, F=A000045 (Fibonacci numbers), n>=1, h>=1, and ** = convolution.

The programs for A213768, the canonical program `A213768.P6784078122479010732` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213768 has offset 1).

The definition of A213768 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213768.P8965533889930142580

`T(n-2,k)+T(n-1,k)+2*row(n)+1` with `a(0)=1`
-/

namespace A213768.P8965533889930142580
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triRow n + 1

end

end A213768.P8965533889930142580

namespace A213768

/-- `T(n-2,k)+T(n-1,k)+2*row(n)+1` -/
def P8965533889930142580.Spec : Prop :=
  ∀ n, (P8965533889930142580.a n : ℤ) = A213768 (n + 1)

end A213768

/-! ## A213768.P6490410520005385983

`A213774(n+1)-T(n-1,k)` with `a(0)=1`
-/

namespace A213768.P6490410520005385983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A213774 (n + 1) - SequenceMachineLib.triUp a n

end

end A213768.P6490410520005385983

namespace A213768

/-- `A213774(n+1)-T(n-1,k)` -/
def P6490410520005385983.Spec : Prop :=
  ∀ n, P6490410520005385983.a n = A213768 (n + 1)

end A213768

/-! ## A213768.P6784078122479010732

`2*A213579(n+1)-A104582(n+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A213768

/-- `2*A213579(n+1)-A104582(n+1)` -/
def P6784078122479010732.Spec : Prop :=
  ∀ n, P6784078122479010732.a n = A213768 (n + 1)

theorem P6784078122479010732.correct : P6784078122479010732.Spec := by
  intro n
  simp only [A213768, Nat.add_sub_cancel]

end A213768

/-! ## A213768.P15620731306970611475

`A004277(A213579(n+1))-A104582(n+1)`
-/

namespace A213768.P15620731306970611475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A213579 (n + 1)).toNat - A104582 (n + 1)

end

end A213768.P15620731306970611475

namespace A213768

/-- `A004277(A213579(n+1))-A104582(n+1)` -/
def P15620731306970611475.Spec : Prop :=
  ∀ n, P15620731306970611475.a n = A213768 (n + 1)

end A213768

/-!
# A213769: Principal diagonal of the convolution array A213768.

The programs for A213769, the canonical program `A213769.P7680823754271710707` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213769 has offset 1).

The definition of A213769 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213769.P7680823754271710707

`4*a(n-1)-4*a(n-2)-2*a(n-3)+4*a(n-4)-a(n-6)` with `a(0)=1, a(1)=8, a(2)=26, a(3)=63, a(4)=136, a(5)=272`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213769

/-- `4*a(n-1)-4*a(n-2)-2*a(n-3)+4*a(n-4)-a(n-6)` -/
def P7680823754271710707.Spec : Prop :=
  ∀ n, P7680823754271710707.a n = A213769 (n + 1)

theorem P7680823754271710707.correct : P7680823754271710707.Spec := by
  intro n
  simp only [A213769, Nat.add_sub_cancel]

end A213769

/-! ## A213769.P7400630825354303181

`A024463(Δ[n²])`
-/

namespace A213769.P7400630825354303181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024463 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A213769.P7400630825354303181

namespace A213769

/-- `A024463(Δ[n²])` -/
def P7400630825354303181.Spec : Prop :=
  ∀ n, P7400630825354303181.a n = A213769 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7400630825354303181.correct : P7400630825354303181.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213769] [A213769.P7400630825354303181.f1, A213769.P7400630825354303181.a, A213769.P7680823754271710707.a] [A024463, A024463.P15754896591968856994.a]

end A213769

/-! ## A213769.P6297280143223801973

`A213585(1+n)+A023607(n)`
-/

namespace A213769.P6297280143223801973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213585 (1 + n) + A023607 n

end

end A213769.P6297280143223801973

namespace A213769

/-- `A213585(1+n)+A023607(n)` -/
def P6297280143223801973.Spec : Prop :=
  ∀ n, P6297280143223801973.a n = A213769 (n + 1)

end A213769

/-! ## A213769.P9306702290255459317

`∑[A000032(n+1)]+(n+1)*A168193(n)`
-/

namespace A213769.P9306702290255459317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ) * A168193 n

end

end A213769.P9306702290255459317

namespace A213769

/-- `∑[A000032(n+1)]+(n+1)*A168193(n)` -/
def P9306702290255459317.Spec : Prop :=
  ∀ n, P9306702290255459317.a n = A213769 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9306702290255459317.correct : P9306702290255459317.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213769] [A213769.P9306702290255459317.f1, A213769.P9306702290255459317.a, A213769.P7680823754271710707.a] [A000032, A000032.P8352177345629330861.a, A168193, A168193.P10033512296613066054.a]

end A213769

/-! ## A213769.P11788632227758220126

`∑[A000204(n+1)]+(n+1)*A168193(n)`
-/

namespace A213769.P11788632227758220126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ) * A168193 n

end

end A213769.P11788632227758220126

namespace A213769

/-- `∑[A000204(n+1)]+(n+1)*A168193(n)` -/
def P11788632227758220126.Spec : Prop :=
  ∀ n, P11788632227758220126.a n = A213769 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11788632227758220126.correct : P11788632227758220126.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213769] [A213769.P11788632227758220126.f1, A213769.P11788632227758220126.a, A213769.P7680823754271710707.a] [A000204, A000204.P16665566879852712575.a, A168193, A168193.P10033512296613066054.a]

end A213769

/-! ## A213769.P8428181680657761781

`A023607(n)+Δ[n*A001891(n)]`
-/

namespace A213769.P8428181680657761781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A001891 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023607 n + (f1 (n + 1) - f1 n)

end

end A213769.P8428181680657761781

namespace A213769

/-- `A023607(n)+Δ[n*A001891(n)]` -/
def P8428181680657761781.Spec : Prop :=
  ∀ n, P8428181680657761781.a n = A213769 (n + 1)

end A213769

/-! ## A213769.P14808573181846994361

`2*A025083(2*n+1)-A025083(2*(n+1))`
-/

namespace A213769.P14808573181846994361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025083 (2 * n + 1) - A025083 (2 * (n + 1))

end

end A213769.P14808573181846994361

namespace A213769

/-- `2*A025083(2*n+1)-A025083(2*(n+1))` -/
def P14808573181846994361.Spec : Prop :=
  ∀ n, P14808573181846994361.a n = A213769 (n + 1)

end A213769

/-! ## A213769.P3581371210170013623

`Δ[A001924(n)*A004273(n)]`
-/

namespace A213769.P3581371210170013623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 n * A004273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213769.P3581371210170013623

namespace A213769

/-- `Δ[A001924(n)*A004273(n)]` -/
def P3581371210170013623.Spec : Prop :=
  ∀ n, P3581371210170013623.a n = A213769 (n + 1)

end A213769

/-! ## A213769.P9114075292800040232

`A213768((n+1)²+n²)`
-/

namespace A213769.P9114075292800040232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213768 ((n + 1) ^ 2 + n ^ 2)

end

end A213769.P9114075292800040232

namespace A213769

/-- `A213768((n+1)²+n²)` -/
def P9114075292800040232.Spec : Prop :=
  ∀ n, P9114075292800040232.a n = A213769 (n + 1)

end A213769

/-!
# A213770: Antidiagonal sums of the convolution array A213768.

The programs for A213770, the canonical program `A213770.P906070619957960189` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213770 has offset 1).

The definition of A213770 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213770.P17026395938075804303

`2*A000045(n+7)+A000032(n+5)-(n+1)*(2*(n+1)+11)-23`
-/

namespace A213770.P17026395938075804303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (n + 7) + A000032 (n + 5) - ((n + 1) * (2 * (n + 1) + 11) : ℤ) - 23

end

end A213770.P17026395938075804303

namespace A213770

/-- `2*A000045(n+7)+A000032(n+5)-(n+1)*(2*(n+1)+11)-23` -/
def P17026395938075804303.Spec : Prop :=
  ∀ n, P17026395938075804303.a n = A213770 (n + 1)

end A213770

/-! ## A213770.P906070619957960189

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=1, a(1)=7, a(2)=23, a(3)=58, a(4)=126`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213770

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P906070619957960189.Spec : Prop :=
  ∀ n, P906070619957960189.a n = A213770 (n + 1)

theorem P906070619957960189.correct : P906070619957960189.Spec := by
  intro n
  simp only [A213770, Nat.add_sub_cancel]

end A213770

/-! ## A213770.P5496856284209403043

`∑[∑[ogf((1+3x)/(1-2x+x^3))]]`
-/

namespace A213770.P5496856284209403043
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -2, 0, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213770.P5496856284209403043

namespace A213770

/-- `∑[∑[ogf((1+3x)/(1-2x+x^3))]]` -/
def P5496856284209403043.Spec : Prop :=
  ∀ n, P5496856284209403043.a n = A213770 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5496856284209403043.correct : P5496856284209403043.Spec := by
  sequence_tactic Tactics.keepers_merged [A213770] [A213770.P5496856284209403043.f2, A213770.P5496856284209403043.f1, A213770.P5496856284209403043.a, A213770.P906070619957960189.a] []

end A213770

/-! ## A213770.P10674342525209764874

`ogf((1+3x)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A213770.P10674342525209764874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -4, 5, -1, -2, 1] n

end

end A213770.P10674342525209764874

namespace A213770

/-- `ogf((1+3x)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P10674342525209764874.Spec : Prop :=
  ∀ n, P10674342525209764874.a n = A213770 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10674342525209764874.correct : P10674342525209764874.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A213770, Nat.add_sub_cancel, A213770.P10674342525209764874.a, A213770.P906070619957960189.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A213770

/-! ## A213770.P13036724019757614337

`∑[∑[∑[a(n-1)+a(n-2)]]]` with `a(0)=1, a(1)=4`
-/

namespace A213770.P13036724019757614337
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f3 =>
  f3 (n - 1) + f3 (n - 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213770.P13036724019757614337

namespace A213770

/-- `∑[∑[∑[a(n-1)+a(n-2)]]]` -/
def P13036724019757614337.Spec : Prop :=
  ∀ n, (P13036724019757614337.a n : ℤ) = A213770 (n + 1)

end A213770

/-! ## A213770.P11886996046628734549

`∑[∑[A053311(n)]]`
-/

namespace A213770.P11886996046628734549
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053311 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213770.P11886996046628734549

namespace A213770

/-- `∑[∑[A053311(n)]]` -/
def P11886996046628734549.Spec : Prop :=
  ∀ n, P11886996046628734549.a n = A213770 (n + 1)

end A213770

/-! ## A213770.P18103838432487529325

`∑[A192749(n+1)]`
-/

namespace A213770.P18103838432487529325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192749 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213770.P18103838432487529325

namespace A213770

/-- `∑[A192749(n+1)]` -/
def P18103838432487529325.Spec : Prop :=
  ∀ n, P18103838432487529325.a n = A213770 (n + 1)

end A213770

/-! ## A213770.P1173056681183309410

`∑[∑[∑[A000285(n)]]]`
-/

namespace A213770.P1173056681183309410
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213770.P1173056681183309410

namespace A213770

/-- `∑[∑[∑[A000285(n)]]]` -/
def P1173056681183309410.Spec : Prop :=
  ∀ n, P1173056681183309410.a n = A213770 (n + 1)

end A213770

/-! ## A213770.P8414202694557958076

`∑[∑[∑[A104449(n+1)]]]`
-/

namespace A213770.P8414202694557958076
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104449 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213770.P8414202694557958076

namespace A213770

/-- `∑[∑[∑[A104449(n+1)]]]` -/
def P8414202694557958076.Spec : Prop :=
  ∀ n, P8414202694557958076.a n = A213770 (n + 1)

end A213770

/-! ## A213770.P13230300226733305527

`∑[∑[A171516(n+1)-1]]`
-/

namespace A213770.P13230300226733305527
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171516 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213770.P13230300226733305527

namespace A213770

/-- `∑[∑[A171516(n+1)-1]]` -/
def P13230300226733305527.Spec : Prop :=
  ∀ n, P13230300226733305527.a n = A213770 (n + 1)

end A213770

/-! ## A213770.P14544946461185598073

`∑[∑[A030119(n+1)+n]]`
-/

namespace A213770.P14544946461185598073
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030119 (n + 1) + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213770.P14544946461185598073

namespace A213770

/-- `∑[∑[A030119(n+1)+n]]` -/
def P14544946461185598073.Spec : Prop :=
  ∀ n, P14544946461185598073.a n = A213770 (n + 1)

end A213770

/-! ## A213770.P8517232528214147824

`∑[A192951(n+2)-(n+2)]`
-/

namespace A213770.P8517232528214147824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192951 (n + 2) - (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213770.P8517232528214147824

namespace A213770

/-- `∑[A192951(n+2)-(n+2)]` -/
def P8517232528214147824.Spec : Prop :=
  ∀ n, P8517232528214147824.a n = A213770 (n + 1)

end A213770

/-! ## A213770.P3679227463979166264

`A213586(n+1)+A001924(n)`
-/

namespace A213770.P3679227463979166264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213586 (n + 1) + A001924 n

end

end A213770.P3679227463979166264

namespace A213770

/-- `A213586(n+1)+A001924(n)` -/
def P3679227463979166264.Spec : Prop :=
  ∀ n, P3679227463979166264.a n = A213770 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3679227463979166264.correct : P3679227463979166264.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213770] [A213770.P3679227463979166264.a, A213770.P906070619957960189.a] [A001924, A001924.P6748893244149044388.a, A213586, A213586.P14997366274090083992.a]

end A213770

/-! ## A213770.P9656534254767211506

`A027963(n+3)+A014162(n)`
-/

namespace A213770.P9656534254767211506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027963 (n + 3) + A014162 n

end

end A213770.P9656534254767211506

namespace A213770

/-- `A027963(n+3)+A014162(n)` -/
def P9656534254767211506.Spec : Prop :=
  ∀ n, P9656534254767211506.a n = A213770 (n + 1)

end A213770

/-! ## A213770.P13108739440581784761

`A053808(n)+2*A014162(n)`
-/

namespace A213770.P13108739440581784761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053808 n + 2 * A014162 n

end

end A213770.P13108739440581784761

namespace A213770

/-- `A053808(n)+2*A014162(n)` -/
def P13108739440581784761.Spec : Prop :=
  ∀ n, P13108739440581784761.a n = A213770 (n + 1)

end A213770

/-! ## A213770.P17897931133588498897

`A193008(n+1)-A192982(n+2)`
-/

namespace A213770.P17897931133588498897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193008 (n + 1) - A192982 (n + 2)

end

end A213770.P17897931133588498897

namespace A213770

/-- `A193008(n+1)-A192982(n+2)` -/
def P17897931133588498897.Spec : Prop :=
  ∀ n, P17897931133588498897.a n = A213770 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17897931133588498897.correct : P17897931133588498897.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213770] [A213770.P17897931133588498897.a, A213770.P906070619957960189.a] [A192982, A192982.P12608139304124315547.a, A193008, A193008.P5745610349608384695.a]

end A213770

/-! ## A213770.P8367815772219851759

`A213586(n+2)-A023537(n+2)`
-/

namespace A213770.P8367815772219851759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213586 (n + 2) - A023537 (n + 2)

end

end A213770.P8367815772219851759

namespace A213770

/-- `A213586(n+2)-A023537(n+2)` -/
def P8367815772219851759.Spec : Prop :=
  ∀ n, P8367815772219851759.a n = A213770 (n + 1)

end A213770

/-! ## A213770.P315404264624107203

`2*A027963(n+3)-A053808(n)`
-/

namespace A213770.P315404264624107203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A027963 (n + 3) - A053808 n

end

end A213770.P315404264624107203

namespace A213770

/-- `2*A027963(n+3)-A053808(n)` -/
def P315404264624107203.Spec : Prop :=
  ∀ n, P315404264624107203.a n = A213770 (n + 1)

end A213770

/-! ## A213770.P5567937403316000283

`∑[∑[A168193(n)+A000204(n+1)]]`
-/

namespace A213770.P5567937403316000283
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168193 n + A000204 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213770.P5567937403316000283

namespace A213770

/-- `∑[∑[A168193(n)+A000204(n+1)]]` -/
def P5567937403316000283.Spec : Prop :=
  ∀ n, P5567937403316000283.a n = A213770 (n + 1)

end A213770

/-! ## A213770.P4136723741436015057

`∑[∑[∑[A000032(n+1)+A000045(n)]]]`
-/

namespace A213770.P4136723741436015057
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) + A000045 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213770.P4136723741436015057

namespace A213770

/-- `∑[∑[∑[A000032(n+1)+A000045(n)]]]` -/
def P4136723741436015057.Spec : Prop :=
  ∀ n, P4136723741436015057.a n = A213770 (n + 1)

end A213770

/-!
# A213771: Rectangular array: (row n) = b**c, where b(h) = 3*h-2, c(h) = n-1+h, n>=1, h>=1, and ** = convolution.

The programs for A213771, the canonical program `A213771.P15097200566803793023` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213771 has offset 1).

The definition of A213771 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213771.P5835295939690865419

`A213821(1+n)-A049777(n+1)`
-/

namespace A213771.P5835295939690865419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213821 (1 + n) - A049777 (n + 1)

end

end A213771.P5835295939690865419

namespace A213771

/-- `A213821(1+n)-A049777(n+1)` -/
def P5835295939690865419.Spec : Prop :=
  ∀ n, P5835295939690865419.a n = A213771 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5835295939690865419.correct : P5835295939690865419.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213771] [A213771.P5835295939690865419.a, A213771.P15097200566803793023.a] [A049777, A049777.P4000231892958571332.a, A213500, A213500.P10415559373979276509.a, A213751, A213751.P16813503874429268793.a, A213821, A213821.P14526560658920758028.a, A000292, A000292.P18322089543142633594.a, A025581, A025581.P16112744757063613497.a, A062707, A062707.P16581809348093358218.a, A104633, A104633.P310418357099449208.a, A104634, A104634.P15724108096827104955.a]

end A213771

/-! ## A213771.P14170993203198598699

`A213828(n+1)-A213833(n+1)`
-/

namespace A213771.P14170993203198598699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213828 (n + 1) - A213833 (n + 1)

end

end A213771.P14170993203198598699

namespace A213771

/-- `A213828(n+1)-A213833(n+1)` -/
def P14170993203198598699.Spec : Prop :=
  ∀ n, P14170993203198598699.a n = A213771 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14170993203198598699.correct : P14170993203198598699.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213771] [A213771.P14170993203198598699.a, A213771.P15097200566803793023.a] [A213500, A213500.P10415559373979276509.a, A213751, A213751.P16813503874429268793.a, A213828, A213828.P3849809020802599352.a, A213833, A213833.P11720029780015950055.a, A000292, A000292.P18322089543142633594.a, A025581, A025581.P16112744757063613497.a, A062707, A062707.P16581809348093358218.a, A096037, A096037.P3181478143696326318.a, A104633, A104633.P310418357099449208.a, A104634, A104634.P15724108096827104955.a, A213822, A213822.P7065334176716146466.a, A213750, A213750.P11543633709042919296.a, A213752, A213752.P6712457032791748921.a, A213821, A213821.P14526560658920758028.a, A049777, A049777.P4000231892958571332.a, A055461, A055461.P13333228572909301680.a, A122432, A122432.P16515211422386222308.a]

end A213771

/-! ## A213771.P6399970240518220322

`(A213833(n+1)+A104572(n+1))/2`
-/

namespace A213771.P6399970240518220322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213833 (n + 1) + A104572 (n + 1) : ℚ) / 2

end

end A213771.P6399970240518220322

namespace A213771

/-- `(A213833(n+1)+A104572(n+1))/2` -/
def P6399970240518220322.Spec : Prop :=
  ∀ n, P6399970240518220322.a n = (A213771 (n + 1) : ℚ)

end A213771

/-! ## A213771.P15097200566803793023

`2*A213751(n+1)-A213500(n+1)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A213771

/-- `2*A213751(n+1)-A213500(n+1)` -/
def P15097200566803793023.Spec : Prop :=
  ∀ n, P15097200566803793023.a n = A213771 (n + 1)

theorem P15097200566803793023.correct : P15097200566803793023.Spec := by
  intro n
  simp only [A213771, Nat.add_sub_cancel]

end A213771

/-! ## A213771.P8929826743260446634

`2*A213833(n+1)-A213773(n+1)`
-/

namespace A213771.P8929826743260446634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213833 (n + 1) - A213773 (n + 1)

end

end A213771.P8929826743260446634

namespace A213771

/-- `2*A213833(n+1)-A213773(n+1)` -/
def P8929826743260446634.Spec : Prop :=
  ∀ n, P8929826743260446634.a n = A213771 (n + 1)

end A213771

/-! ## A213771.P11403005655903373582

`(A213828(n+1)+A104572(n+1))/3`
-/

namespace A213771.P11403005655903373582
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213828 (n + 1) + A104572 (n + 1) : ℚ) / 3

end

end A213771.P11403005655903373582

namespace A213771

/-- `(A213828(n+1)+A104572(n+1))/3` -/
def P11403005655903373582.Spec : Prop :=
  ∀ n, P11403005655903373582.a n = (A213771 (n + 1) : ℚ)

end A213771

/-! ## A213771.P1534420378729071463

`A062707(n)+A004736(n+1)*A049777(n+1)`
-/

namespace A213771.P1534420378729071463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062707 n + A004736 (n + 1) * A049777 (n + 1)

end

end A213771.P1534420378729071463

namespace A213771

/-- `A062707(n)+A004736(n+1)*A049777(n+1)` -/
def P1534420378729071463.Spec : Prop :=
  ∀ n, P1534420378729071463.a n = A213771 (n + 1)

end A213771

/-! ## A213771.P12234658278829755928

`A104633(n+1)+A025581(n)*A049777(n+1)`
-/

namespace A213771.P12234658278829755928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104633 (n + 1) + A025581 n * A049777 (n + 1)

end

end A213771.P12234658278829755928

namespace A213771

/-- `A104633(n+1)+A025581(n)*A049777(n+1)` -/
def P12234658278829755928.Spec : Prop :=
  ∀ n, P12234658278829755928.a n = A213771 (n + 1)

end A213771

/-! ## A213771.P1395235489965136993

`A049777(n+1)+A213836(n+1)-A213500(n+1)`
-/

namespace A213771.P1395235489965136993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049777 (n + 1) + (A213836 (n + 1) - A213500 (n + 1))

end

end A213771.P1395235489965136993

namespace A213771

/-- `A049777(n+1)+A213836(n+1)-A213500(n+1)` -/
def P1395235489965136993.Spec : Prop :=
  ∀ n, P1395235489965136993.a n = A213771 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1395235489965136993.correct : P1395235489965136993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213771] [A213771.P1395235489965136993.a, A213771.P15097200566803793023.a] [A049777, A049777.P4000231892958571332.a, A213500, A213500.P10415559373979276509.a, A213751, A213751.P16813503874429268793.a, A213836, A213836.P17768799626868477303.a, A000292, A000292.P18322089543142633594.a, A025581, A025581.P16112744757063613497.a, A062707, A062707.P16581809348093358218.a, A104633, A104633.P310418357099449208.a, A104634, A104634.P15724108096827104955.a]

end A213771

/-! ## A213771.P12321541112957726889

`A213761(n+1)+A213838(n+1)-A213841(n+1)`
-/

namespace A213771.P12321541112957726889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213761 (n + 1) + (A213838 (n + 1) - A213841 (n + 1))

end

end A213771.P12321541112957726889

namespace A213771

/-- `A213761(n+1)+A213838(n+1)-A213841(n+1)` -/
def P12321541112957726889.Spec : Prop :=
  ∀ n, P12321541112957726889.a n = A213771 (n + 1)

end A213771

/-! ## A213771.P12157048906141641055

`2*A213849(A185868(n+1))-A213500(n+1)`
-/

namespace A213771.P12157048906141641055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213849 (A185868 (n + 1)).toNat - A213500 (n + 1)

end

end A213771.P12157048906141641055

namespace A213771

/-- `2*A213849(A185868(n+1))-A213500(n+1)` -/
def P12157048906141641055.Spec : Prop :=
  ∀ n, P12157048906141641055.a n = A213771 (n + 1)

end A213771

/-! ## A213771.P13011665475062451255

`A213500(n+1)+A005843(A213500(n+1)-A049777(n+1))`
-/

namespace A213771.P13011665475062451255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213500 (n + 1) + A005843 (A213500 (n + 1) - A049777 (n + 1)).toNat

end

end A213771.P13011665475062451255

namespace A213771

/-- `A213500(n+1)+A005843(A213500(n+1)-A049777(n+1))` -/
def P13011665475062451255.Spec : Prop :=
  ∀ n, P13011665475062451255.a n = A213771 (n + 1)

end A213771

/-! ## A213771.P600009865207327114

`A008486(A213500(n+1))-2*A049777(n+1)`
-/

namespace A213771.P600009865207327114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A213500 (n + 1)).toNat - 2 * A049777 (n + 1)

end

end A213771.P600009865207327114

namespace A213771

/-- `A008486(A213500(n+1))-2*A049777(n+1)` -/
def P600009865207327114.Spec : Prop :=
  ∀ n, P600009865207327114.a n = A213771 (n + 1)

end A213771

/-! ## A213771.P12451390759421195459

`A213751(n+1)+A029578(A213751(n+1)-A049777(n+1))`
-/

namespace A213771.P12451390759421195459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213751 (n + 1) + A029578 (A213751 (n + 1) - A049777 (n + 1)).toNat

end

end A213771.P12451390759421195459

namespace A213771

/-- `A213751(n+1)+A029578(A213751(n+1)-A049777(n+1))` -/
def P12451390759421195459.Spec : Prop :=
  ∀ n, P12451390759421195459.a n = A213771 (n + 1)

end A213771

/-! ## A213771.P5215464096464348076

`A104572(n+1)+A004525(A213833(n+1)-A104572(n+1))`
-/

namespace A213771.P5215464096464348076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104572 (n + 1) + A004525 (A213833 (n + 1) - A104572 (n + 1)).toNat

end

end A213771.P5215464096464348076

namespace A213771

/-- `A104572(n+1)+A004525(A213833(n+1)-A104572(n+1))` -/
def P5215464096464348076.Spec : Prop :=
  ∀ n, P5215464096464348076.a n = A213771 (n + 1)

end A213771

/-! ## A213771.P12014820542896728347

`A104572(n+1)+A029578(A213833(n+1)-A104572(n+1))`
-/

namespace A213771.P12014820542896728347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104572 (n + 1) + A029578 (A213833 (n + 1) - A104572 (n + 1)).toNat

end

end A213771.P12014820542896728347

namespace A213771

/-- `A104572(n+1)+A029578(A213833(n+1)-A104572(n+1))` -/
def P12014820542896728347.Spec : Prop :=
  ∀ n, P12014820542896728347.a n = A213771 (n + 1)

end A213771

/-! ## A213771.P17469726527610619841

`A004525(A213833(n+1)+A104572(n+1))`
-/

namespace A213771.P17469726527610619841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A213833 (n + 1) + A104572 (n + 1)).toNat

end

end A213771.P17469726527610619841

namespace A213771

/-- `A004525(A213833(n+1)+A104572(n+1))` -/
def P17469726527610619841.Spec : Prop :=
  ∀ n, P17469726527610619841.a n = A213771 (n + 1)

end A213771

/-! ## A213771.P18298099684010225503

`A029578(A213833(n+1)+A104572(n+1))`
-/

namespace A213771.P18298099684010225503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (A213833 (n + 1) + A104572 (n + 1)).toNat

end

end A213771.P18298099684010225503

namespace A213771

/-- `A029578(A213833(n+1)+A104572(n+1))` -/
def P18298099684010225503.Spec : Prop :=
  ∀ n, P18298099684010225503.a n = A213771 (n + 1)

end A213771

/-! ## A213771.P15241525278607188056

`A110654(A213833(n+1)+A104572(n+1))`
-/

namespace A213771.P15241525278607188056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A213833 (n + 1) + A104572 (n + 1)).toNat

end

end A213771.P15241525278607188056

namespace A213771

/-- `A110654(A213833(n+1)+A104572(n+1))` -/
def P15241525278607188056.Spec : Prop :=
  ∀ n, P15241525278607188056.a n = A213771 (n + 1)

end A213771

/-! ## A213771.P15429587992814266696

`A002264(A213828(n+1)+A104572(n+1))`
-/

namespace A213771.P15429587992814266696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A213828 (n + 1) + A104572 (n + 1)).toNat

end

end A213771.P15429587992814266696

namespace A213771

/-- `A002264(A213828(n+1)+A104572(n+1))` -/
def P15429587992814266696.Spec : Prop :=
  ∀ n, P15429587992814266696.a n = A213771 (n + 1)

end A213771

/-!
# A213772: Principal diagonal of the convolution array A213771.

The programs for A213772, the canonical program `A213772.P5510246262199692766` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213772 has offset 1).

The definition of A213772 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213772.P17409462165046787476

`ogf((1+7x+4x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A213772.P17409462165046787476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7, 4] [1, -4, 6, -4, 1] n

end

end A213772.P17409462165046787476

namespace A213772

/-- `ogf((1+7x+4x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P17409462165046787476.Spec : Prop :=
  ∀ n, P17409462165046787476.a n = A213772 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17409462165046787476.correct : P17409462165046787476.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A213772, Nat.add_sub_cancel, A213772.P17409462165046787476.a, A213772.P5510246262199692766.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A213772

/-! ## A213772.P3955334816194812995

`(4*(n+1)²-3*(n+1)+1)*(n+1)/2`
-/

namespace A213772.P3955334816194812995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((4 * (n + 1) ^ 2 : ℤ) - (3 * (n + 1) : ℤ) + 1) * (n + 1 : ℤ) : ℚ) / 2

end

end A213772.P3955334816194812995

namespace A213772

/-- `(4*(n+1)²-3*(n+1)+1)*(n+1)/2` -/
def P3955334816194812995.Spec : Prop :=
  ∀ n, P3955334816194812995.a n = (A213772 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P3955334816194812995.correct : P3955334816194812995.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A213772, Nat.add_sub_cancel, A213772.P3955334816194812995.a, A213772.P5510246262199692766.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A213772, Nat.add_sub_cancel, A213772.P3955334816194812995.a, A213772.P5510246262199692766.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A213772

/-! ## A213772.P5510246262199692766

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=11, a(2)=42, a(3)=106`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213772

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P5510246262199692766.Spec : Prop :=
  ∀ n, P5510246262199692766.a n = A213772 (n + 1)

theorem P5510246262199692766.correct : P5510246262199692766.Spec := by
  intro n
  simp only [A213772, Nat.add_sub_cancel]

end A213772

/-! ## A213772.P14718100507705445868

`(n+1)*A002411(n+1)-n*A002411(n)`
-/

namespace A213772.P14718100507705445868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A002411 (n + 1) - (n : ℤ) * A002411 n

end

end A213772.P14718100507705445868

namespace A213772

/-- `(n+1)*A002411(n+1)-n*A002411(n)` -/
def P14718100507705445868.Spec : Prop :=
  ∀ n, P14718100507705445868.a n = A213772 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14718100507705445868.correct : P14718100507705445868.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213772] [A213772.P14718100507705445868.a, A213772.P5510246262199692766.a] [A002411, A002411.P3000284336972342338.a]

end A213772

/-! ## A213772.P9369168143773052657

`Δ[n²*∑[gcd(n, n)]]`
-/

namespace A213772.P9369168143773052657
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A213772.P9369168143773052657

namespace A213772

/-- `Δ[n²*∑[gcd(n, n)]]` -/
def P9369168143773052657.Spec : Prop :=
  ∀ n, P9369168143773052657.a n = A213772 (n + 1)

end A213772

/-! ## A213772.P17982272975861669516

`Δ[n²*∑[lcm(n, n)]]`
-/

namespace A213772.P17982272975861669516
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A213772.P17982272975861669516

namespace A213772

/-- `Δ[n²*∑[lcm(n, n)]]` -/
def P17982272975861669516.Spec : Prop :=
  ∀ n, P17982272975861669516.a n = A213772 (n + 1)

end A213772

/-! ## A213772.P5529049067623497459

`Δ[n²*∑[or(n, n)]]`
-/

namespace A213772.P5529049067623497459
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A213772.P5529049067623497459

namespace A213772

/-- `Δ[n²*∑[or(n, n)]]` -/
def P5529049067623497459.Spec : Prop :=
  ∀ n, P5529049067623497459.a n = A213772 (n + 1)

end A213772

/-! ## A213772.P12026596468931353399

`Δ[C(1+n, 2)*n²]`
-/

namespace A213772.P12026596468931353399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + n) 2 * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A213772.P12026596468931353399

namespace A213772

/-- `Δ[C(1+n, 2)*n²]` -/
def P12026596468931353399.Spec : Prop :=
  ∀ n, P12026596468931353399.a n = A213772 (n + 1)

end A213772

/-! ## A213772.P2304313472325269960

`∑[∑[a(n-1)+12]]` with `a(0)=1, a(1)=9`
-/

namespace A213772.P2304313472325269960
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 9] fun n f2 =>
  f2 (n - 1) + 12

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213772.P2304313472325269960

namespace A213772

/-- `∑[∑[a(n-1)+12]]` -/
def P2304313472325269960.Spec : Prop :=
  ∀ n, (P2304313472325269960.a n : ℤ) = A213772 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2304313472325269960.correct : P2304313472325269960.Spec := by
  sequence_tactic Tactics.keepers_merged [A213772] [A213772.P2304313472325269960.f2, A213772.P2304313472325269960.f1, A213772.P2304313472325269960.a, A213772.P5510246262199692766.a] []

end A213772

/-! ## A213772.P8593801942408596702

`Δ[lcm(n+1, n^3)]/2`
-/

namespace A213772.P8593801942408596702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 1) (n ^ 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / 2

end

end A213772.P8593801942408596702

namespace A213772

/-- `Δ[lcm(n+1, n^3)]/2` -/
def P8593801942408596702.Spec : Prop :=
  ∀ n, P8593801942408596702.a n = (A213772 (n + 1) : ℚ)

end A213772

/-! ## A213772.P4311899855297721712

`Δ[(n²-C(n, 2))*n²]`
-/

namespace A213772.P4311899855297721712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ)) * (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213772.P4311899855297721712

namespace A213772

/-- `Δ[(n²-C(n, 2))*n²]` -/
def P4311899855297721712.Spec : Prop :=
  ∀ n, P4311899855297721712.a n = A213772 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4311899855297721712.correct : P4311899855297721712.Spec := by
  sequence_tactic Tactics.keepers_merged [A213772] [A213772.P4311899855297721712.f1, A213772.P4311899855297721712.a, A213772.P5510246262199692766.a] []

end A213772

/-! ## A213772.P10998300123913020864

`∑[Δ[n*C(2*n, 2)]-n]`
-/

namespace A213772.P10998300123913020864
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.choose (2 * n) 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213772.P10998300123913020864

namespace A213772

/-- `∑[Δ[n*C(2*n, 2)]-n]` -/
def P10998300123913020864.Spec : Prop :=
  ∀ n, P10998300123913020864.a n = A213772 (n + 1)

end A213772

/-! ## A213772.P11296357439426665773

`lcm((n+1)², Δ[n²])-∑[n]`
-/

namespace A213772.P11296357439426665773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm ((n + 1) ^ 2 : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A213772.P11296357439426665773

namespace A213772

/-- `lcm((n+1)², Δ[n²])-∑[n]` -/
def P11296357439426665773.Spec : Prop :=
  ∀ n, P11296357439426665773.a n = A213772 (n + 1)

end A213772

/-! ## A213772.P11182470843107501433

`∑[3*C(2*n+1, 2)+1]`
-/

namespace A213772.P11182470843107501433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.choose (2 * n + 1) 2 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213772.P11182470843107501433

namespace A213772

/-- `∑[3*C(2*n+1, 2)+1]` -/
def P11182470843107501433.Spec : Prop :=
  ∀ n, (P11182470843107501433.a n : ℤ) = A213772 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P11182470843107501433.correct : P11182470843107501433.Spec := by
  sequence_tactic Tactics.offset_window_closers [A213772] [A213772.P11182470843107501433.f1, A213772.P11182470843107501433.a, A213772.P5510246262199692766.a] []

end A213772

/-! ## A213772.P13442812302857857509

`∑[4-3*∑[a(n-1)-4]]` with `a(0)=1`
-/

namespace A213772.P13442812302857857509
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) - 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - 3 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213772.P13442812302857857509

namespace A213772

/-- `∑[4-3*∑[a(n-1)-4]]` -/
def P13442812302857857509.Spec : Prop :=
  ∀ n, P13442812302857857509.a n = A213772 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13442812302857857509.correct : P13442812302857857509.Spec := by
  sequence_tactic Tactics.keepers_merged [A213772] [A213772.P13442812302857857509.f2, A213772.P13442812302857857509.f1, A213772.P13442812302857857509.a, A213772.P5510246262199692766.a] []

end A213772

/-! ## A213772.P9161697762115741758

`C(n+2, 2)+2*n*(n+1)²`
-/

namespace A213772.P9161697762115741758
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 2 + 2 * n * (n + 1) ^ 2

end

end A213772.P9161697762115741758

namespace A213772

/-- `C(n+2, 2)+2*n*(n+1)²` -/
def P9161697762115741758.Spec : Prop :=
  ∀ n, (P9161697762115741758.a n : ℤ) = A213772 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9161697762115741758.correct : P9161697762115741758.Spec := by
  sequence_tactic Tactics.keepers_merged [A213772] [A213772.P9161697762115741758.a, A213772.P5510246262199692766.a] []

end A213772

/-! ## A213772.P16379114484283096916

`∑[n+1]+2*n*record[(n-1)²]`
-/

namespace A213772.P16379114484283096916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (2 * n : ℤ) * f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

end

end A213772.P16379114484283096916

namespace A213772

/-- `∑[n+1]+2*n*record[(n-1)²]` -/
def P16379114484283096916.Spec : Prop :=
  ∀ n, P16379114484283096916.a n = A213772 (n + 1)

end A213772

/-! ## A213772.P4983536986283686113

`(n+1)*(2*n+1)*(n+1)-C(n+1, 2)`
-/

namespace A213772.P4983536986283686113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) * ((2 * n + 1) * (n + 1)) : ℤ) - (Nat.choose (n + 1) 2 : ℤ)

end

end A213772.P4983536986283686113

namespace A213772

/-- `(n+1)*(2*n+1)*(n+1)-C(n+1, 2)` -/
def P4983536986283686113.Spec : Prop :=
  ∀ n, P4983536986283686113.a n = A213772 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4983536986283686113.correct : P4983536986283686113.Spec := by
  sequence_tactic Tactics.keepers_merged [A213772] [A213772.P4983536986283686113.a, A213772.P5510246262199692766.a] []

end A213772

/-! ## A213772.P16988045707732985484

`∑[n+1]+and(2*n+1, 2*n)*(n+1)²`
-/

namespace A213772.P16988045707732985484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.land (2 * n + 1) (2 * n) * (n + 1) ^ 2

end

end A213772.P16988045707732985484

namespace A213772

/-- `∑[n+1]+and(2*n+1, 2*n)*(n+1)²` -/
def P16988045707732985484.Spec : Prop :=
  ∀ n, (P16988045707732985484.a n : ℤ) = A213772 (n + 1)

end A213772

/-! ## A213772.P18251568235983589150

`(2*n+1)*(n+1)+a(n-1)+(2*n)²` with `a(0)=1`
-/

namespace A213772.P18251568235983589150
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (2 * n + 1) * (n + 1) + (a (n - 1) + (2 * n) ^ 2)

end

end A213772.P18251568235983589150

namespace A213772

/-- `(2*n+1)*(n+1)+a(n-1)+(2*n)²` -/
def P18251568235983589150.Spec : Prop :=
  ∀ n, (P18251568235983589150.a n : ℤ) = A213772 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P18251568235983589150.correct : P18251568235983589150.Spec := by
  sequence_tactic Tactics.keepers_merged [A213772] [A213772.P18251568235983589150.a, A213772.P5510246262199692766.a] []

end A213772

/-!
# A213773: Rectangular array: (row n) = b**c, where b(h) = 3*h-2, c(h) = 3*n-5+3*h, n>=1, h>=1, and ** = convolution.

The programs for A213773, the canonical program `A213773.P14128083895189047829` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213773 has offset 1).

The definition of A213773 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213773.P14128083895189047829

`A213825(1+n)-A095871(n+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A213773

/-- `A213825(1+n)-A095871(n+1)` -/
def P14128083895189047829.Spec : Prop :=
  ∀ n, P14128083895189047829.a n = A213773 (n + 1)

theorem P14128083895189047829.correct : P14128083895189047829.Spec := by
  intro n
  simp only [A213773, Nat.add_sub_cancel]

end A213773

/-! ## A213773.P7176316613442000146

`A213828(1+n)-A104572(n+1)`
-/

namespace A213773.P7176316613442000146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213828 (1 + n) - A104572 (n + 1)

end

end A213773.P7176316613442000146

namespace A213773

/-- `A213828(1+n)-A104572(n+1)` -/
def P7176316613442000146.Spec : Prop :=
  ∀ n, P7176316613442000146.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P10576460015932689401

`2*A213831(n+1)-A213761(n+1)`
-/

namespace A213773.P10576460015932689401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213831 (n + 1) - A213761 (n + 1)

end

end A213773.P10576460015932689401

namespace A213773

/-- `2*A213831(n+1)-A213761(n+1)` -/
def P10576460015932689401.Spec : Prop :=
  ∀ n, P10576460015932689401.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P5181589677520946555

`2*A213833(n+1)-A213771(n+1)`
-/

namespace A213773.P5181589677520946555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213833 (n + 1) - A213771 (n + 1)

end

end A213773.P5181589677520946555

namespace A213773

/-- `2*A213833(n+1)-A213771(n+1)` -/
def P5181589677520946555.Spec : Prop :=
  ∀ n, P5181589677520946555.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P1171392431102487872

`A213828(n+1)-A001318(A099375(n))`
-/

namespace A213773.P1171392431102487872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213828 (n + 1) - A001318 (A099375 n).toNat

end

end A213773.P1171392431102487872

namespace A213773

/-- `A213828(n+1)-A001318(A099375(n))` -/
def P1171392431102487872.Spec : Prop :=
  ∀ n, P1171392431102487872.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P15715210912887603633

`A213828(n+1)-A000326(A004736(n+1))`
-/

namespace A213773.P15715210912887603633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213828 (n + 1) - A000326 (A004736 (n + 1)).toNat

end

end A213773.P15715210912887603633

namespace A213773

/-- `A213828(n+1)-A000326(A004736(n+1))` -/
def P15715210912887603633.Spec : Prop :=
  ∀ n, P15715210912887603633.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P14841269163495478326

`A213500(n+1)+A213838(n+1)-A055461(n+1)`
-/

namespace A213773.P14841269163495478326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213500 (n + 1) + (A213838 (n + 1) - A055461 (n + 1))

end

end A213773.P14841269163495478326

namespace A213773

/-- `A213500(n+1)+A213838(n+1)-A055461(n+1)` -/
def P14841269163495478326.Spec : Prop :=
  ∀ n, P14841269163495478326.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P2270093560595062146

`A213771(n+1)+A005843(A213771(n+1)-A104572(n+1))`
-/

namespace A213773.P2270093560595062146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213771 (n + 1) + A005843 (A213771 (n + 1) - A104572 (n + 1)).toNat

end

end A213773.P2270093560595062146

namespace A213773

/-- `A213771(n+1)+A005843(A213771(n+1)-A104572(n+1))` -/
def P2270093560595062146.Spec : Prop :=
  ∀ n, P2270093560595062146.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P7277840439047916076

`A008486(A213771(n+1))-2*A104572(n+1)`
-/

namespace A213773.P7277840439047916076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A213771 (n + 1)).toNat - 2 * A104572 (n + 1)

end

end A213773.P7277840439047916076

namespace A213773

/-- `A008486(A213771(n+1))-2*A104572(n+1)` -/
def P7277840439047916076.Spec : Prop :=
  ∀ n, P7277840439047916076.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P6368732801299100127

`2*A213828(n+1)-A008486(A213771(n+1))`
-/

namespace A213773.P6368732801299100127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213828 (n + 1) - A008486 (A213771 (n + 1)).toNat

end

end A213773.P6368732801299100127

namespace A213773

/-- `2*A213828(n+1)-A008486(A213771(n+1))` -/
def P6368732801299100127.Spec : Prop :=
  ∀ n, P6368732801299100127.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P15589102866687287134

`A008486(A213771(n+1))-A005843(A104572(n+1))`
-/

namespace A213773.P15589102866687287134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A213771 (n + 1)).toNat - A005843 (A104572 (n + 1)).toNat

end

end A213773.P15589102866687287134

namespace A213773

/-- `A008486(A213771(n+1))-A005843(A104572(n+1))` -/
def P15589102866687287134.Spec : Prop :=
  ∀ n, P15589102866687287134.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P6391953326974305127

`A213833(n+1)+A004525(A213833(n+1)-A104572(n+1))`
-/

namespace A213773.P6391953326974305127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213833 (n + 1) + A004525 (A213833 (n + 1) - A104572 (n + 1)).toNat

end

end A213773.P6391953326974305127

namespace A213773

/-- `A213833(n+1)+A004525(A213833(n+1)-A104572(n+1))` -/
def P6391953326974305127.Spec : Prop :=
  ∀ n, P6391953326974305127.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P16222123719930943952

`A213833(n+1)+A029578(A213833(n+1)-A104572(n+1))`
-/

namespace A213773.P16222123719930943952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213833 (n + 1) + A029578 (A213833 (n + 1) - A104572 (n + 1)).toNat

end

end A213773.P16222123719930943952

namespace A213773

/-- `A213833(n+1)+A029578(A213833(n+1)-A104572(n+1))` -/
def P16222123719930943952.Spec : Prop :=
  ∀ n, P16222123719930943952.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P3382408340855912671

`A213833(n+1)+A110654(A213833(n+1)-A104572(n+1))`
-/

namespace A213773.P3382408340855912671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213833 (n + 1) + A110654 (A213833 (n + 1) - A104572 (n + 1)).toNat

end

end A213773.P3382408340855912671

namespace A213773

/-- `A213833(n+1)+A110654(A213833(n+1)-A104572(n+1))` -/
def P3382408340855912671.Spec : Prop :=
  ∀ n, P3382408340855912671.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P12350472666851946050

`A005843(A213833(n+1))-A213771(n+1)`
-/

namespace A213773.P12350472666851946050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A213833 (n + 1)).toNat - A213771 (n + 1)

end

end A213773.P12350472666851946050

namespace A213773

/-- `A005843(A213833(n+1))-A213771(n+1)` -/
def P12350472666851946050.Spec : Prop :=
  ∀ n, P12350472666851946050.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P5259960375276594412

`A008486(A213833(n+1))-A213828(n+1)`
-/

namespace A213773.P5259960375276594412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A213833 (n + 1)).toNat - A213828 (n + 1)

end

end A213773.P5259960375276594412

namespace A213773

/-- `A008486(A213833(n+1))-A213828(n+1)` -/
def P5259960375276594412.Spec : Prop :=
  ∀ n, P5259960375276594412.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P8709544053233293096

`A005843(A213828(n+1)-A213771(n+1))-A213771(n+1)`
-/

namespace A213773.P8709544053233293096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A213828 (n + 1) - A213771 (n + 1)).toNat - A213771 (n + 1)

end

end A213773.P8709544053233293096

namespace A213773

/-- `A005843(A213828(n+1)-A213771(n+1))-A213771(n+1)` -/
def P8709544053233293096.Spec : Prop :=
  ∀ n, P8709544053233293096.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P10349133896598820550

`A008486(A213828(n+1)-A213771(n+1))-A213828(n+1)`
-/

namespace A213773.P10349133896598820550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A213828 (n + 1) - A213771 (n + 1)).toNat - A213828 (n + 1)

end

end A213773.P10349133896598820550

namespace A213773

/-- `A008486(A213828(n+1)-A213771(n+1))-A213828(n+1)` -/
def P10349133896598820550.Spec : Prop :=
  ∀ n, P10349133896598820550.a n = A213773 (n + 1)

end A213773

/-! ## A213773.P516332233679587721

`A005843(A213828(n+1))-A008486(A213771(n+1))`
-/

namespace A213773.P516332233679587721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A213828 (n + 1)).toNat - A008486 (A213771 (n + 1)).toNat

end

end A213773.P516332233679587721

namespace A213773

/-- `A005843(A213828(n+1))-A008486(A213771(n+1))` -/
def P516332233679587721.Spec : Prop :=
  ∀ n, P516332233679587721.a n = A213773 (n + 1)

end A213773

/-!
# A213774: Rectangular array: (row n) = b**c, where b(h) = F(h+1), c(h) = 2*n-3+2*h, F=A000045 (Fibonacci numbers), n>=1, h>=1, and ** = convolution.

The programs for A213774, the canonical program `A213774.P653417461158321534` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213774 has offset 1).

The definition of A213774 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9860 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213774.P653417461158321534

`A213768(A014132(n+1))-A005408(A002024(n+1))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A213774

/-- `A213768(A014132(n+1))-A005408(A002024(n+1))` -/
def P653417461158321534.Spec : Prop :=
  ∀ n, P653417461158321534.a n = A213774 (n + 1)

theorem P653417461158321534.correct : P653417461158321534.Spec := by
  intro n
  simp only [A213774, Nat.add_sub_cancel]

end A213774

/-!
# A213775: Principal diagonal of the convolution array A213774.

The programs for A213775, the canonical program `A213775.P4854575633129812363` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213775 has offset 1).

The definition of A213775 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213775.P4854575633129812363

`4*a(n-1)-4*a(n-2)-2*a(n-3)+4*a(n-4)-a(n-6)` with `a(0)=1, a(1)=11, a(2)=38, a(3)=97, a(4)=213, a(5)=432`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213775

/-- `4*a(n-1)-4*a(n-2)-2*a(n-3)+4*a(n-4)-a(n-6)` -/
def P4854575633129812363.Spec : Prop :=
  ∀ n, P4854575633129812363.a n = A213775 (n + 1)

theorem P4854575633129812363.correct : P4854575633129812363.Spec := by
  intro n
  simp only [A213775, Nat.add_sub_cancel]

end A213775

/-! ## A213775.P7459363796158394207

`A024592(Δ[n²])`
-/

namespace A213775.P7459363796158394207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024592 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A213775.P7459363796158394207

namespace A213775

/-- `A024592(Δ[n²])` -/
def P7459363796158394207.Spec : Prop :=
  ∀ n, P7459363796158394207.a n = A213775 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7459363796158394207.correct : P7459363796158394207.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213775] [A213775.P7459363796158394207.f1, A213775.P7459363796158394207.a, A213775.P4854575633129812363.a] [A024592, A024592.P6313459646404435553.a]

end A213775

/-! ## A213775.P17514521084165787899

`2*A025106(2*n+1)-A025106(2*(n+1))`
-/

namespace A213775.P17514521084165787899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025106 (2 * n + 1) - A025106 (2 * (n + 1))

end

end A213775.P17514521084165787899

namespace A213775

/-- `2*A025106(2*n+1)-A025106(2*(n+1))` -/
def P17514521084165787899.Spec : Prop :=
  ∀ n, P17514521084165787899.a n = A213775 (n + 1)

end A213775

/-! ## A213775.P10086615056594871031

`Δ[A001891(n)*A004273(n)]`
-/

namespace A213775.P10086615056594871031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 n * A004273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213775.P10086615056594871031

namespace A213775

/-- `Δ[A001891(n)*A004273(n)]` -/
def P10086615056594871031.Spec : Prop :=
  ∀ n, P10086615056594871031.a n = A213775 (n + 1)

end A213775

/-! ## A213775.P5520390890830088001

`Δ[A001891(n)*A060747(n)]`
-/

namespace A213775.P5520390890830088001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 n * A060747 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213775.P5520390890830088001

namespace A213775

/-- `Δ[A001891(n)*A060747(n)]` -/
def P5520390890830088001.Spec : Prop :=
  ∀ n, P5520390890830088001.a n = A213775 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5520390890830088001.correct : P5520390890830088001.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213775] [A213775.P5520390890830088001.f1, A213775.P5520390890830088001.a, A213775.P4854575633129812363.a] [A001891, A001891.P1203612219658713837.a, A060747, A060747.P16920431360270313306.a]

end A213775

/-! ## A213775.P3422580937382203822

`Δ[A001891(n)*A014681(2*n)]`
-/

namespace A213775.P3422580937382203822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 n * A014681 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213775.P3422580937382203822

namespace A213775

/-- `Δ[A001891(n)*A014681(2*n)]` -/
def P3422580937382203822.Spec : Prop :=
  ∀ n, P3422580937382203822.a n = A213775 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3422580937382203822.correct : P3422580937382203822.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213775] [A213775.P3422580937382203822.f1, A213775.P3422580937382203822.a, A213775.P4854575633129812363.a] [A001891, A001891.P1203612219658713837.a, A014681, A014681.P5993139036264792398.a]

end A213775

/-! ## A213775.P12171517792837232086

`Δ[(A008486(n)-(n+1))*A001891(n)]`
-/

namespace A213775.P12171517792837232086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008486 n - (n + 1 : ℤ)) * A001891 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213775.P12171517792837232086

namespace A213775

/-- `Δ[(A008486(n)-(n+1))*A001891(n)]` -/
def P12171517792837232086.Spec : Prop :=
  ∀ n, P12171517792837232086.a n = A213775 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12171517792837232086.correct : P12171517792837232086.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213775] [A213775.P12171517792837232086.f1, A213775.P12171517792837232086.a, A213775.P4854575633129812363.a] [A001891, A001891.P1203612219658713837.a, A008486, A008486.P11623131867527198563.a]

end A213775

/-! ## A213775.P16530628456058483964

`Δ[(A192960(n)-A000045(n+2))*A004273(n)]`
-/

namespace A213775.P16530628456058483964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A192960 n - A000045 (n + 2)) * A004273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213775.P16530628456058483964

namespace A213775

/-- `Δ[(A192960(n)-A000045(n+2))*A004273(n)]` -/
def P16530628456058483964.Spec : Prop :=
  ∀ n, P16530628456058483964.a n = A213775 (n + 1)

end A213775

/-! ## A213775.P2334335095986350541

`Δ[A001891(n)*A103450(A000124(n))]`
-/

namespace A213775.P2334335095986350541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 n * A103450 (A000124 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213775.P2334335095986350541

namespace A213775

/-- `Δ[A001891(n)*A103450(A000124(n))]` -/
def P2334335095986350541.Spec : Prop :=
  ∀ n, P2334335095986350541.a n = A213775 (n + 1)

end A213775

/-! ## A213775.P3926014188229921490

`A213774((n+1)²+n²)`
-/

namespace A213775.P3926014188229921490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213774 ((n + 1) ^ 2 + n ^ 2)

end

end A213775.P3926014188229921490

namespace A213775

/-- `A213774((n+1)²+n²)` -/
def P3926014188229921490.Spec : Prop :=
  ∀ n, P3926014188229921490.a n = A213775 (n + 1)

end A213775

/-!
# A213776: Antidiagonal sums of the convolution array A213774.

The programs for A213776, the canonical program `A213776.P14892860163344575269` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213776 has offset 1).

The definition of A213776 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213776.P3709223726838193066

`6*A000045(n+7)-A000032(n+6)-2*(n+1)*(2*(n+1)+9)-37`
-/

namespace A213776.P3709223726838193066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A000045 (n + 7) - A000032 (n + 6) - (2 * (n + 1) * (2 * (n + 1) + 9) : ℤ) - 37

end

end A213776.P3709223726838193066

namespace A213776

/-- `6*A000045(n+7)-A000032(n+6)-2*(n+1)*(2*(n+1)+9)-37` -/
def P3709223726838193066.Spec : Prop :=
  ∀ n, P3709223726838193066.a n = A213776 (n + 1)

end A213776

/-! ## A213776.P14892860163344575269

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=1, a(1)=8, a(2)=30, a(3)=81, a(4)=184`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213776

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P14892860163344575269.Spec : Prop :=
  ∀ n, P14892860163344575269.a n = A213776 (n + 1)

theorem P14892860163344575269.correct : P14892860163344575269.Spec := by
  intro n
  simp only [A213776, Nat.add_sub_cancel]

end A213776

/-! ## A213776.P10007606106841557110

`∑[∑[a(n-1)+a(n-2)+8]]` with `a(0)=1, a(1)=6`
-/

namespace A213776.P10007606106841557110
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n f2 =>
  f2 (n - 1) + (f2 (n - 2) + 8)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213776.P10007606106841557110

namespace A213776

/-- `∑[∑[a(n-1)+a(n-2)+8]]` -/
def P10007606106841557110.Spec : Prop :=
  ∀ n, (P10007606106841557110.a n : ℤ) = A213776 (n + 1)

end A213776

/-! ## A213776.P3055077176207928943

`∑[∑[A000285(n+3)-8]]`
-/

namespace A213776.P3055077176207928943
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 (n + 3) - 8

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213776.P3055077176207928943

namespace A213776

/-- `∑[∑[A000285(n+3)-8]]` -/
def P3055077176207928943.Spec : Prop :=
  ∀ n, P3055077176207928943.a n = A213776 (n + 1)

end A213776

/-! ## A213776.P10581856431557328523

`∑[∑[A023552(n+1)-2+n]]`
-/

namespace A213776.P10581856431557328523
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023552 (n + 1) - 2 + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213776.P10581856431557328523

namespace A213776

/-- `∑[∑[A023552(n+1)-2+n]]` -/
def P10581856431557328523.Spec : Prop :=
  ∀ n, P10581856431557328523.a n = A213776 (n + 1)

end A213776

/-! ## A213776.P12926264104863170396

`∑[∑[∑[A022308(n+1)+1]-3]]`
-/

namespace A213776.P12926264104863170396
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022308 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j - 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213776.P12926264104863170396

namespace A213776

/-- `∑[∑[∑[A022308(n+1)+1]-3]]` -/
def P12926264104863170396.Spec : Prop :=
  ∀ n, P12926264104863170396.a n = A213776 (n + 1)

end A213776

/-! ## A213776.P15503199104391059102

`∑[A192749(n+1)+A192749(n)]`
-/

namespace A213776.P15503199104391059102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192749 (n + 1) + A192749 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213776.P15503199104391059102

namespace A213776

/-- `∑[A192749(n+1)+A192749(n)]` -/
def P15503199104391059102.Spec : Prop :=
  ∀ n, P15503199104391059102.a n = A213776 (n + 1)

end A213776

/-! ## A213776.P7205212238461677855

`∑[A001891(n+1)+3*A001891(n)]`
-/

namespace A213776.P7205212238461677855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 (n + 1) + 3 * A001891 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213776.P7205212238461677855

namespace A213776

/-- `∑[A001891(n+1)+3*A001891(n)]` -/
def P7205212238461677855.Spec : Prop :=
  ∀ n, P7205212238461677855.a n = A213776 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7205212238461677855.correct : P7205212238461677855.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213776] [A213776.P7205212238461677855.f1, A213776.P7205212238461677855.a, A213776.P14892860163344575269.a] [A001891, A001891.P1203612219658713837.a]

end A213776

/-! ## A213776.P5638911433322209612

`A213586(n+1)+A213586(n+1)-A001891(n+1)`
-/

namespace A213776.P5638911433322209612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213586 (n + 1) + (A213586 (n + 1) - A001891 (n + 1))

end

end A213776.P5638911433322209612

namespace A213776

/-- `A213586(n+1)+A213586(n+1)-A001891(n+1)` -/
def P5638911433322209612.Spec : Prop :=
  ∀ n, P5638911433322209612.a n = A213776 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5638911433322209612.correct : P5638911433322209612.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213776] [A213776.P5638911433322209612.a, A213776.P14892860163344575269.a] [A001891, A001891.P1203612219658713837.a, A213586, A213586.P14997366274090083992.a]

end A213776

/-!
# A213777: Rectangular array: (row n) = b**c, where b(h) = F(h), c(h) = F(h+1), F=A000045 (Fibonacci numbers), n>=1, h>=1, and ** = convolution.

The programs for A213777, the canonical program `A213777.P4386855724458553525` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213777 has offset 1).

The definition of A213777 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9730 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213777.P3700823467801683209

`A213587(n+1)-T(n-1,k)` with `a(0)=1`
-/

namespace A213777.P3700823467801683209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A213587 (n + 1) - SequenceMachineLib.triUp a n

end

end A213777.P3700823467801683209

namespace A213777

/-- `A213587(n+1)-T(n-1,k)` -/
def P3700823467801683209.Spec : Prop :=
  ∀ n, P3700823467801683209.a n = A213777 (n + 1)

end A213777

/-! ## A213777.P11661366693486031197

`A067418(comp[∑[n]])`
-/

namespace A213777.P11661366693486031197
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067418 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A213777.P11661366693486031197

namespace A213777

/-- `A067418(comp[∑[n]])` -/
def P11661366693486031197.Spec : Prop :=
  ∀ n, P11661366693486031197.a n = A213777 (n + 1)

end A213777

/-! ## A213777.P4386855724458553525

`A067330(A061579(n)+A002024(n+1))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A213777

/-- `A067330(A061579(n)+A002024(n+1))` -/
def P4386855724458553525.Spec : Prop :=
  ∀ n, P4386855724458553525.a n = A213777 (n + 1)

theorem P4386855724458553525.correct : P4386855724458553525.Spec := by
  intro n
  simp only [A213777, Nat.add_sub_cancel]

end A213777

/-! ## A213777.P7933165173442029909

`A067330(A380649(n+1))`
-/

namespace A213777.P7933165173442029909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067330 (A380649 (n + 1)).toNat

end

end A213777.P7933165173442029909

namespace A213777

/-- `A067330(A380649(n+1))` -/
def P7933165173442029909.Spec : Prop :=
  ∀ n, P7933165173442029909.a n = A213777 (n + 1)

end A213777

/-!
# A213779: Principal diagonal of the convolution array A213778.

The programs for A213779, the canonical program `A213779.P11345008461808628448` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213779 has offset 1).

The definition of A213779 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213779.P11345008461808628448

`ogf((1+4x+2x^2+x^3)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213779

/-- `ogf((1+4x+2x^2+x^3)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))` -/
def P11345008461808628448.Spec : Prop :=
  ∀ n, P11345008461808628448.a n = A213779 (n + 1)

theorem P11345008461808628448.correct : P11345008461808628448.Spec := by
  intro n
  simp only [A213779, Nat.add_sub_cancel]

end A213779

/-! ## A213779.P11732785029747155250

`∑[ceil((sqrt(a(n-2))+2)²)]` with `a(0)=1, a(1)=5`
-/

namespace A213779.P11732785029747155250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  ⌈(Real.sqrt (f1 (n - 2) : ℝ) + 2) ^ 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213779.P11732785029747155250

namespace A213779

/-- `∑[ceil((sqrt(a(n-2))+2)²)]` -/
def P11732785029747155250.Spec : Prop :=
  ∀ n, P11732785029747155250.a n = A213779 (n + 1)

end A213779

/-! ## A213779.P3749960587606658589

`∑[∑[floor(lcm(2, n)+(n+3)/2)]]`
-/

namespace A213779.P3749960587606658589
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lcm 2 n : ℚ) + (n + 3 : ℚ) / 2⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213779.P3749960587606658589

namespace A213779

/-- `∑[∑[floor(lcm(2, n)+(n+3)/2)]]` -/
def P3749960587606658589.Spec : Prop :=
  ∀ n, P3749960587606658589.a n = A213779 (n + 1)

end A213779

/-! ## A213779.P16152978213118549926

`∑[(n+1)²+∑[n]%(n+1)]`
-/

namespace A213779.P16152978213118549926
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 + (∑ j ∈ Finset.range (n + 1), f2 j) % (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213779.P16152978213118549926

namespace A213779

/-- `∑[(n+1)²+∑[n]%(n+1)]` -/
def P16152978213118549926.Spec : Prop :=
  ∀ n, (P16152978213118549926.a n : ℤ) = A213779 (n + 1)

end A213779

/-! ## A213779.P13345423500171848161

`∑[(n+1)²-∑[∑[n*(-1)^n]]]`
-/

namespace A213779.P13345423500171848161
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (-1) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213779.P13345423500171848161

namespace A213779

/-- `∑[(n+1)²-∑[∑[n*(-1)^n]]]` -/
def P13345423500171848161.Spec : Prop :=
  ∀ n, P13345423500171848161.a n = A213779 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13345423500171848161.correct : P13345423500171848161.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A213779, Nat.add_sub_cancel, A213779.P13345423500171848161.f3, A213779.P13345423500171848161.f2, A213779.P13345423500171848161.f1, A213779.P13345423500171848161.a, A213779.P11345008461808628448.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A213779

/-! ## A213779.P5165020655946904954

`A110349(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A213779.P5165020655946904954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A110349 (n + 1) + a (n - 1)

end

end A213779.P5165020655946904954

namespace A213779

/-- `A110349(n+1)+a(n-1)` -/
def P5165020655946904954.Spec : Prop :=
  ∀ n, P5165020655946904954.a n = A213779 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5165020655946904954.correct : P5165020655946904954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213779] [A213779.P5165020655946904954.a, A213779.P11345008461808628448.a] [A110349, A110349.P15180403928101657067.a]

end A213779

/-! ## A213779.P7815043663079454756

`A294172(n+1)+A006918(n)`
-/

namespace A213779.P7815043663079454756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294172 (n + 1) + A006918 n

end

end A213779.P7815043663079454756

namespace A213779

/-- `A294172(n+1)+A006918(n)` -/
def P7815043663079454756.Spec : Prop :=
  ∀ n, P7815043663079454756.a n = A213779 (n + 1)

end A213779

/-! ## A213779.P11423355067378405948

`A213782(n+1)-A006578(n)`
-/

namespace A213779.P11423355067378405948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213782 (n + 1) - A006578 n

end

end A213779.P11423355067378405948

namespace A213779

/-- `A213782(n+1)-A006578(n)` -/
def P11423355067378405948.Spec : Prop :=
  ∀ n, P11423355067378405948.a n = A213779 (n + 1)

end A213779

/-! ## A213779.P3400181173522871873

`A000330(n+1)+A001318(n)-A002620(n)`
-/

namespace A213779.P3400181173522871873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 (n + 1) + (A001318 n - A002620 n)

end

end A213779.P3400181173522871873

namespace A213779

/-- `A000330(n+1)+A001318(n)-A002620(n)` -/
def P3400181173522871873.Spec : Prop :=
  ∀ n, P3400181173522871873.a n = A213779 (n + 1)

end A213779

/-! ## A213779.P17877571570959434445

`A000330(n+1)+A000217(n)-A211539(n)`
-/

namespace A213779.P17877571570959434445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 (n + 1) + (A000217 n - A211539 n)

end

end A213779.P17877571570959434445

namespace A213779

/-- `A000330(n+1)+A000217(n)-A211539(n)` -/
def P17877571570959434445.Spec : Prop :=
  ∀ n, P17877571570959434445.a n = A213779 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17877571570959434445.correct : P17877571570959434445.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213779] [A213779.P17877571570959434445.a, A213779.P11345008461808628448.a] [A000217, A000217.P10269402890581615239.a, A000330, A000330.P6574240937923917945.a, A211539, A211539.P10983255820154818639.a]

end A213779

/-! ## A213779.P14100782533670110764

`∑[(Δ[A317186(n)]+1)*(n+1)]/2`
-/

namespace A213779.P14100782533670110764
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317186 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n + 1) * (n + 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A213779.P14100782533670110764

namespace A213779

/-- `∑[(Δ[A317186(n)]+1)*(n+1)]/2` -/
def P14100782533670110764.Spec : Prop :=
  ∀ n, P14100782533670110764.a n = (A213779 (n + 1) : ℚ)

end A213779

/-! ## A213779.P14795175380455970681

`A000330(n+1)+∑[A142150(n+1)]`
-/

namespace A213779.P14795175380455970681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213779.P14795175380455970681

namespace A213779

/-- `A000330(n+1)+∑[A142150(n+1)]` -/
def P14795175380455970681.Spec : Prop :=
  ∀ n, P14795175380455970681.a n = A213779 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14795175380455970681.correct : P14795175380455970681.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213779] [A213779.P14795175380455970681.f1, A213779.P14795175380455970681.a, A213779.P11345008461808628448.a] [A000330, A000330.P6574240937923917945.a, A142150, A142150.P17187063318547882225.a]

end A213779

/-! ## A213779.P8241403788864054710

`2*A000292(n+1)-A001318(n+1)`
-/

namespace A213779.P8241403788864054710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000292 (n + 1) - A001318 (n + 1)

end

end A213779.P8241403788864054710

namespace A213779

/-- `2*A000292(n+1)-A001318(n+1)` -/
def P8241403788864054710.Spec : Prop :=
  ∀ n, P8241403788864054710.a n = A213779 (n + 1)

end A213779

/-! ## A213779.P3907574049710093031

`A005744(n+1)+A002620(n+1)*(n+1)`
-/

namespace A213779.P3907574049710093031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005744 (n + 1) + A002620 (n + 1) * (n + 1 : ℤ)

end

end A213779.P3907574049710093031

namespace A213779

/-- `A005744(n+1)+A002620(n+1)*(n+1)` -/
def P3907574049710093031.Spec : Prop :=
  ∀ n, P3907574049710093031.a n = A213779 (n + 1)

end A213779

/-! ## A213779.P6786180090223673174

`A000330(n+1)+A000217(A004526(n+1))`
-/

namespace A213779.P6786180090223673174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 (n + 1) + A000217 (A004526 (n + 1)).toNat

end

end A213779.P6786180090223673174

namespace A213779

/-- `A000330(n+1)+A000217(A004526(n+1))` -/
def P6786180090223673174.Spec : Prop :=
  ∀ n, P6786180090223673174.a n = A213779 (n + 1)

end A213779

/-! ## A213779.P3586207954551549961

`A005449(n+1)+A000330(n)-A001318(n+1)`
-/

namespace A213779.P3586207954551549961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005449 (n + 1) + (A000330 n - A001318 (n + 1))

end

end A213779.P3586207954551549961

namespace A213779

/-- `A005449(n+1)+A000330(n)-A001318(n+1)` -/
def P3586207954551549961.Spec : Prop :=
  ∀ n, P3586207954551549961.a n = A213779 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3586207954551549961.correct : P3586207954551549961.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213779] [A213779.P3586207954551549961.a, A213779.P11345008461808628448.a] [A000330, A000330.P6574240937923917945.a, A001318, A001318.P1703379608458692801.a, A005449, A005449.P12864083839943164145.a]

end A213779

/-! ## A213779.P13157998585431213744

`A000330(n+1)+A006918(n+1)-A053307(n)`
-/

namespace A213779.P13157998585431213744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 (n + 1) + (A006918 (n + 1) - A053307 n)

end

end A213779.P13157998585431213744

namespace A213779

/-- `A000330(n+1)+A006918(n+1)-A053307(n)` -/
def P13157998585431213744.Spec : Prop :=
  ∀ n, P13157998585431213744.a n = A213779 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13157998585431213744.correct : P13157998585431213744.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213779] [A213779.P13157998585431213744.a, A213779.P11345008461808628448.a] [A000330, A000330.P6574240937923917945.a, A006918, A006918.P15968856841439663541.a, A053307, A053307.P14944530814893750879.a]

end A213779

/-! ## A213779.P6113789967977625441

`A000217(n+1)+A051925(n+1)-A211539(n)`
-/

namespace A213779.P6113789967977625441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + (A051925 (n + 1) - A211539 n)

end

end A213779.P6113789967977625441

namespace A213779

/-- `A000217(n+1)+A051925(n+1)-A211539(n)` -/
def P6113789967977625441.Spec : Prop :=
  ∀ n, P6113789967977625441.a n = A213779 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6113789967977625441.correct : P6113789967977625441.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213779] [A213779.P6113789967977625441.a, A213779.P11345008461808628448.a] [A000217, A000217.P10269402890581615239.a, A051925, A051925.P17489283095479781563.a, A211539, A211539.P10983255820154818639.a]

end A213779

/-! ## A213779.P14853602631778238190

`A212959(n+1)+A212970(n)-A002623(n+1)`
-/

namespace A213779.P14853602631778238190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212959 (n + 1) + (A212970 n - A002623 (n + 1))

end

end A213779.P14853602631778238190

namespace A213779

/-- `A212959(n+1)+A212970(n)-A002623(n+1)` -/
def P14853602631778238190.Spec : Prop :=
  ∀ n, P14853602631778238190.a n = A213779 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14853602631778238190.correct : P14853602631778238190.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213779] [A213779.P14853602631778238190.a, A213779.P11345008461808628448.a] [A002623, A002623.P17999444602388370272.a, A212959, A212959.P16860923990420999479.a, A212970, A212970.P11906647454538036735.a, A212578, A212578.P5774798573768265332.a]

end A213779

/-! ## A213779.P13087665565884381192

`A000217(n+1)+A000330(n+1)-A001318(n+1)`
-/

namespace A213779.P13087665565884381192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + (A000330 (n + 1) - A001318 (n + 1))

end

end A213779.P13087665565884381192

namespace A213779

/-- `A000217(n+1)+A000330(n+1)-A001318(n+1)` -/
def P13087665565884381192.Spec : Prop :=
  ∀ n, P13087665565884381192.a n = A213779 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13087665565884381192.correct : P13087665565884381192.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213779] [A213779.P13087665565884381192.a, A213779.P11345008461808628448.a] [A000217, A000217.P10269402890581615239.a, A000330, A000330.P6574240937923917945.a, A001318, A001318.P1703379608458692801.a]

end A213779

/-!
# A213780: Antidiagonal sums of the convolution array A213778.

The programs for A213780, the canonical program `A213780.P12877946639196474457` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213780 has offset 1).

The definition of A213780 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213780.P12877946639196474457

`∑[∑[∑[∑[1-n*(-1)^n]]]]`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213780

/-- `∑[∑[∑[∑[1-n*(-1)^n]]]]` -/
def P12877946639196474457.Spec : Prop :=
  ∀ n, P12877946639196474457.a n = A213780 (n + 1)

theorem P12877946639196474457.correct : P12877946639196474457.Spec := by
  intro n
  simp only [A213780, Nat.add_sub_cancel]

end A213780

/-! ## A213780.P14930479775464974910

`∑[∑[(n+1)*∑[1-a(n-1)]]]` with `a(0)=1, a(1)=1`
-/

namespace A213780.P14930479775464974910
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f3 =>
  1 - f3 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213780.P14930479775464974910

namespace A213780

/-- `∑[∑[(n+1)*∑[1-a(n-1)]]]` -/
def P14930479775464974910.Spec : Prop :=
  ∀ n, P14930479775464974910.a n = A213780 (n + 1)

end A213780

/-! ## A213780.P5955776781979336892

`∑[∑[∑[a(n-2)+4]-a(n-1)]]` with `a(0)=1, a(1)=4`
-/

namespace A213780.P5955776781979336892
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f3 =>
  f3 (n - 2) + 4

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n f2 =>
  ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213780.P5955776781979336892

namespace A213780

/-- `∑[∑[∑[a(n-2)+4]-a(n-1)]]` -/
def P5955776781979336892.Spec : Prop :=
  ∀ n, P5955776781979336892.a n = A213780 (n + 1)

end A213780

/-! ## A213780.P13892892291208994880

`∑[∑[∑[∑[4-a(n-1)]-a(n-1)]]]` with `a(0)=1`
-/

namespace A213780.P13892892291208994880
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f4 =>
  4 - f4 (n - 1)

def f3 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f3 =>
  ∑ j ∈ Finset.range (n + 1), f4 j - f3 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213780.P13892892291208994880

namespace A213780

/-- `∑[∑[∑[∑[4-a(n-1)]-a(n-1)]]]` -/
def P13892892291208994880.Spec : Prop :=
  ∀ n, P13892892291208994880.a n = A213780 (n + 1)

end A213780

/-! ## A213780.P13287242025048517505

`A006918(n)+C(n+4, 4)`
-/

namespace A213780.P13287242025048517505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 n + (Nat.choose (n + 4) 4 : ℤ)

end

end A213780.P13287242025048517505

namespace A213780

/-- `A006918(n)+C(n+4, 4)` -/
def P13287242025048517505.Spec : Prop :=
  ∀ n, P13287242025048517505.a n = A213780 (n + 1)

end A213780

/-! ## A213780.P603573121247091298

`A058195(1+n)-a(n-1)` with `a(0)=1`
-/

namespace A213780.P603573121247091298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A058195 (1 + n) - a (n - 1)

end

end A213780.P603573121247091298

namespace A213780

/-- `A058195(1+n)-a(n-1)` -/
def P603573121247091298.Spec : Prop :=
  ∀ n, P603573121247091298.a n = A213780 (n + 1)

end A213780

/-! ## A213780.P17392087135328883949

`A082289(n+4)-A005994(n)`
-/

namespace A213780.P17392087135328883949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082289 (n + 4) - A005994 n

end

end A213780.P17392087135328883949

namespace A213780

/-- `A082289(n+4)-A005994(n)` -/
def P17392087135328883949.Spec : Prop :=
  ∀ n, P17392087135328883949.a n = A213780 (n + 1)

end A213780

/-! ## A213780.P17052305534264457430

`A006918(n)+∑[A000292(n+1)]`
-/

namespace A213780.P17052305534264457430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213780.P17052305534264457430

namespace A213780

/-- `A006918(n)+∑[A000292(n+1)]` -/
def P17052305534264457430.Spec : Prop :=
  ∀ n, P17052305534264457430.a n = A213780 (n + 1)

end A213780

/-! ## A213780.P16657515600307868802

`A001752(n)+A001752(n)-A006918(n+1)`
-/

namespace A213780.P16657515600307868802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001752 n + (A001752 n - A006918 (n + 1))

end

end A213780.P16657515600307868802

namespace A213780

/-- `A001752(n)+A001752(n)-A006918(n+1)` -/
def P16657515600307868802.Spec : Prop :=
  ∀ n, P16657515600307868802.a n = A213780 (n + 1)

end A213780

/-! ## A213780.P8565766108974190640

`A189376(2*n)`
-/

namespace A213780.P8565766108974190640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189376 (2 * n)

end

end A213780.P8565766108974190640

namespace A213780

/-- `A189376(2*n)` -/
def P8565766108974190640.Spec : Prop :=
  ∀ n, P8565766108974190640.a n = A213780 (n + 1)

end A213780

/-! ## A213780.P16023038876870769258

`A006918(n)+∑[A008804(2*n)]`
-/

namespace A213780.P16023038876870769258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008804 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213780.P16023038876870769258

namespace A213780

/-- `A006918(n)+∑[A008804(2*n)]` -/
def P16023038876870769258.Spec : Prop :=
  ∀ n, P16023038876870769258.a n = A213780 (n + 1)

end A213780

/-! ## A213780.P15545553183255673395

`∑{#}[2*n, A144678(#)]`
-/

namespace A213780.P15545553183255673395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A144678 k

end

end A213780.P15545553183255673395

namespace A213780

/-- `∑{#}[2*n, A144678(#)]` -/
def P15545553183255673395.Spec : Prop :=
  ∀ n, P15545553183255673395.a n = A213780 (n + 1)

end A213780

/-!
# A213782: Principal diagonal of the convolution array A213781.

The programs for A213782, the canonical program `A213782.P15259636012941365888` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213782 has offset 1).

The definition of A213782 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213782.P15259636012941365888

`ogf((1+5x+4x^2-2x^4)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213782

/-- `ogf((1+5x+4x^2-2x^4)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))` -/
def P15259636012941365888.Spec : Prop :=
  ∀ n, P15259636012941365888.a n = A213782 (n + 1)

theorem P15259636012941365888.correct : P15259636012941365888.Spec := by
  intro n
  simp only [A213782, Nat.add_sub_cancel]

end A213782

/-! ## A213782.P4963903127110035972

`Δ[∑[n+floor((n/2)²)]*n]`
-/

namespace A213782.P4963903127110035972
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + ⌊((n : ℚ) / 2) ^ 2⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A213782.P4963903127110035972

namespace A213782

/-- `Δ[∑[n+floor((n/2)²)]*n]` -/
def P4963903127110035972.Spec : Prop :=
  ∀ n, P4963903127110035972.a n = A213782 (n + 1)

end A213782

/-! ## A213782.P455640345224430548

`∑[(n+1)²+gcd(n, ∑[n])+n]`
-/

namespace A213782.P455640345224430548
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 + (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j) + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213782.P455640345224430548

namespace A213782

/-- `∑[(n+1)²+gcd(n, ∑[n])+n]` -/
def P455640345224430548.Spec : Prop :=
  ∀ n, (P455640345224430548.a n : ℤ) = A213782 (n + 1)

end A213782

/-! ## A213782.P12634418708815152030

`∑[lcm(2, n)/2+n+(n+1)²]`
-/

namespace A213782.P12634418708815152030
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2 + (n + (n + 1) ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213782.P12634418708815152030

namespace A213782

/-- `∑[lcm(2, n)/2+n+(n+1)²]` -/
def P12634418708815152030.Spec : Prop :=
  ∀ n, P12634418708815152030.a n = (A213782 (n + 1) : ℚ)

end A213782

/-! ## A213782.P6084107042774028335

`Δ[n*∑[a(n-2)+n+1]]` with `a(0)=0, a(1)=1`
-/

namespace A213782.P6084107042774028335
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  f2 (n - 2) + (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A213782.P6084107042774028335

namespace A213782

/-- `Δ[n*∑[a(n-2)+n+1]]` -/
def P6084107042774028335.Spec : Prop :=
  ∀ n, P6084107042774028335.a n = A213782 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6084107042774028335.correct : P6084107042774028335.Spec := by
  sequence_tactic Tactics.keepers_merged [A213782] [A213782.P6084107042774028335.f2, A213782.P6084107042774028335.f1, A213782.P6084107042774028335.a, A213782.P15259636012941365888.a] []

end A213782

/-! ## A213782.P5728933137572185179

`∑[(n+1)²+n/(2-n%2)+n]`
-/

namespace A213782.P5728933137572185179
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) + (n : ℚ) / (2 - ((n % 2 : ℕ) : ℤ) : ℚ) + (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213782.P5728933137572185179

namespace A213782

/-- `∑[(n+1)²+n/(2-n%2)+n]` -/
def P5728933137572185179.Spec : Prop :=
  ∀ n, P5728933137572185179.a n = (A213782 (n + 1) : ℚ)

end A213782

/-! ## A213782.P10145214407123045967

`A274830(n+1)+∑[(n+1)²]`
-/

namespace A213782.P10145214407123045967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274830 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A213782.P10145214407123045967

namespace A213782

/-- `A274830(n+1)+∑[(n+1)²]` -/
def P10145214407123045967.Spec : Prop :=
  ∀ n, P10145214407123045967.a n = A213782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10145214407123045967.correct : P10145214407123045967.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213782] [A213782.P10145214407123045967.f1, A213782.P10145214407123045967.a, A213782.P15259636012941365888.a] [A274830, A274830.P11708419349371294296.a]

end A213782

/-! ## A213782.P6039791292295913489

`A180118(n)+A131355(n)`
-/

namespace A213782.P6039791292295913489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180118 n + A131355 n

end

end A213782.P6039791292295913489

namespace A213782

/-- `A180118(n)+A131355(n)` -/
def P6039791292295913489.Spec : Prop :=
  ∀ n, P6039791292295913489.a n = A213782 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P6039791292295913489.correct : P6039791292295913489.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A213782, Nat.add_sub_cancel, A213782.P6039791292295913489.a, A213782.P15259636012941365888.a, A131355, A131355.P3501845915071661537.a, A180118, A180118.P4718748631224548894.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 5, 4, 0, -2] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 6, -6, 2] [1, -4, 6, -4, 1] [1, 2, 1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A213782

/-! ## A213782.P10286177580626578535

`A001318(n)+∑[A028387(n)]`
-/

namespace A213782.P10286177580626578535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028387 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213782.P10286177580626578535

namespace A213782

/-- `A001318(n)+∑[A028387(n)]` -/
def P10286177580626578535.Spec : Prop :=
  ∀ n, P10286177580626578535.a n = A213782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10286177580626578535.correct : P10286177580626578535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213782] [A213782.P10286177580626578535.f1, A213782.P10286177580626578535.a, A213782.P15259636012941365888.a] [A001318, A001318.P1703379608458692801.a, A028387, A028387.P5954590561330899546.a]

end A213782

/-! ## A213782.P1465289694549770688

`A213779(n+1)+A006578(n)`
-/

namespace A213782.P1465289694549770688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213779 (n + 1) + A006578 n

end

end A213782.P1465289694549770688

namespace A213782

/-- `A213779(n+1)+A006578(n)` -/
def P1465289694549770688.Spec : Prop :=
  ∀ n, P1465289694549770688.a n = A213782 (n + 1)

end A213782

/-! ## A213782.P17365634935482218468

`A319390(n)+A077415(n+2)`
-/

namespace A213782.P17365634935482218468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319390 n + A077415 (n + 2)

end

end A213782.P17365634935482218468

namespace A213782

/-- `A319390(n)+A077415(n+2)` -/
def P17365634935482218468.Spec : Prop :=
  ∀ n, P17365634935482218468.a n = A213782 (n + 1)

end A213782

/-! ## A213782.P14987192352474147612

`A001318(n)+∑[∑[A103517(n)]]`
-/

namespace A213782.P14987192352474147612
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213782.P14987192352474147612

namespace A213782

/-- `A001318(n)+∑[∑[A103517(n)]]` -/
def P14987192352474147612.Spec : Prop :=
  ∀ n, P14987192352474147612.a n = A213782 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14987192352474147612.correct : P14987192352474147612.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213782] [A213782.P14987192352474147612.f2, A213782.P14987192352474147612.f1, A213782.P14987192352474147612.a, A213782.P15259636012941365888.a] [A001318, A001318.P1703379608458692801.a, A103517, A103517.P5904106709824261984.a]

end A213782

/-! ## A213782.P12469054929345840110

`A000330(n+1)+A001318(n)+A000217(n)`
-/

namespace A213782.P12469054929345840110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 (n + 1) + (A001318 n + A000217 n)

end

end A213782.P12469054929345840110

namespace A213782

/-- `A000330(n+1)+A001318(n)+A000217(n)` -/
def P12469054929345840110.Spec : Prop :=
  ∀ n, P12469054929345840110.a n = A213782 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12469054929345840110.correct : P12469054929345840110.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213782] [A213782.P12469054929345840110.a, A213782.P15259636012941365888.a] [A000217, A000217.P10269402890581615239.a, A000330, A000330.P6574240937923917945.a, A001318, A001318.P1703379608458692801.a]

end A213782

/-! ## A213782.P4237676357491808379

`A000326(n+1)+A001318(n)+A000330(n)`
-/

namespace A213782.P4237676357491808379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000326 (n + 1) + (A001318 n + A000330 n)

end

end A213782.P4237676357491808379

namespace A213782

/-- `A000326(n+1)+A001318(n)+A000330(n)` -/
def P4237676357491808379.Spec : Prop :=
  ∀ n, P4237676357491808379.a n = A213782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4237676357491808379.correct : P4237676357491808379.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213782] [A213782.P4237676357491808379.a, A213782.P15259636012941365888.a] [A000326, A000326.P15785277619453972366.a, A000330, A000330.P6574240937923917945.a, A001318, A001318.P1703379608458692801.a]

end A213782

/-! ## A213782.P6315703025618392519

`A005744(n+1)+n*A024206(n+2)`
-/

namespace A213782.P6315703025618392519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005744 (n + 1) + (n : ℤ) * A024206 (n + 2)

end

end A213782.P6315703025618392519

namespace A213782

/-- `A005744(n+1)+n*A024206(n+2)` -/
def P6315703025618392519.Spec : Prop :=
  ∀ n, P6315703025618392519.a n = A213782 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6315703025618392519.correct : P6315703025618392519.Spec := by
  sequence_tactic Tactics.window7_closers_references [A213782] [A213782.P6315703025618392519.a, A213782.P15259636012941365888.a] [A005744, A005744.P1809808301674466484.a, A024206, A024206.P13826433172157804129.a]

end A213782

/-!
# A213784: Numbers k such that both k and k^2 are sums of a twin prime pair.

The programs for A213784, there is no canonical definition to state claims against.
-/

/-! ## A213784.P16667173974672549890

`12*A213789(n+1)`
-/

namespace A213784.P16667173974672549890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A213789 (n + 1)

end

end A213784.P16667173974672549890

/-! ## A213784.P12722068484368640991

`∩[A054735(n+1), A152786(n+1)]`
-/

namespace A213784.P12722068484368640991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054735 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152786 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213784.P12722068484368640991

/-! ## A213784.P17915560666831074147

`∩[2*A014574(n+1), A152786(n+1)]`
-/

namespace A213784.P17915560666831074147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152786 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213784.P17915560666831074147

/-! ## A213784.P7814236600931173126

`∩[2*A217259(n+1), A152786(n+1)]`
-/

namespace A213784.P7814236600931173126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A217259 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152786 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213784.P7814236600931173126

/-! ## A213784.P7846864814314265318

`∩[A054735(n+1), A268186(n+1)]`
-/

namespace A213784.P7846864814314265318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054735 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268186 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213784.P7846864814314265318

/-! ## A213784.P16527005572746165160

`∩[A074924(n+1), A268186(n+1)]`
-/

namespace A213784.P16527005572746165160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268186 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213784.P16527005572746165160

/-! ## A213784.P7744590768210986064

`∩[A152786(n+1), A268186(n+1)]`
-/

namespace A213784.P7744590768210986064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152786 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268186 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213784.P7744590768210986064

/-! ## A213784.P12438077262894813411

`∩[A213739(n+1), A268186(n+1)]`
-/

namespace A213784.P12438077262894813411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213739 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268186 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A213784.P12438077262894813411

/-!
# A213785: a(n) = Sum(P(i)*P(j), 1<=i<j<=n), where P(k) is the k-th Pell number A000129(k).

The programs for A213785, the canonical program `A213785.P14258117274799753723` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213785 has offset 0).

The definition of A213785 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213785.P3344388703060521211

`ogf((2x^2-x^3)/(1-9x+20x^2-8x^3-5x^4+x^5))`
-/

namespace A213785.P3344388703060521211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, -1] [1, -9, 20, -8, -5, 1] n

end

end A213785.P3344388703060521211

namespace A213785

/-- `ogf((2x^2-x^3)/(1-9x+20x^2-8x^3-5x^4+x^5))` -/
def P3344388703060521211.Spec : Prop :=
  ∀ n, P3344388703060521211.a n = A213785 n

/-- Found by the tactic `generating_function`. -/
theorem P3344388703060521211.correct : P3344388703060521211.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A213785, Nat.add_sub_cancel, A213785.P3344388703060521211.a, A213785.P14258117274799753723.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A213785

/-! ## A213785.P14258117274799753723

`9*a(n-1)-20*a(n-2)+8*a(n-3)+5*a(n-4)-a(n-5)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=17, a(4)=113`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213785

/-- `9*a(n-1)-20*a(n-2)+8*a(n-3)+5*a(n-4)-a(n-5)` -/
def P14258117274799753723.Spec : Prop :=
  ∀ n, P14258117274799753723.a n = A213785 n

theorem P14258117274799753723.correct : P14258117274799753723.Spec := by
  intro n
  simp only [A213785]

end A213785

/-! ## A213785.P12401850446313984554

`∑[(A001109(n)-A000129(n))/2]`
-/

namespace A213785.P12401850446313984554
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001109 n - A000129 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213785.P12401850446313984554

namespace A213785

/-- `∑[(A001109(n)-A000129(n))/2]` -/
def P12401850446313984554.Spec : Prop :=
  ∀ n, P12401850446313984554.a n = (A213785 n : ℚ)

end A213785

/-! ## A213785.P18003764612249727906

`∑[(1-∑[A176981(n)])*A000129(n)]`
-/

namespace A213785.P18003764612249727906
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176981 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ∑ j ∈ Finset.range (n + 1), f2 j) * A000129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213785.P18003764612249727906

namespace A213785

/-- `∑[(1-∑[A176981(n)])*A000129(n)]` -/
def P18003764612249727906.Spec : Prop :=
  ∀ n, P18003764612249727906.a n = A213785 n

end A213785

/-! ## A213785.P4214437907286917245

`∑[A293004(n)/2*Δ[A293004(n)/2]]`
-/

namespace A213785.P4214437907286917245
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293004 n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293004 n : ℚ) / 2 * (f2 (n + 1) - f2 n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213785.P4214437907286917245

namespace A213785

/-- `∑[A293004(n)/2*Δ[A293004(n)/2]]` -/
def P4214437907286917245.Spec : Prop :=
  ∀ n, P4214437907286917245.a n = (A213785 n : ℚ)

end A213785

/-! ## A213785.P1824012992372351682

`∑[A000129(n)*A247311(A016789(n))]`
-/

namespace A213785.P1824012992372351682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n * A247311 (A016789 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213785.P1824012992372351682

namespace A213785

/-- `∑[A000129(n)*A247311(A016789(n))]` -/
def P1824012992372351682.Spec : Prop :=
  ∀ n, P1824012992372351682.a n = A213785 n

end A213785

/-! ## A213785.P6234376900302879428

`∑[A215928(n)*A247311(A016789(n))]`
-/

namespace A213785.P6234376900302879428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215928 n * A247311 (A016789 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213785.P6234376900302879428

namespace A213785

/-- `∑[A215928(n)*A247311(A016789(n))]` -/
def P6234376900302879428.Spec : Prop :=
  ∀ n, P6234376900302879428.a n = A213785 n

end A213785

/-! ## A213785.P4917099409743129664

`∑[(A033539(n+1)-A001333(n))*A000129(n)]`
-/

namespace A213785.P4917099409743129664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A033539 (n + 1) - A001333 n) * A000129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213785.P4917099409743129664

namespace A213785

/-- `∑[(A033539(n+1)-A001333(n))*A000129(n)]` -/
def P4917099409743129664.Spec : Prop :=
  ∀ n, P4917099409743129664.a n = A213785 n

end A213785

/-! ## A213785.P16252208510373815042

`(A213788(n+1)-A213788(n))/A000129(n+1)`
-/

namespace A213785.P16252208510373815042
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213788 (n + 1) - A213788 n : ℚ) / (A000129 (n + 1) : ℚ)

end

end A213785.P16252208510373815042

namespace A213785

/-- `(A213788(n+1)-A213788(n))/A000129(n+1)` -/
def P16252208510373815042.Spec : Prop :=
  ∀ n, P16252208510373815042.a n = (A213785 n : ℚ)

end A213785

/-!
# A213786: a(n) = Sum_{1<=i<j<=n} b(i)*b(j), where b(k) = A020985(k).

The programs for A213786, the canonical program `A213786.P3878037431570602295` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213786 has offset 0).

The definition of A213786 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A213786.P3878037431570602295

`A099392(A020986(n))-A008619(n)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A213786

/-- `A099392(A020986(n))-A008619(n)` -/
def P3878037431570602295.Spec : Prop :=
  ∀ n, P3878037431570602295.a n = A213786 n

theorem P3878037431570602295.correct : P3878037431570602295.Spec := by
  intro n
  simp only [A213786]

end A213786

/-! ## A213786.P35682876864144937

`A099392(∑[A020985(n)])-A008619(n)`
-/

namespace A213786.P35682876864144937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020985 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099392 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - A008619 n

end

end A213786.P35682876864144937

namespace A213786

/-- `A099392(∑[A020985(n)])-A008619(n)` -/
def P35682876864144937.Spec : Prop :=
  ∀ n, P35682876864144937.a n = A213786 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P35682876864144937.correct : P35682876864144937.Spec := by
  sequence_tactic Tactics.offset_window_closers [A213786] [A213786.P35682876864144937.f1, A213786.P35682876864144937.a, A213786.P3878037431570602295.a] []

end A213786

/-! ## A213786.P10331221050361188038

`A099392(A020986(n))-∑[A059841(n)]`
-/

namespace A213786.P10331221050361188038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099392 (A020986 n).toNat - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A213786.P10331221050361188038

namespace A213786

/-- `A099392(A020986(n))-∑[A059841(n)]` -/
def P10331221050361188038.Spec : Prop :=
  ∀ n, P10331221050361188038.a n = A213786 n

end A213786

/-! ## A213786.P2347862217648244418

`A099392(A020986(n))-A065033(n+1)`
-/

namespace A213786.P2347862217648244418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099392 (A020986 n).toNat - A065033 (n + 1)

end

end A213786.P2347862217648244418

namespace A213786

/-- `A099392(A020986(n))-A065033(n+1)` -/
def P2347862217648244418.Spec : Prop :=
  ∀ n, P2347862217648244418.a n = A213786 n

end A213786

/-! ## A213786.P8389896606736956374

`A099392(∑[A020985(n)])-A065033(n+1)`
-/

namespace A213786.P8389896606736956374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020985 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099392 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - A065033 (n + 1)

end

end A213786.P8389896606736956374

namespace A213786

/-- `A099392(∑[A020985(n)])-A065033(n+1)` -/
def P8389896606736956374.Spec : Prop :=
  ∀ n, P8389896606736956374.a n = A213786 n

end A213786

/-! ## A213786.P4551590253051635112

`A099392(A020986(n))-A008624(2*n)`
-/

namespace A213786.P4551590253051635112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099392 (A020986 n).toNat - A008624 (2 * n)

end

end A213786.P4551590253051635112

namespace A213786

/-- `A099392(A020986(n))-A008624(2*n)` -/
def P4551590253051635112.Spec : Prop :=
  ∀ n, P4551590253051635112.a n = A213786 n

end A213786

/-! ## A213786.P10718016812712120866

`A099392(A020986(n))-A103221(A016789(n))`
-/

namespace A213786.P10718016812712120866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099392 (A020986 n).toNat - A103221 (A016789 n).toNat

end

end A213786.P10718016812712120866

namespace A213786

/-- `A099392(A020986(n))-A103221(A016789(n))` -/
def P10718016812712120866.Spec : Prop :=
  ∀ n, P10718016812712120866.a n = A213786 n

end A213786

/-! ## A213786.P179409077999401320

`A213626(n)-A359045(n)`
-/

namespace A213786.P179409077999401320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213626 n - A359045 n

end

end A213786.P179409077999401320

namespace A213786

/-- `A213626(n)-A359045(n)` -/
def P179409077999401320.Spec : Prop :=
  ∀ n, P179409077999401320.a n = A213786 n

end A213786

/-! ## A213786.P8339410817020524608

`(A359045(n+1)-A359045(n))*A020985(n+1)`
-/

namespace A213786.P8339410817020524608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A359045 (n + 1) - A359045 n) * A020985 (n + 1)

end

end A213786.P8339410817020524608

namespace A213786

/-- `(A359045(n+1)-A359045(n))*A020985(n+1)` -/
def P8339410817020524608.Spec : Prop :=
  ∀ n, P8339410817020524608.a n = A213786 n

end A213786

/-!
# A213787: a(n) = Sum_{1<=i<j<k<=n} F(i)*F(j)*F(k), where F(m) is the m-th Fibonacci number.

The programs for A213787, the canonical program `A213787.P9812575277898382876` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213787 has offset 0).

The definition of A213787 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213787.P9812575277898382876

`ogf((2x^3+5x^4+4x^5-2x^6-x^7)/(1-6x+2x^2+29x^3-16x^4-40x^5+11x^6+14x^7-2x^8-x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213787

/-- `ogf((2x^3+5x^4+4x^5-2x^6-x^7)/(1-6x+2x^2+29x^3-16x^4-40x^5+11x^6+14x^7-2x^8-x^9))` -/
def P9812575277898382876.Spec : Prop :=
  ∀ n, P9812575277898382876.a n = A213787 n

theorem P9812575277898382876.correct : P9812575277898382876.Spec := by
  intro n
  simp only [A213787]

end A213787

/-! ## A213787.P10885586562566697687

`A000045(n)*A191797(n+1)-A056014(n+1)`
-/

namespace A213787.P10885586562566697687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A191797 (n + 1) - A056014 (n + 1)

end

end A213787.P10885586562566697687

namespace A213787

/-- `A000045(n)*A191797(n+1)-A056014(n+1)` -/
def P10885586562566697687.Spec : Prop :=
  ∀ n, P10885586562566697687.a n = A213787 n

end A213787

/-! ## A213787.P1892479238878799592

`A064542(A179230(n))-A104219(n)`
-/

namespace A213787.P1892479238878799592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064542 (A179230 n).toNat - A104219 n

end

end A213787.P1892479238878799592

namespace A213787

/-- `A064542(A179230(n))-A104219(n)` -/
def P1892479238878799592.Spec : Prop :=
  ∀ n, P1892479238878799592.a n = A213787 n

end A213787

/-!
# A213788: a(n) = Sum_{1<=i<j<k<=n} P(i)*P(j)*P(k), where P(m) is the k-th Pell number A000129(m).

The programs for A213788, the canonical program `A213788.P4020296568448616823` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213788 has offset 0).

The definition of A213788 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A213788.P4020296568448616823

`ogf((10x^3+4x^4-23x^5+2x^6+x^7)/(1-21x+98x^2+34x^3-616x^4+532x^5+62x^6-98x^7+7x^8+x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A213788

/-- `ogf((10x^3+4x^4-23x^5+2x^6+x^7)/(1-21x+98x^2+34x^3-616x^4+532x^5+62x^6-98x^7+7x^8+x^9))` -/
def P4020296568448616823.Spec : Prop :=
  ∀ n, P4020296568448616823.a n = A213788 n

theorem P4020296568448616823.correct : P4020296568448616823.Spec := by
  intro n
  simp only [A213788]

end A213788

/-! ## A213788.P7191826270971727988

`A054861(A064138(n+1)*A320562(n+1))`
-/

namespace A213788.P7191826270971727988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054861 (A064138 (n + 1) * A320562 (n + 1)).toNat

end

end A213788.P7191826270971727988

namespace A213788

/-- `A054861(A064138(n+1)*A320562(n+1))` -/
def P7191826270971727988.Spec : Prop :=
  ∀ n, P7191826270971727988.a n = A213788 n

end A213788

/-!
# A213789: A213784/12.

The programs for A213789, there is no canonical definition to state claims against.
-/

/-! ## A213789.P5825705130076517096

`A213784(n+1)/12`
-/

namespace A213789.P5825705130076517096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213784 (n + 1) : ℚ) / 12

end

end A213789.P5825705130076517096

/-! ## A213789.P9347879013454549733

`record[ratio[A213784(A193739(n))]]`
-/

namespace A213789.P9347879013454549733
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213784 (A193739 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A213789.P9347879013454549733

/-! ## A213789.P15370526403256130198

`∩[A152786(n+1), A268186(n+1)]/12`
-/

namespace A213789.P15370526403256130198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152786 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268186 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 12

end

end A213789.P15370526403256130198

/-! ## A213789.P2478370786578763604

`∩[A213739(n+1), A268186(n+1)]/12`
-/

namespace A213789.P2478370786578763604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213739 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268186 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 12

end

end A213789.P2478370786578763604

/-! ## A213789.P15715332415541801637

`A047538(p?[A153376(n+1)+2])/12`
-/

namespace A213789.P15715332415541801637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153376 (n + 1) + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047538 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat : ℚ) / 12

end

end A213789.P15715332415541801637

/-!
# A213791: Expansion of psi(-x)^6 in powers of x where psi() is a Ramanujan theta function.

The programs for A213791, the canonical program `A213791.P5287273639939640334` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A213791 has offset 0).

The definition of A213791 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008440, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A213791.P5287273639939640334

`(-1)^n*A008440(n)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A213791

/-- `(-1)^n*A008440(n)` -/
def P5287273639939640334.Spec : Prop :=
  ∀ n, P5287273639939640334.a n = A213791 n

theorem P5287273639939640334.correct : P5287273639939640334.Spec := by
  intro n
  simp only [A213791]

end A213791

/-! ## A213791.P2504098953527801811

`A008440(n)*A033999(n)`
-/

namespace A213791.P2504098953527801811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008440 n * A033999 n

end

end A213791.P2504098953527801811

namespace A213791

/-- `A008440(n)*A033999(n)` -/
def P2504098953527801811.Spec : Prop :=
  ∀ n, P2504098953527801811.a n = A213791 n

/-- Found by the tactic `unfold_references`. -/
theorem P2504098953527801811.correct : P2504098953527801811.Spec := by
  intro n
  simp only [A213791, Nat.add_sub_cancel, A213791.P2504098953527801811.a, A213791.P5287273639939640334.a, A008440, A008440.P2695110526216161090.a, A033999, A033999.P17703899380244199787.a, A122854, A122854.P10160800689135839717.a, A138502, A138502.P2698045557476506495.a, A002173, A002173.P7206352416500240550.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A213791

/-! ## A213791.P13799357098376977303

`A008440(n)*A120030(n)/A138504(n)`
-/

namespace A213791.P13799357098376977303
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008440 n * A120030 n : ℚ) / (A138504 n : ℚ)

end

end A213791.P13799357098376977303

namespace A213791

/-- `A008440(n)*A120030(n)/A138504(n)` -/
def P13799357098376977303.Spec : Prop :=
  ∀ n, P13799357098376977303.a n = (A213791 n : ℚ)

end A213791

/-! ## A213791.P11745491904801515893

`A008440(n)/A033999(n+2)`
-/

namespace A213791.P11745491904801515893
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008440 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A213791.P11745491904801515893

namespace A213791

/-- `A008440(n)/A033999(n+2)` -/
def P11745491904801515893.Spec : Prop :=
  ∀ n, P11745491904801515893.a n = (A213791 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11745491904801515893.correct : P11745491904801515893.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A213791] [A213791.P11745491904801515893.a, A213791.P5287273639939640334.a] [A008440, A008440.P2695110526216161090.a, A033999, A033999.P17703899380244199787.a, A122854, A122854.P10160800689135839717.a, A138502, A138502.P2698045557476506495.a, A002173, A002173.P7206352416500240550.a]

end A213791

/-! ## A213791.P7075840426751967613

`A008440(n)*A056594(2*n)`
-/

namespace A213791.P7075840426751967613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008440 n * A056594 (2 * n)

end

end A213791.P7075840426751967613

namespace A213791

/-- `A008440(n)*A056594(2*n)` -/
def P7075840426751967613.Spec : Prop :=
  ∀ n, P7075840426751967613.a n = A213791 n

end A213791

/-! ## A213791.P11109554647430278546

`A008440(n)*A101455(2*n+1)`
-/

namespace A213791.P11109554647430278546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008440 n * A101455 (2 * n + 1)

end

end A213791.P11109554647430278546

namespace A213791

/-- `A008440(n)*A101455(2*n+1)` -/
def P11109554647430278546.Spec : Prop :=
  ∀ n, P11109554647430278546.a n = A213791 n

end A213791

/-!
# A213792: Number of n X n 0..n symmetric arrays with every row summing to floor(n^2/2).

The programs for A213792, there is no canonical definition to state claims against.
-/

/-! ## A213792.P11433665900653424609

`A213800((1-n)²+n²)`
-/

namespace A213792.P11433665900653424609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213800 ((1 - (n : ℤ)) ^ 2 + (n ^ 2 : ℤ)).toNat

end

end A213792.P11433665900653424609

/-!
# A213793: Number of n X n 0..1 symmetric arrays with every row summing to floor(n/2).

The programs for A213793, there is no canonical definition to state claims against.
-/

/-! ## A213793.P8296609010945405254

`A333157(∑[n%2+n])`
-/

namespace A213793.P8296609010945405254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333157 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A213793.P8296609010945405254

/-! ## A213793.P9515567713242196883

`A213800(A028310(∑[n]))`
-/

namespace A213793.P9515567713242196883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213800 (A028310 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A213793.P9515567713242196883

/-!
# A213794: Number of n X n 0..2 symmetric arrays with every row summing to n.

The programs for A213794, there is no canonical definition to state claims against.
-/

/-! ## A213794.P12464410710076176588

`A213800(∑[1-char[1]+n])`
-/

namespace A213794.P12464410710076176588
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213800 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A213794.P12464410710076176588

/-!
# A213795: Number of n X n 0..3 symmetric arrays with every row summing to floor(n*3/2).

The programs for A213795, there is no canonical definition to state claims against.
-/

/-! ## A213795.P9927136055244794669

`A213800(∑[n+2]-1)`
-/

namespace A213795.P9927136055244794669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213800 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A213795.P9927136055244794669

/-!
# A213796: Number of n X n 0..4 symmetric arrays with every row summing to 2*n.

The programs for A213796, there is no canonical definition to state claims against.
-/

/-! ## A213796.P9812395618646884378

`A213800(eq[2, A309049(n)])`
-/

namespace A213796.P9812395618646884378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309049 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213800 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A213796.P9812395618646884378

/-!
# A213797: Number of n X n 0..5 symmetric arrays with every row summing to floor(n*5/2).

The programs for A213797, there is no canonical definition to state claims against.
-/

/-! ## A213797.P6744713562693848430

`A213800(∑[n+5]+6)`
-/

namespace A213797.P6744713562693848430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213800 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A213797.P6744713562693848430

/-!
# A213798: Number of n X n 0..6 symmetric arrays with every row summing to 3*n.

The programs for A213798, there is no canonical definition to state claims against.
-/

/-! ## A213798.P17987273536859759086

`A213800(A052905(n+3))`
-/

namespace A213798.P17987273536859759086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213800 (A052905 (n + 3)).toNat

end

end A213798.P17987273536859759086

/-!
# A213799: Number of n X n 0..7 symmetric arrays with every row summing to floor(n*7/2).

The programs for A213799, there is no canonical definition to state claims against.
-/

/-! ## A213799.P5073164695481752856

`A213800(A055999(n+4))`
-/

namespace A213799.P5073164695481752856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213800 (A055999 (n + 4)).toNat

end

end A213799.P5073164695481752856

