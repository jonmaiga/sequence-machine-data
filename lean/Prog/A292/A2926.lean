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
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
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
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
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
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C001
import Seq.B006.C002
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
import Tactics.Generated.floor_residues
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.offset_window_closers_references
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.unfold_ring
import Tactics.Generated.window7_closers_references
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A292600: a(n) = A006068(floor(n/2)); A006068 with every term duplicated, where A006068 is the inverse of binary gray code.

The programs for A292600, the canonical program `A292600.P3914548694480041296` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292600 has offset 0).

The definition of A292600 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A006068(floor(n/2))` (program `A292600.P3914548694480041296`, by `A292600.P3914548694480041296.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A292600.P3914548694480041296

`A006068(floor(n/2))`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292600

/-- `A006068(floor(n/2))` -/
def P3914548694480041296.Spec : Prop :=
  ∀ n, P3914548694480041296.a n = A292600 n

theorem P3914548694480041296.correct : P3914548694480041296.Spec := by
  intro n
  simp only [A292600]

end A292600

/-! ## A292600.P4512832875858336084

`xor(floor(n/2), a(floor(n/2)))` with `a(0)=0`
-/

namespace A292600.P4512832875858336084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.xor ⌊(n : ℚ) / 2⌋ (a ⌊(n : ℚ) / 2⌋.toNat)

end

end A292600.P4512832875858336084

namespace A292600

/-- `xor(floor(n/2), a(floor(n/2)))` -/
def P4512832875858336084.Spec : Prop :=
  ∀ n, P4512832875858336084.a n = A292600 n

end A292600

/-! ## A292600.P1900672156745615370

`n-A292601(n)`
-/

namespace A292600.P1900672156745615370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A292601 n

end

end A292600.P1900672156745615370

namespace A292600

/-- `n-A292601(n)` -/
def P1900672156745615370.Spec : Prop :=
  ∀ n, P1900672156745615370.a n = A292600 n

/-- Found by the tactic `unfold_references`. -/
theorem P1900672156745615370.correct : P1900672156745615370.Spec := by
  sequence_tactic Tactics.unfold_references [A292600] [A292600.P1900672156745615370.a, A292600.P3914548694480041296.a] [A006068, A006068.P433290056721054414.a, A292601, A292601.P906998299720976826.a] {features := []}

end A292600

/-! ## A292600.P14788876983843810450

`xor(n, A006068(n))`
-/

namespace A292600.P14788876983843810450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A006068 n)

end

end A292600.P14788876983843810450

namespace A292600

/-- `xor(n, A006068(n))` -/
def P14788876983843810450.Spec : Prop :=
  ∀ n, P14788876983843810450.a n = A292600 n

end A292600

/-! ## A292600.P2790962501491765687

`floor(A268716(n)/4)`
-/

namespace A292600.P2790962501491765687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A268716 n : ℚ) / 4⌋

end

end A292600.P2790962501491765687

namespace A292600

/-- `floor(A268716(n)/4)` -/
def P2790962501491765687.Spec : Prop :=
  ∀ n, P2790962501491765687.a n = A292600 n

end A292600

/-! ## A292600.P10339551630018170806

`xor(n, A286546(n)+n)`
-/

namespace A292600.P10339551630018170806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A286546 n + (n : ℤ))

end

end A292600.P10339551630018170806

namespace A292600

/-- `xor(n, A286546(n)+n)` -/
def P10339551630018170806.Spec : Prop :=
  ∀ n, P10339551630018170806.a n = A292600 n

end A292600

/-! ## A292600.P15515902996680091327

`xor(n, A066194(n+1)-1)`
-/

namespace A292600.P15515902996680091327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A066194 (n + 1) - 1)

end

end A292600.P15515902996680091327

namespace A292600

/-- `xor(n, A066194(n+1)-1)` -/
def P15515902996680091327.Spec : Prop :=
  ∀ n, P15515902996680091327.a n = A292600 n

end A292600

/-! ## A292600.P17708939320100931585

`A268716(A004526(n))/2`
-/

namespace A292600.P17708939320100931585
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A268716 (A004526 n).toNat : ℚ) / 2

end

end A292600.P17708939320100931585

namespace A292600

/-- `A268716(A004526(n))/2` -/
def P17708939320100931585.Spec : Prop :=
  ∀ n, P17708939320100931585.a n = (A292600 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17708939320100931585.correct : P17708939320100931585.Spec := by
  sequence_tactic Tactics.unfold_references [A292600] [A292600.P17708939320100931585.a, A292600.P3914548694480041296.a] [A004526, A004526.P10084182425416171735.a, A006068, A006068.P433290056721054414.a, A268716, A268716.P9381113325776133009.a] {features := []}

end A292600

/-! ## A292600.P15763781662142858097

`n-A265263(A006257(n))`
-/

namespace A292600.P15763781662142858097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A265263 (A006257 n).toNat

end

end A292600.P15763781662142858097

namespace A292600

/-- `n-A265263(A006257(n))` -/
def P15763781662142858097.Spec : Prop :=
  ∀ n, P15763781662142858097.a n = A292600 n

end A292600

/-! ## A292600.P17948220291291797469

`xor(n, A003188(A064707(n)))`
-/

namespace A292600.P17948220291291797469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A003188 (A064707 n).toNat)

end

end A292600.P17948220291291797469

namespace A292600

/-- `xor(n, A003188(A064707(n)))` -/
def P17948220291291797469.Spec : Prop :=
  ∀ n, P17948220291291797469.a n = A292600 n

end A292600

/-! ## A292600.P12415287773308208268

`xor(A165199(n), A180200(n))`
-/

namespace A292600.P12415287773308208268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A165199 n) (A180200 n)

end

end A292600.P12415287773308208268

namespace A292600

/-- `xor(A165199(n), A180200(n))` -/
def P12415287773308208268.Spec : Prop :=
  ∀ n, P12415287773308208268.a n = A292600 n

end A292600

/-! ## A292600.P1794106566370700097

`A233279(A063946(floor(n/2)))`
-/

namespace A292600.P1794106566370700097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233279 (A063946 ⌊(n : ℚ) / 2⌋.toNat).toNat

end

end A292600.P1794106566370700097

namespace A292600

/-- `A233279(A063946(floor(n/2)))` -/
def P1794106566370700097.Spec : Prop :=
  ∀ n, P1794106566370700097.a n = A292600 n

end A292600

/-! ## A292600.P16902134219025249133

`A193231(floor(A193231(n)/2))`
-/

namespace A292600.P16902134219025249133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193231 ⌊(A193231 n : ℚ) / 2⌋.toNat

end

end A292600.P16902134219025249133

namespace A292600

/-- `A193231(floor(A193231(n)/2))` -/
def P16902134219025249133.Spec : Prop :=
  ∀ n, P16902134219025249133.a n = A292600 n

end A292600

/-! ## A292600.P16095271204003929320

`A234612(floor(A234612(n)/2))`
-/

namespace A292600.P16095271204003929320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234612 ⌊(A234612 n : ℚ) / 2⌋.toNat

end

end A292600.P16095271204003929320

namespace A292600

/-- `A234612(floor(A234612(n)/2))` -/
def P16095271204003929320.Spec : Prop :=
  ∀ n, P16095271204003929320.a n = A292600 n

end A292600

/-! ## A292600.P4988237976550372977

`abs(A104895(n)+A010060(n))`
-/

namespace A292600.P4988237976550372977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A104895 n + A010060 n|

end

end A292600.P4988237976550372977

namespace A292600

/-- `abs(A104895(n)+A010060(n))` -/
def P4988237976550372977.Spec : Prop :=
  ∀ n, P4988237976550372977.a n = A292600 n

end A292600

/-! ## A292600.P74226560803360953

`A268716(A008619(n)-1)/2`
-/

namespace A292600.P74226560803360953
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A268716 (A008619 n - 1).toNat : ℚ) / 2

end

end A292600.P74226560803360953

namespace A292600

/-- `A268716(A008619(n)-1)/2` -/
def P74226560803360953.Spec : Prop :=
  ∀ n, P74226560803360953.a n = (A292600 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P74226560803360953.correct : P74226560803360953.Spec := by
  sequence_tactic Tactics.unfold_references [A292600] [A292600.P74226560803360953.a, A292600.P3914548694480041296.a] [A006068, A006068.P433290056721054414.a, A008619, A008619.P16053834178911111118.a, A268716, A268716.P9381113325776133009.a] {features := []}

end A292600

/-! ## A292600.P17472124429487537633

`(A006068(n)-A010060(n))/2`
-/

namespace A292600.P17472124429487537633
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006068 n - A010060 n : ℚ) / 2

end

end A292600.P17472124429487537633

namespace A292600

/-- `(A006068(n)-A010060(n))/2` -/
def P17472124429487537633.Spec : Prop :=
  ∀ n, P17472124429487537633.a n = (A292600 n : ℚ)

end A292600

/-! ## A292600.P15589882826744333212

`n-and(A006068(n), A006257(n))`
-/

namespace A292600.P15589882826744333212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.land (A006068 n) (A006257 n)

end

end A292600.P15589882826744333212

namespace A292600

/-- `n-and(A006068(n), A006257(n))` -/
def P15589882826744333212.Spec : Prop :=
  ∀ n, P15589882826744333212.a n = A292600 n

end A292600

/-! ## A292600.P14065895688345378624

`n-and(A006068(n), A267872(n))`
-/

namespace A292600.P14065895688345378624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.land (A006068 n) (A267872 n)

end

end A292600.P14065895688345378624

namespace A292600

/-- `n-and(A006068(n), A267872(n))` -/
def P14065895688345378624.Spec : Prop :=
  ∀ n, P14065895688345378624.a n = A292600 n

end A292600

/-! ## A292600.P11834689941747833690

`xor(n, xor(A005187(n), A283999(n)))`
-/

namespace A292600.P11834689941747833690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (Int.xor (A005187 n) (A283999 n))

end

end A292600.P11834689941747833690

namespace A292600

/-- `xor(n, xor(A005187(n), A283999(n)))` -/
def P11834689941747833690.Spec : Prop :=
  ∀ n, P11834689941747833690.a n = A292600 n

end A292600

/-!
# A292601: a(n) = n - A292600(n).

The programs for A292601, the canonical program `A292601.P906998299720976826` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292601 has offset 0).

The definition of A292601 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n-A292600(n)` (program `A292601.P906998299720976826`, by `A292601.P906998299720976826.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A292601.P906998299720976826

`n-A292600(n)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A292601

/-- `n-A292600(n)` -/
def P906998299720976826.Spec : Prop :=
  ∀ n, P906998299720976826.a n = A292601 n

theorem P906998299720976826.correct : P906998299720976826.Spec := by
  intro n
  simp only [A292601]

end A292601

/-! ## A292601.P3751057029100047857

`n-A006068(floor(n/2))`
-/

namespace A292601.P3751057029100047857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A006068 ⌊(n : ℚ) / 2⌋.toNat

end

end A292601.P3751057029100047857

namespace A292601

/-- `n-A006068(floor(n/2))` -/
def P3751057029100047857.Spec : Prop :=
  ∀ n, P3751057029100047857.a n = A292601 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3751057029100047857.correct : P3751057029100047857.Spec := by
  sequence_tactic Tactics.offset_window_closers [A292601] [A292601.P3751057029100047857.a, A292601.P906998299720976826.a] []

end A292601

/-! ## A292601.P5086399975878462673

`and(2*n+1, a(and(n, n-1))-(2*n+1))` with `a(0)=0`
-/

namespace A292601.P5086399975878462673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.land (2 * n + 1 : ℤ) (a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat - (2 * n + 1 : ℤ))

end

end A292601.P5086399975878462673

namespace A292601

/-- `and(2*n+1, a(and(n, n-1))-(2*n+1))` -/
def P5086399975878462673.Spec : Prop :=
  ∀ n, P5086399975878462673.a n = A292601 n

end A292601

/-! ## A292601.P14113075937635556

`n-xor(n, A006068(n))`
-/

namespace A292601.P14113075937635556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.xor (n : ℤ) (A006068 n)

end

end A292601.P14113075937635556

namespace A292601

/-- `n-xor(n, A006068(n))` -/
def P14113075937635556.Spec : Prop :=
  ∀ n, P14113075937635556.a n = A292601 n

end A292601

/-! ## A292601.P4164708305657655144

`ceil((n-A286546(n))/2)`
-/

namespace A292601.P4164708305657655144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℤ) - A286546 n : ℚ) / 2⌉

end

end A292601.P4164708305657655144

namespace A292601

/-- `ceil((n-A286546(n))/2)` -/
def P4164708305657655144.Spec : Prop :=
  ∀ n, P4164708305657655144.a n = A292601 n

end A292601

/-! ## A292601.P8367036596543047201

`A265263(A006257(n))`
-/

namespace A292601.P8367036596543047201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265263 (A006257 n).toNat

end

end A292601.P8367036596543047201

namespace A292601

/-- `A265263(A006257(n))` -/
def P8367036596543047201.Spec : Prop :=
  ∀ n, P8367036596543047201.a n = A292601 n

end A292601

/-! ## A292601.P11090323418832073547

`and(A006068(n), A006257(n))`
-/

namespace A292601.P11090323418832073547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006068 n) (A006257 n)

end

end A292601.P11090323418832073547

namespace A292601

/-- `and(A006068(n), A006257(n))` -/
def P11090323418832073547.Spec : Prop :=
  ∀ n, P11090323418832073547.a n = A292601 n

end A292601

/-! ## A292601.P7342023175464891649

`and(A006068(n), A267872(n))`
-/

namespace A292601.P7342023175464891649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006068 n) (A267872 n)

end

end A292601.P7342023175464891649

namespace A292601

/-- `and(A006068(n), A267872(n))` -/
def P7342023175464891649.Spec : Prop :=
  ∀ n, P7342023175464891649.a n = A292601 n

end A292601

/-! ## A292601.P17155006625657474627

`A286548(1-A286546(n)+n)`
-/

namespace A292601.P17155006625657474627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286548 (1 - A286546 n + (n : ℤ)).toNat

end

end A292601.P17155006625657474627

namespace A292601

/-- `A286548(1-A286546(n)+n)` -/
def P17155006625657474627.Spec : Prop :=
  ∀ n, P17155006625657474627.a n = A292601 n

end A292601

/-! ## A292601.P10204212708340756912

`and(A001969(n+1), A006068(n))`
-/

namespace A292601.P10204212708340756912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001969 (n + 1)) (A006068 n)

end

end A292601.P10204212708340756912

namespace A292601

/-- `and(A001969(n+1), A006068(n))` -/
def P10204212708340756912.Spec : Prop :=
  ∀ n, P10204212708340756912.a n = A292601 n

end A292601

/-! ## A292601.P10242678556842159969

`and(A005843(n)+1, A006068(n))`
-/

namespace A292601.P10242678556842159969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005843 n + 1) (A006068 n)

end

end A292601.P10242678556842159969

namespace A292601

/-- `and(A005843(n)+1, A006068(n))` -/
def P10242678556842159969.Spec : Prop :=
  ∀ n, P10242678556842159969.a n = A292601 n

end A292601

/-! ## A292601.P17967596913933801263

`and(A006068(n), A080565(n+1))`
-/

namespace A292601.P17967596913933801263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006068 n) (A080565 (n + 1))

end

end A292601.P17967596913933801263

namespace A292601

/-- `and(A006068(n), A080565(n+1))` -/
def P17967596913933801263.Spec : Prop :=
  ∀ n, P17967596913933801263.a n = A292601 n

end A292601

/-! ## A292601.P15561255599535375072

`and(A006068(n), A317439(n+1))`
-/

namespace A292601.P15561255599535375072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006068 n) (A317439 (n + 1))

end

end A292601.P15561255599535375072

namespace A292601

/-- `and(A006068(n), A317439(n+1))` -/
def P15561255599535375072.Spec : Prop :=
  ∀ n, P15561255599535375072.a n = A292601 n

end A292601

/-! ## A292601.P5573582326108898584

`and(A006068(n), A346304(n+1))`
-/

namespace A292601.P5573582326108898584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006068 n) (A346304 (n + 1))

end

end A292601.P5573582326108898584

namespace A292601

/-- `and(A006068(n), A346304(n+1))` -/
def P5573582326108898584.Spec : Prop :=
  ∀ n, P5573582326108898584.a n = A292601 n

end A292601

/-! ## A292601.P8462504867042589348

`A001969(n+1)-2*A265263(n)`
-/

namespace A292601.P8462504867042589348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001969 (n + 1) - 2 * A265263 n

end

end A292601.P8462504867042589348

namespace A292601

/-- `A001969(n+1)-2*A265263(n)` -/
def P8462504867042589348.Spec : Prop :=
  ∀ n, P8462504867042589348.a n = A292601 n

end A292601

/-! ## A292601.P5467043462758223338

`A265263(n)+A265263(n)-A006068(n)`
-/

namespace A292601.P5467043462758223338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265263 n + (A265263 n - A006068 n)

end

end A292601.P5467043462758223338

namespace A292601

/-- `A265263(n)+A265263(n)-A006068(n)` -/
def P5467043462758223338.Spec : Prop :=
  ∀ n, P5467043462758223338.a n = A292601 n

end A292601

/-! ## A292601.P5353535836660707256

`and(2*n+1, A292600(2*n))`
-/

namespace A292601.P5353535836660707256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (2 * n + 1 : ℤ) (A292600 (2 * n))

end

end A292601.P5353535836660707256

namespace A292601

/-- `and(2*n+1, A292600(2*n))` -/
def P5353535836660707256.Spec : Prop :=
  ∀ n, P5353535836660707256.a n = A292601 n

end A292601

/-! ## A292601.P11189221168590752156

`A229763(A006068(n))`
-/

namespace A292601.P11189221168590752156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229763 (A006068 n).toNat

end

end A292601.P11189221168590752156

namespace A292601

/-- `A229763(A006068(n))` -/
def P11189221168590752156.Spec : Prop :=
  ∀ n, P11189221168590752156.a n = A292601 n

end A292601

/-! ## A292601.P800164657073140395

`and(A006068(n), A105888(n+1))`
-/

namespace A292601.P800164657073140395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006068 n) (A105888 (n + 1))

end

end A292601.P800164657073140395

namespace A292601

/-- `and(A006068(n), A105888(n+1))` -/
def P800164657073140395.Spec : Prop :=
  ∀ n, P800164657073140395.a n = A292601 n

end A292601

/-! ## A292601.P16749886048365658569

`n-A193231(A004526(A193231(n)))`
-/

namespace A292601.P16749886048365658569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A193231 (A004526 (A193231 n).toNat).toNat

end

end A292601.P16749886048365658569

namespace A292601

/-- `n-A193231(A004526(A193231(n)))` -/
def P16749886048365658569.Spec : Prop :=
  ∀ n, P16749886048365658569.a n = A292601 n

end A292601

/-!
# A292602: a(n) = floor(A005940(1+n)/4).

The programs for A292602, the canonical program `A292602.P11848715388523311559` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292602 has offset 0).

The definition of A292602 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292602.P11848715388523311559

`floor(A005940(1+n)/4)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A292602

/-- `floor(A005940(1+n)/4)` -/
def P11848715388523311559.Spec : Prop :=
  ∀ n, P11848715388523311559.a n = A292602 n

theorem P11848715388523311559.correct : P11848715388523311559.Spec := by
  intro n
  simp only [A292602]

end A292602

/-! ## A292602.P3120243931448560551

`A002265(A005940(1+n))`
-/

namespace A292602.P3120243931448560551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A005940 (1 + n)).toNat

end

end A292602.P3120243931448560551

namespace A292602

/-- `A002265(A005940(1+n))` -/
def P3120243931448560551.Spec : Prop :=
  ∀ n, P3120243931448560551.a n = A292602 n

end A292602

/-! ## A292602.P2542546457574228079

`ceil((A005940(n+1)-3)/4)`
-/

namespace A292602.P2542546457574228079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A005940 (n + 1) - 3 : ℚ) / 4⌉

end

end A292602.P2542546457574228079

namespace A292602

/-- `ceil((A005940(n+1)-3)/4)` -/
def P2542546457574228079.Spec : Prop :=
  ∀ n, P2542546457574228079.a n = A292602 n

/-- Found by the tactic `floor_residues`. -/
theorem P2542546457574228079.correct : P2542546457574228079.Spec := by
  sequence_tactic Tactics.floor_residues [A292602] [A292602.P2542546457574228079.a, A292602.P11848715388523311559.a] []

end A292602

/-! ## A292602.P6293190611186030485

`(A005940(n+1)-A292603(n))/4`
-/

namespace A292602.P6293190611186030485
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005940 (n + 1) - A292603 n : ℚ) / 4

end

end A292602.P6293190611186030485

namespace A292602

/-- `(A005940(n+1)-A292603(n))/4` -/
def P6293190611186030485.Spec : Prop :=
  ∀ n, P6293190611186030485.a n = (A292602 n : ℚ)

end A292602

/-! ## A292602.P1873559418037645649

`floor((A324641(n+1)-A324640(n+1))/4)`
-/

namespace A292602.P1873559418037645649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A324641 (n + 1) - A324640 (n + 1) : ℚ) / 4⌋

end

end A292602.P1873559418037645649

namespace A292602

/-- `floor((A324641(n+1)-A324640(n+1))/4)` -/
def P1873559418037645649.Spec : Prop :=
  ∀ n, P1873559418037645649.a n = A292602 n

end A292602

/-! ## A292602.P15901830299421264820

`floor(A340364(n+1)/4*A340365(n+1))`
-/

namespace A292602.P15901830299421264820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A340364 (n + 1) : ℚ) / 4 * (A340365 (n + 1) : ℚ)⌋

end

end A292602.P15901830299421264820

namespace A292602

/-- `floor(A340364(n+1)/4*A340365(n+1))` -/
def P15901830299421264820.Spec : Prop :=
  ∀ n, P15901830299421264820.a n = A292602 n

end A292602

/-! ## A292602.P13845456119450914126

`floor(A243353(A006068(n))/4)`
-/

namespace A292602.P13845456119450914126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A243353 (A006068 n).toNat : ℚ) / 4⌋

end

end A292602.P13845456119450914126

namespace A292602

/-- `floor(A243353(A006068(n))/4)` -/
def P13845456119450914126.Spec : Prop :=
  ∀ n, P13845456119450914126.a n = A292602 n

end A292602

/-! ## A292602.P7043041252205688515

`floor(A250246(A252753(n))/4)`
-/

namespace A292602.P7043041252205688515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A250246 (A252753 n).toNat : ℚ) / 4⌋

end

end A292602.P7043041252205688515

namespace A292602

/-- `floor(A250246(A252753(n))/4)` -/
def P7043041252205688515.Spec : Prop :=
  ∀ n, P7043041252205688515.a n = A292602 n

end A292602

/-! ## A292602.P2381392958991824035

`floor(A332808(A332815(n))/4)`
-/

namespace A292602.P2381392958991824035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A332808 (A332815 n).toNat : ℚ) / 4⌋

end

end A292602.P2381392958991824035

namespace A292602

/-- `floor(A332808(A332815(n))/4)` -/
def P2381392958991824035.Spec : Prop :=
  ∀ n, P2381392958991824035.a n = A292602 n

end A292602

/-! ## A292602.P7295952042381218496

`A110657(or(1, or(2, A005940(n+1))))`
-/

namespace A292602.P7295952042381218496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110657 (Int.lor 1 (Int.lor 2 (A005940 (n + 1)))).toNat

end

end A292602.P7295952042381218496

namespace A292602

/-- `A110657(or(1, or(2, A005940(n+1))))` -/
def P7295952042381218496.Spec : Prop :=
  ∀ n, P7295952042381218496.a n = A292602 n

end A292602

/-! ## A292602.P5593345187054159468

`A005940(n+1)-A057353(A005940(n+1)+1)`
-/

namespace A292602.P5593345187054159468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1) - A057353 (A005940 (n + 1) + 1).toNat

end

end A292602.P5593345187054159468

namespace A292602

/-- `A005940(n+1)-A057353(A005940(n+1)+1)` -/
def P5593345187054159468.Spec : Prop :=
  ∀ n, P5593345187054159468.a n = A292602 n

end A292602

/-! ## A292602.P7732882136564708403

`floor(A064216(A244154(n))/4)`
-/

namespace A292602.P7732882136564708403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A064216 (A244154 n).toNat : ℚ) / 4⌋

end

end A292602.P7732882136564708403

namespace A292602

/-- `floor(A064216(A244154(n))/4)` -/
def P7732882136564708403.Spec : Prop :=
  ∀ n, P7732882136564708403.a n = A292602 n

end A292602

/-!
# A292603: Doudna-tree reduced modulo 4: a(n) = A005940(1+n) mod 4.

The programs for A292603, the canonical program `A292603.P8221727905357131004` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292603 has offset 0).

The definition of A292603 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292603.P8221727905357131004

`A005940(1+n)%4`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A292603

/-- `A005940(1+n)%4` -/
def P8221727905357131004.Spec : Prop :=
  ∀ n, P8221727905357131004.a n = A292603 n

theorem P8221727905357131004.correct : P8221727905357131004.Spec := by
  intro n
  simp only [A292603]

end A292603

/-! ## A292603.P8169406784297346491

`A010873(A005940(1+n))`
-/

namespace A292603.P8169406784297346491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A005940 (1 + n)).toNat

end

end A292603.P8169406784297346491

namespace A292603

/-- `A010873(A005940(1+n))` -/
def P8169406784297346491.Spec : Prop :=
  ∀ n, P8169406784297346491.a n = A292603 n

end A292603

/-! ## A292603.P10338157798354807690

`and(3, A005940(n+1))`
-/

namespace A292603.P10338157798354807690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (A005940 (n + 1))

end

end A292603.P10338157798354807690

namespace A292603

/-- `and(3, A005940(n+1))` -/
def P10338157798354807690.Spec : Prop :=
  ∀ n, P10338157798354807690.a n = A292603 n

end A292603

/-! ## A292603.P12724741721682446456

`(A364499(n+1)+1+n)%4`
-/

namespace A292603.P12724741721682446456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A364499 (n + 1) + 1 + (n : ℤ)) 4

end

end A292603.P12724741721682446456

namespace A292603

/-- `(A364499(n+1)+1+n)%4` -/
def P12724741721682446456.Spec : Prop :=
  ∀ n, P12724741721682446456.a n = A292603 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12724741721682446456.correct : P12724741721682446456.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292603] [A292603.P12724741721682446456.a, A292603.P8221727905357131004.a] [A005940, A005940.P5942875842694471387.a, A364499, A364499.P16700739225751135008.a, A122111, A122111.P18124015185857335041.a, A253563, A253563.P8520361847049590329.a, A003557, A003557.P6364735403900941810.a, A057335, A057335.P1378643245781663048.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A105560, A105560.P10934841406439867276.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000120, A000120.P2816527436160941581.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008578, A008578.P3639467937083264764.a]

end A292603

/-! ## A292603.P6046885273171089963

`and(3, A364499(1+n)+n+1)`
-/

namespace A292603.P6046885273171089963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (A364499 (1 + n) + (n + 1 : ℤ))

end

end A292603.P6046885273171089963

namespace A292603

/-- `and(3, A364499(1+n)+n+1)` -/
def P6046885273171089963.Spec : Prop :=
  ∀ n, P6046885273171089963.a n = A292603 n

end A292603

/-! ## A292603.P12208207829409577228

`(A324394(n)*A324395(n))%4`
-/

namespace A292603.P12208207829409577228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A324394 n * A324395 n) 4

end

end A292603.P12208207829409577228

namespace A292603

/-- `(A324394(n)*A324395(n))%4` -/
def P12208207829409577228.Spec : Prop :=
  ∀ n, P12208207829409577228.a n = A292603 n

end A292603

/-! ## A292603.P11910551947893380079

`A243353(A006068(n))%4`
-/

namespace A292603.P11910551947893380079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A243353 (A006068 n).toNat) 4

end

end A292603.P11910551947893380079

namespace A292603

/-- `A243353(A006068(n))%4` -/
def P11910551947893380079.Spec : Prop :=
  ∀ n, P11910551947893380079.a n = A292603 n

end A292603

/-! ## A292603.P3208048216428416360

`A292602(4*n+3)%4`
-/

namespace A292603.P3208048216428416360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A292602 (4 * n + 3)) 4

end

end A292603.P3208048216428416360

namespace A292603

/-- `A292602(4*n+3)%4` -/
def P3208048216428416360.Spec : Prop :=
  ∀ n, P3208048216428416360.a n = A292603 n

end A292603

/-! ## A292603.P8424245239994822474

`(A337375(2*n)*A337377(2*n))%4`
-/

namespace A292603.P8424245239994822474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A337375 (2 * n) * A337377 (2 * n)) 4

end

end A292603.P8424245239994822474

namespace A292603

/-- `(A337375(2*n)*A337377(2*n))%4` -/
def P8424245239994822474.Spec : Prop :=
  ∀ n, P8424245239994822474.a n = A292603 n

end A292603

/-! ## A292603.P15317328108242202780

`A336124(A253563(n))`
-/

namespace A292603.P15317328108242202780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336124 (A253563 n).toNat

end

end A292603.P15317328108242202780

namespace A292603

/-- `A336124(A253563(n))` -/
def P15317328108242202780.Spec : Prop :=
  ∀ n, P15317328108242202780.a n = A292603 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15317328108242202780.correct : P15317328108242202780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292603] [A292603.P15317328108242202780.a, A292603.P8221727905357131004.a] [A005940, A005940.P5942875842694471387.a, A253563, A253563.P8520361847049590329.a, A336124, A336124.P6915487108402061146.a, A003557, A003557.P6364735403900941810.a, A057335, A057335.P1378643245781663048.a, A122111, A122111.P18124015185857335041.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000120, A000120.P2816527436160941581.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A105560, A105560.P10934841406439867276.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A005187, A005187.P3874015513960485494.a, A008578, A008578.P3639467937083264764.a]

end A292603

/-!
# A292604: Triangle read by rows, coefficients of generalized Eulerian polynomials F_{2}(x).

The programs for A292604, there is no canonical definition to state claims against.
-/

/-! ## A292604.P14861552435268163259

`A324609(n^A293960(n+1))`
-/

namespace A292604.P14861552435268163259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324609 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A293960 (n + 1) : ℤ))).toNat

end

end A292604.P14861552435268163259

/-! ## A292604.P13969046658606197629

`A324609(n)^A099557(A125053(n))`
-/

namespace A292604.P13969046658606197629
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324609 n : ℚ) ^ (A099557 (A125053 n).toNat : ℤ)

end

end A292604.P13969046658606197629

/-!
# A292605: Triangle read by rows, coefficients of generalized Eulerian polynomials F_{3;n}(x).

The programs for A292605, there is no canonical definition to state claims against.
-/

/-! ## A292605.P15396847698505216638

`A217830(A228832(n+1))*A290460(n)`
-/

namespace A292605.P15396847698505216638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217830 (A228832 (n + 1)).toNat * A290460 n

end

end A292605.P15396847698505216638

/-!
# A292607: Alternating rows sums of A292606.

The programs for A292607, there is no canonical definition to state claims against.
-/

/-! ## A292607.P5676692341573554804

`A008775(n)/2^n`
-/

namespace A292607.P5676692341573554804
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008775 n : ℚ) / (2 ^ n : ℚ)

end

end A292607.P5676692341573554804

/-!
# A292608: a(n) = 2*n + 1 + valuation(n, 2) with valuation(n, 2) = A007814(n).

The programs for A292608, the canonical program `A292608.P4409918495392709001` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292608 has offset 1).

The definition of A292608 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n+1)+1+val(n+1, 2)` (program `A292608.P4409918495392709001`, by `A292608.P4409918495392709001.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A292608.P4409918495392709001

`2*(n+1)+1+val(n+1, 2)`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292608

/-- `2*(n+1)+1+val(n+1, 2)` -/
def P4409918495392709001.Spec : Prop :=
  ∀ n, (P4409918495392709001.a n : ℤ) = A292608 (n + 1)

theorem P4409918495392709001.correct : P4409918495392709001.Spec := by
  intro n
  simp only [A292608, Nat.add_sub_cancel]

end A292608

/-! ## A292608.P18308950250692071333

`∑[Δ[∑{e}[xor(n, -n), #]]+2]`
-/

namespace A292608.P18308950250692071333
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292608.P18308950250692071333

namespace A292608

/-- `∑[Δ[∑{e}[xor(n, -n), #]]+2]` -/
def P18308950250692071333.Spec : Prop :=
  ∀ n, P18308950250692071333.a n = A292608 (n + 1)

end A292608

/-! ## A292608.P12810638299631657132

`val(1+n, 2)+2*n+3`
-/

namespace A292608.P12810638299631657132
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 + n) 2 + (2 * n + 3)

end

end A292608.P12810638299631657132

namespace A292608

/-- `val(1+n, 2)+2*n+3` -/
def P12810638299631657132.Spec : Prop :=
  ∀ n, (P12810638299631657132.a n : ℤ) = A292608 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P12810638299631657132.correct : P12810638299631657132.Spec := by
  sequence_tactic Tactics.unfold_ring [A292608] [A292608.P12810638299631657132.a, A292608.P4409918495392709001.a] []

end A292608

/-! ## A292608.P708571312499427535

`val(1+n, 2)+n+3+n`
-/

namespace A292608.P708571312499427535
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 + n) 2 + (n + 3) + n

end

end A292608.P708571312499427535

namespace A292608

/-- `val(1+n, 2)+n+3+n` -/
def P708571312499427535.Spec : Prop :=
  ∀ n, (P708571312499427535.a n : ℤ) = A292608 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P708571312499427535.correct : P708571312499427535.Spec := by
  sequence_tactic Tactics.unfold_ring [A292608] [A292608.P708571312499427535.a, A292608.P4409918495392709001.a] []

end A292608

/-! ## A292608.P9906042894474394265

`∑[Δ[a(∑[n]%n)+1]+2]` with `a(0)=2`
-/

namespace A292608.P9906042894474394265
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f2 =>
  f2 ((∑ j ∈ Finset.range (n + 1), f3 j) % n) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292608.P9906042894474394265

namespace A292608

/-- `∑[Δ[a(∑[n]%n)+1]+2]` -/
def P9906042894474394265.Spec : Prop :=
  ∀ n, P9906042894474394265.a n = A292608 (n + 1)

end A292608

/-! ## A292608.P6826755800393707932

`floor(log2(xor(n, n+1)))+2*n+3`
-/

namespace A292608.P6826755800393707932
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (Nat.xor n (n + 1)) + (2 * n + 3)

end

end A292608.P6826755800393707932

namespace A292608

/-- `floor(log2(xor(n, n+1)))+2*n+3` -/
def P6826755800393707932.Spec : Prop :=
  ∀ n, (P6826755800393707932.a n : ℤ) = A292608 (n + 1)

end A292608

/-! ## A292608.P1860748609445236963

`log2(xor(n, n+1)+1)+2*(n+1)`
-/

namespace A292608.P1860748609445236963
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.xor n (n + 1) + 1 : ℝ) + (2 * (n + 1) : ℝ)

end

end A292608.P1860748609445236963

namespace A292608

/-- `log2(xor(n, n+1)+1)+2*(n+1)` -/
def P1860748609445236963.Spec : Prop :=
  ∀ n, P1860748609445236963.a n = (A292608 (n + 1) : ℝ)

end A292608

/-! ## A292608.P5778819932079997873

`2*n+log2(and(n+1, -(n+1)))+3`
-/

namespace A292608.P5778819932079997873
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 * n : ℝ) + (Real.logb 2 (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℝ) + 3)

end

end A292608.P5778819932079997873

namespace A292608

/-- `2*n+log2(and(n+1, -(n+1)))+3` -/
def P5778819932079997873.Spec : Prop :=
  ∀ n, P5778819932079997873.a n = (A292608 (n + 1) : ℝ)

end A292608

/-! ## A292608.P8196428584634709197

`A085058(n)+Δ[n²]`
-/

namespace A292608.P8196428584634709197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085058 n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A292608.P8196428584634709197

namespace A292608

/-- `A085058(n)+Δ[n²]` -/
def P8196428584634709197.Spec : Prop :=
  ∀ n, P8196428584634709197.a n = A292608 (n + 1)

end A292608

/-! ## A292608.P12266222644495024955

`A090739(n+1)+2*n`
-/

namespace A292608.P12266222644495024955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090739 (n + 1) + (2 * n : ℤ)

end

end A292608.P12266222644495024955

namespace A292608

/-- `A090739(n+1)+2*n` -/
def P12266222644495024955.Spec : Prop :=
  ∀ n, P12266222644495024955.a n = A292608 (n + 1)

end A292608

/-! ## A292608.P12917097339254780080

`Δ[A011371(n)+(n+1)²]`
-/

namespace A292608.P12917097339254780080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 n + ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A292608.P12917097339254780080

namespace A292608

/-- `Δ[A011371(n)+(n+1)²]` -/
def P12917097339254780080.Spec : Prop :=
  ∀ n, P12917097339254780080.a n = A292608 (n + 1)

end A292608

/-! ## A292608.P3080624406218263075

`A001511(n+1)+2*(n+1)`
-/

namespace A292608.P3080624406218263075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 1) + (2 * (n + 1) : ℤ)

end

end A292608.P3080624406218263075

namespace A292608

/-- `A001511(n+1)+2*(n+1)` -/
def P3080624406218263075.Spec : Prop :=
  ∀ n, P3080624406218263075.a n = A292608 (n + 1)

end A292608

/-! ## A292608.P15300107500050424154

`A089080(n+2)+2*n+1`
-/

namespace A292608.P15300107500050424154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089080 (n + 2) + (2 * n + 1 : ℤ)

end

end A292608.P15300107500050424154

namespace A292608

/-- `A089080(n+2)+2*n+1` -/
def P15300107500050424154.Spec : Prop :=
  ∀ n, P15300107500050424154.a n = A292608 (n + 1)

end A292608

/-! ## A292608.P429210442444317368

`A007814(n+1)+2*n+3`
-/

namespace A292608.P429210442444317368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (n + 1) + (2 * n + 3 : ℤ)

end

end A292608.P429210442444317368

namespace A292608

/-- `A007814(n+1)+2*n+3` -/
def P429210442444317368.Spec : Prop :=
  ∀ n, P429210442444317368.a n = A292608 (n + 1)

end A292608

/-! ## A292608.P15668774968423797694

`A317439(n+1)+A085058(n)`
-/

namespace A292608.P15668774968423797694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317439 (n + 1) + A085058 n

end

end A292608.P15668774968423797694

namespace A292608

/-- `A317439(n+1)+A085058(n)` -/
def P15668774968423797694.Spec : Prop :=
  ∀ n, P15668774968423797694.a n = A292608 (n + 1)

end A292608

/-! ## A292608.P16078680869408583229

`A339597(n)+A228367(n+1)`
-/

namespace A292608.P16078680869408583229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339597 n + A228367 (n + 1)

end

end A292608.P16078680869408583229

namespace A292608

/-- `A339597(n)+A228367(n+1)` -/
def P16078680869408583229.Spec : Prop :=
  ∀ n, P16078680869408583229.a n = A292608 (n + 1)

end A292608

/-! ## A292608.P8054172713210037449

`A004767(n)-A101921(n+1)`
-/

namespace A292608.P8054172713210037449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 n - A101921 (n + 1)

end

end A292608.P8054172713210037449

namespace A292608

/-- `A004767(n)-A101921(n+1)` -/
def P8054172713210037449.Spec : Prop :=
  ∀ n, P8054172713210037449.a n = A292608 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8054172713210037449.correct : P8054172713210037449.Spec := by
  sequence_tactic Tactics.unfold_references [A292608] [A292608.P8054172713210037449.a, A292608.P4409918495392709001.a] [A004767, A004767.P13352534504447192883.a, A101921, A101921.P8752601720569857390.a] {features := []}

end A292608

/-! ## A292608.P2434110755119154196

`A120738(n+1)-A005187(n)`
-/

namespace A292608.P2434110755119154196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120738 (n + 1) - A005187 n

end

end A292608.P2434110755119154196

namespace A292608

/-- `A120738(n+1)-A005187(n)` -/
def P2434110755119154196.Spec : Prop :=
  ∀ n, P2434110755119154196.a n = A292608 (n + 1)

end A292608

/-! ## A292608.P6536261561622095287

`A004277(n+1)+A001511(n+1)`
-/

namespace A292608.P6536261561622095287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (n + 1) + A001511 (n + 1)

end

end A292608.P6536261561622095287

namespace A292608

/-- `A004277(n+1)+A001511(n+1)` -/
def P6536261561622095287.Spec : Prop :=
  ∀ n, P6536261561622095287.a n = A292608 (n + 1)

end A292608

/-! ## A292608.P2687974863452151718

`A084432(n+1)+A000265(n+1)`
-/

namespace A292608.P2687974863452151718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084432 (n + 1) + A000265 (n + 1)

end

end A292608.P2687974863452151718

namespace A292608

/-- `A084432(n+1)+A000265(n+1)` -/
def P2687974863452151718.Spec : Prop :=
  ∀ n, P2687974863452151718.a n = A292608 (n + 1)

end A292608

/-!
# A292610: Take 3 triangle numbers, skip 1 triangle number, take 4 triangle numbers, skip 2 triangle numbers, take 5 triangle numbers, skip 3 triangle numbers, ...

The programs for A292610, the canonical program `A292610.P9710991440543673095` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292610 has offset 1).

The definition of A292610 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292610.P9710991440543673095

`A000217(record[A056926(1+n)+n])`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A292610

/-- `A000217(record[A056926(1+n)+n])` -/
def P9710991440543673095.Spec : Prop :=
  ∀ n, P9710991440543673095.a n = A292610 (n + 1)

theorem P9710991440543673095.correct : P9710991440543673095.Spec := by
  intro n
  simp only [A292610, Nat.add_sub_cancel]

end A292610

/-! ## A292610.P15264426373357342507

`A002378(record[A056926(n+1)+n])/2`
-/

namespace A292610.P15264426373357342507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (n + 1) + (n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002378 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat : ℚ) / 2

end

end A292610.P15264426373357342507

namespace A292610

/-- `A002378(record[A056926(n+1)+n])/2` -/
def P15264426373357342507.Spec : Prop :=
  ∀ n, P15264426373357342507.a n = (A292610 (n + 1) : ℚ)

end A292610

/-! ## A292610.P10238139896147935943

`∩[A095869(n+1), A244644(n)]`
-/

namespace A292610.P10238139896147935943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095869 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244644 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292610.P10238139896147935943

namespace A292610

/-- `∩[A095869(n+1), A244644(n)]` -/
def P10238139896147935943.Spec : Prop :=
  ∀ n, (P10238139896147935943.a n : ℤ) = A292610 (n + 1)

end A292610

/-! ## A292610.P12442697699040665039

`eq[A086076(n), A198632(n)]`
-/

namespace A292610.P12442697699040665039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086076 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198632 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A292610.P12442697699040665039

namespace A292610

/-- `eq[A086076(n), A198632(n)]` -/
def P12442697699040665039.Spec : Prop :=
  ∀ n, (P12442697699040665039.a n : ℤ) = A292610 (n + 1)

end A292610

/-! ## A292610.P3146677286475730903

`eq[A065066(n), A216579(n+1)]`
-/

namespace A292610.P3146677286475730903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065066 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216579 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A292610.P3146677286475730903

namespace A292610

/-- `eq[A065066(n), A216579(n+1)]` -/
def P3146677286475730903.Spec : Prop :=
  ∀ n, (P3146677286475730903.a n : ℤ) = A292610 (n + 1)

end A292610

/-!
# A292611: Skip 3 triangle numbers, take 1 triangle number, skip 4 triangle numbers, take 2 triangle numbers, skip 5 triangle numbers, take 3 triangle numbers, ...

The programs for A292611, the canonical program `A292611.P2392908135108116771` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292611 has offset 1).

The definition of A292611 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292611.P2454358576311678085

`C(comp[row(n)²-col(n)], 2)`
-/

namespace A292611.P2454358576311678085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n ^ 2 : ℤ) - (SequenceMachineLib.triCol n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) 2

end

end A292611.P2454358576311678085

namespace A292611

/-- `C(comp[row(n)²-col(n)], 2)` -/
def P2454358576311678085.Spec : Prop :=
  ∀ n, (P2454358576311678085.a n : ℤ) = A292611 (n + 1)

end A292611

/-! ## A292611.P2392908135108116771

`C(A189151(n+1), 2)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A292611

/-- `C(A189151(n+1), 2)` -/
def P2392908135108116771.Spec : Prop :=
  ∀ n, (P2392908135108116771.a n : ℤ) = A292611 (n + 1)

theorem P2392908135108116771.correct : P2392908135108116771.Spec := by
  intro n
  simp only [A292611, Nat.add_sub_cancel]

end A292611

/-! ## A292611.P5965872909959630023

`A000217(A189151(n+1)-1)`
-/

namespace A292611.P5965872909959630023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A189151 (n + 1) - 1).toNat

end

end A292611.P5965872909959630023

namespace A292611

/-- `A000217(A189151(n+1)-1)` -/
def P5965872909959630023.Spec : Prop :=
  ∀ n, P5965872909959630023.a n = A292611 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P5965872909959630023.correct : P5965872909959630023.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A292611] [A292611.P5965872909959630023.a, A292611.P2392908135108116771.a] [A000217, A000217.P10269402890581615239.a, A189151, A189151.P4362739467928619395.a, A061885, A061885.P4567764245783084005.a, A185871, A185871.P8543721373781251179.f1, A185871.P8543721373781251179.a, A057944, A057944.P16851463738746886639.a, A066182, A066182.P14283328038835618653.a, A198954, A198954.P2690440958221023727.a, A003056, A003056.P5318256527314048597.a, A053187, A053187.P5980113714214141663.a]

end A292611

/-! ## A292611.P12734534719271292415

`C(A063657(n+1)+A003057(n+2), 2)`
-/

namespace A292611.P12734534719271292415
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A063657 (n + 1) + A003057 (n + 2)).toNat 2

end

end A292611.P12734534719271292415

namespace A292611

/-- `C(A063657(n+1)+A003057(n+2), 2)` -/
def P12734534719271292415.Spec : Prop :=
  ∀ n, (P12734534719271292415.a n : ℤ) = A292611 (n + 1)

end A292611

/-! ## A292611.P5242241932953525153

`C(A002260(n+1)+(A002024(n+1)+1)², 2)`
-/

namespace A292611.P5242241932953525153
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A002260 (n + 1) + (A002024 (n + 1) + 1) ^ 2).toNat 2

end

end A292611.P5242241932953525153

namespace A292611

/-- `C(A002260(n+1)+(A002024(n+1)+1)², 2)` -/
def P5242241932953525153.Spec : Prop :=
  ∀ n, (P5242241932953525153.a n : ℤ) = A292611 (n + 1)

end A292611

/-! ## A292611.P1677188516784460842

`C(abs(A000217(A003056(n)+3)-4)+3+n, 2)`
-/

namespace A292611.P1677188516784460842
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (|A000217 (A003056 n + 3).toNat - 4| + 3 + (n : ℤ)).toNat 2

end

end A292611.P1677188516784460842

namespace A292611

/-- `C(abs(A000217(A003056(n)+3)-4)+3+n, 2)` -/
def P1677188516784460842.Spec : Prop :=
  ∀ n, (P1677188516784460842.a n : ℤ) = A292611 (n + 1)

end A292611

/-! ## A292611.P10606013737751933636

`C(A004202(comp[∑[n]]), 2)`
-/

namespace A292611.P10606013737751933636
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A004202 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)).toNat 2

end

end A292611.P10606013737751933636

namespace A292611

/-- `C(A004202(comp[∑[n]]), 2)` -/
def P10606013737751933636.Spec : Prop :=
  ∀ n, (P10606013737751933636.a n : ℤ) = A292611 (n + 1)

end A292611

/-! ## A292611.P3860338542288672456

`C(A004736(n+1)+lt[1, A048004(n)]+n, 2)`
-/

namespace A292611.P3860338542288672456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048004 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A004736 (n + 1) + (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + n : ℤ)).toNat 2

end

end A292611.P3860338542288672456

namespace A292611

/-- `C(A004736(n+1)+lt[1, A048004(n)]+n, 2)` -/
def P3860338542288672456.Spec : Prop :=
  ∀ n, (P3860338542288672456.a n : ℤ) = A292611 (n + 1)

end A292611

/-! ## A292611.P2333304423416311456

`C(lt[2, Δ[A133825(n)]], 2)`
-/

namespace A292611.P2333304423416311456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133825 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) 2

end

end A292611.P2333304423416311456

namespace A292611

/-- `C(lt[2, Δ[A133825(n)]], 2)` -/
def P2333304423416311456.Spec : Prop :=
  ∀ n, (P2333304423416311456.a n : ℤ) = A292611 (n + 1)

end A292611

/-! ## A292611.P1858558789935822407

`C(lt[7, Δ[A133823(n)]], 2)`
-/

namespace A292611.P1858558789935822407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133823 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) 2

end

end A292611.P1858558789935822407

namespace A292611

/-- `C(lt[7, Δ[A133823(n)]], 2)` -/
def P1858558789935822407.Spec : Prop :=
  ∀ n, (P1858558789935822407.a n : ℤ) = A292611 (n + 1)

end A292611

/-! ## A292611.P16981552901950007007

`A161680(A189151(n+1))`
-/

namespace A292611.P16981552901950007007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (A189151 (n + 1)).toNat

end

end A292611.P16981552901950007007

namespace A292611

/-- `A161680(A189151(n+1))` -/
def P16981552901950007007.Spec : Prop :=
  ∀ n, P16981552901950007007.a n = A292611 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16981552901950007007.correct : P16981552901950007007.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292611] [A292611.P16981552901950007007.a, A292611.P2392908135108116771.a] [A161680, A161680.P17206074215489759881.a, A189151, A189151.P4362739467928619395.a, A061885, A061885.P4567764245783084005.a, A185871, A185871.P8543721373781251179.f1, A185871.P8543721373781251179.a, A057944, A057944.P16851463738746886639.a, A066182, A066182.P14283328038835618653.a, A198954, A198954.P2690440958221023727.a, A000217, A000217.P10269402890581615239.a, A003056, A003056.P5318256527314048597.a, A053187, A053187.P5980113714214141663.a]

end A292611

/-!
# A292612: a(n) = F(n)^2 + 4*(-1)^n = F(n+3)*F(n-3), where F = A000045.

The programs for A292612, the canonical program `A292612.P16664878150405469067` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292612 has offset 0).

The definition of A292612 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n)²+4*(-1)^n` (program `A292612.P16664878150405469067`, by `A292612.P16664878150405469067.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A292612.P7038783430320472559

`ogf((4-11x+3x^2)/(1-2x-2x^2+x^3))`
-/

namespace A292612.P7038783430320472559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -11, 3] [1, -2, -2, 1] n

end

end A292612.P7038783430320472559

namespace A292612

/-- `ogf((4-11x+3x^2)/(1-2x-2x^2+x^3))` -/
def P7038783430320472559.Spec : Prop :=
  ∀ n, P7038783430320472559.a n = A292612 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7038783430320472559.correct : P7038783430320472559.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292612] [A292612.P7038783430320472559.a, A292612.P16664878150405469067.a] [A000045, A000045.P1633355882836688186.a]

end A292612

/-! ## A292612.P1966131925526790316

`2*a(n-1)+2*a(n-2)-a(n-3)` with `a(0)=4, a(1)=-3, a(2)=5`
-/

namespace A292612.P1966131925526790316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, -3, 5] fun n a =>
  2 * a (n - 1) + 2 * a (n - 2) - a (n - 3)

end

end A292612.P1966131925526790316

namespace A292612

/-- `2*a(n-1)+2*a(n-2)-a(n-3)` -/
def P1966131925526790316.Spec : Prop :=
  ∀ n, P1966131925526790316.a n = A292612 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1966131925526790316.correct : P1966131925526790316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292612] [A292612.P1966131925526790316.a, A292612.P16664878150405469067.a] [A000045, A000045.P1633355882836688186.a]

end A292612

/-! ## A292612.P16664878150405469067

`A000045(n)²+4*(-1)^n`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292612

/-- `A000045(n)²+4*(-1)^n` -/
def P16664878150405469067.Spec : Prop :=
  ∀ n, P16664878150405469067.a n = A292612 n

theorem P16664878150405469067.correct : P16664878150405469067.Spec := by
  intro n
  simp only [A292612]

end A292612

/-! ## A292612.P4110665910856617149

`Δ[A295672(2*n+3)]`
-/

namespace A292612.P4110665910856617149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295672 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A292612.P4110665910856617149

namespace A292612

/-- `Δ[A295672(2*n+3)]` -/
def P4110665910856617149.Spec : Prop :=
  ∀ n, P4110665910856617149.a n = A292612 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4110665910856617149.correct : P4110665910856617149.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292612] [A292612.P4110665910856617149.f1, A292612.P4110665910856617149.a, A292612.P16664878150405469067.a] [A000045, A000045.P1633355882836688186.a, A295672, A295672.P15413690860780717966.a]

end A292612

/-! ## A292612.P7815088606415652376

`A001519(n)-a(n-1)` with `a(0)=4`
-/

namespace A292612.P7815088606415652376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A001519 n - a (n - 1)

end

end A292612.P7815088606415652376

namespace A292612

/-- `A001519(n)-a(n-1)` -/
def P7815088606415652376.Spec : Prop :=
  ∀ n, P7815088606415652376.a n = A292612 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7815088606415652376.correct : P7815088606415652376.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292612] [A292612.P7815088606415652376.a, A292612.P16664878150405469067.a] [A000045, A000045.P1633355882836688186.a, A001519, A001519.P3024448327137573148.a]

end A292612

/-! ## A292612.P9456189127770698418

`A122367(n-1)-a(n-1)` with `a(0)=4`
-/

namespace A292612.P9456189127770698418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A122367 (n - 1) - a (n - 1)

end

end A292612.P9456189127770698418

namespace A292612

/-- `A122367(n-1)-a(n-1)` -/
def P9456189127770698418.Spec : Prop :=
  ∀ n, P9456189127770698418.a n = A292612 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9456189127770698418.correct : P9456189127770698418.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292612] [A292612.P9456189127770698418.a, A292612.P16664878150405469067.a] [A000045, A000045.P1633355882836688186.a, A122367, A122367.P7867433205098725434.a]

end A292612

/-! ## A292612.P16294986660790515462

`A000045(2*n-1)-a(n-1)` with `a(0)=4`
-/

namespace A292612.P16294986660790515462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A000045 (2 * n - 1) - a (n - 1)

end

end A292612.P16294986660790515462

namespace A292612

/-- `A000045(2*n-1)-a(n-1)` -/
def P16294986660790515462.Spec : Prop :=
  ∀ n, P16294986660790515462.a n = A292612 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16294986660790515462.correct : P16294986660790515462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292612] [A292612.P16294986660790515462.a, A292612.P16664878150405469067.a] [A000045, A000045.P1633355882836688186.a]

end A292612

/-! ## A292612.P206802878466819027

`∑[A000045(abs(n-2+n))]-a(n-1)` with `a(0)=4`
-/

namespace A292612.P206802878466819027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 |(n : ℤ) - 2 + (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A292612.P206802878466819027

namespace A292612

/-- `∑[A000045(abs(n-2+n))]-a(n-1)` -/
def P206802878466819027.Spec : Prop :=
  ∀ n, P206802878466819027.a n = A292612 n

end A292612

/-! ## A292612.P3394506212126974375

`Δ[-A152163(n)]*A020695(n)`
-/

namespace A292612.P3394506212126974375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A152163 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A020695 n

end

end A292612.P3394506212126974375

namespace A292612

/-- `Δ[-A152163(n)]*A020695(n)` -/
def P3394506212126974375.Spec : Prop :=
  ∀ n, P3394506212126974375.a n = A292612 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3394506212126974375.correct : P3394506212126974375.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292612] [A292612.P3394506212126974375.f1, A292612.P3394506212126974375.a, A292612.P16664878150405469067.a] [A000045, A000045.P1633355882836688186.a, A020695, A020695.P5292720263086745780.a, A152163, A152163.P15912959983015136417.a]

end A292612

/-! ## A292612.P12635813798420736222

`5-(A010690(n)-(1-A001611(n))²)`
-/

namespace A292612.P12635813798420736222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - (A010690 n - (1 - A001611 n) ^ 2)

end

end A292612.P12635813798420736222

namespace A292612

/-- `5-(A010690(n)-(1-A001611(n))²)` -/
def P12635813798420736222.Spec : Prop :=
  ∀ n, P12635813798420736222.a n = A292612 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12635813798420736222.correct : P12635813798420736222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292612] [A292612.P12635813798420736222.a, A292612.P16664878150405469067.a] [A000045, A000045.P1633355882836688186.a, A001611, A001611.P16593652898942925329.a, A010690, A010690.P13921233467683753912.a]

end A292612

/-! ## A292612.P17155607054143718516

`record[A000045(A006257(n))]-a(n-1)` with `a(0)=4`
-/

namespace A292612.P17155607054143718516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A006257 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - a (n - 1)

end

end A292612.P17155607054143718516

namespace A292612

/-- `record[A000045(A006257(n))]-a(n-1)` -/
def P17155607054143718516.Spec : Prop :=
  ∀ n, P17155607054143718516.a n = A292612 n

end A292612

/-! ## A292612.P10329587206765046465

`(A212804(n)+A152163(n))*A020695(n)`
-/

namespace A292612.P10329587206765046465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A212804 n + A152163 n) * A020695 n

end

end A292612.P10329587206765046465

namespace A292612

/-- `(A212804(n)+A152163(n))*A020695(n)` -/
def P10329587206765046465.Spec : Prop :=
  ∀ n, P10329587206765046465.a n = A292612 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10329587206765046465.correct : P10329587206765046465.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292612] [A292612.P10329587206765046465.a, A292612.P16664878150405469067.a] [A000045, A000045.P1633355882836688186.a, A020695, A020695.P5292720263086745780.a, A152163, A152163.P15912959983015136417.a, A212804, A212804.P11720252403142705008.a]

end A292612

/-! ## A292612.P858767776427181723

`(A020695(n)-A022087(n))*A020695(n)`
-/

namespace A292612.P858767776427181723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A020695 n - A022087 n) * A020695 n

end

end A292612.P858767776427181723

namespace A292612

/-- `(A020695(n)-A022087(n))*A020695(n)` -/
def P858767776427181723.Spec : Prop :=
  ∀ n, P858767776427181723.a n = A292612 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P858767776427181723.correct : P858767776427181723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292612] [A292612.P858767776427181723.a, A292612.P16664878150405469067.a] [A000045, A000045.P1633355882836688186.a, A020695, A020695.P5292720263086745780.a, A022087, A022087.P15759272974687768527.a]

end A292612

/-! ## A292612.P556569105504814485

`(A022136(n)-A022380(n))*A020695(n)`
-/

namespace A292612.P556569105504814485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A022136 n - A022380 n) * A020695 n

end

end A292612.P556569105504814485

namespace A292612

/-- `(A022136(n)-A022380(n))*A020695(n)` -/
def P556569105504814485.Spec : Prop :=
  ∀ n, P556569105504814485.a n = A292612 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P556569105504814485.correct : P556569105504814485.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A292612] [A292612.P556569105504814485.a, A292612.P16664878150405469067.a] [A000045, A000045.P1633355882836688186.a, A020695, A020695.P5292720263086745780.a, A022136, A022136.P11480540574135327618.a, A022380, A022380.P2823883853444346529.a, A000032, A000032.P8352177345629330861.a]

end A292612

/-! ## A292612.P16038389348268774565

`1/5*(18*(-1)^n+((3-sqrt(5))/2)^n+((3+sqrt(5))/2)^n)`
-/

namespace A292612.P16038389348268774565
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 5 : ℝ) * ((18 * (-1) ^ n : ℝ) + ((3 - Real.sqrt (5 : ℝ)) / 2) ^ n + ((3 + Real.sqrt (5 : ℝ)) / 2) ^ n)

end

end A292612.P16038389348268774565

namespace A292612

/-- `1/5*(18*(-1)^n+((3-sqrt(5))/2)^n+((3+sqrt(5))/2)^n)` -/
def P16038389348268774565.Spec : Prop :=
  ∀ n, P16038389348268774565.a n = (A292612 n : ℝ)

end A292612

/-! ## A292612.P11678524342427982578

`Δ[A260259(n)]-A260259(n)`
-/

namespace A292612.P11678524342427982578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260259 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A260259 n

end

end A292612.P11678524342427982578

namespace A292612

/-- `Δ[A260259(n)]-A260259(n)` -/
def P11678524342427982578.Spec : Prop :=
  ∀ n, P11678524342427982578.a n = A292612 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11678524342427982578.correct : P11678524342427982578.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292612] [A292612.P11678524342427982578.f1, A292612.P11678524342427982578.a, A292612.P16664878150405469067.a] [A000045, A000045.P1633355882836688186.a, A260259, A260259.P6252358067135330401.a]

end A292612

/-! ## A292612.P15686371538329301623

`A001254(n)-(2*A000045(n))²`
-/

namespace A292612.P15686371538329301623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001254 n - (2 * A000045 n) ^ 2

end

end A292612.P15686371538329301623

namespace A292612

/-- `A001254(n)-(2*A000045(n))²` -/
def P15686371538329301623.Spec : Prop :=
  ∀ n, P15686371538329301623.a n = A292612 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15686371538329301623.correct : P15686371538329301623.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292612] [A292612.P15686371538329301623.a, A292612.P16664878150405469067.a] [A000045, A000045.P1633355882836688186.a, A001254, A001254.P2744266004556785989.a]

end A292612

/-! ## A292612.P1118066469479202716

`A000032(n)²-Δ[A001595(n)]²`
-/

namespace A292612.P1118066469479202716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n ^ 2 - (f1 (n + 1) - f1 n) ^ 2

end

end A292612.P1118066469479202716

namespace A292612

/-- `A000032(n)²-Δ[A001595(n)]²` -/
def P1118066469479202716.Spec : Prop :=
  ∀ n, P1118066469479202716.a n = A292612 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1118066469479202716.correct : P1118066469479202716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292612] [A292612.P1118066469479202716.f1, A292612.P1118066469479202716.a, A292612.P16664878150405469067.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P1633355882836688186.a, A001595, A001595.P7415644279485961533.a]

end A292612

/-! ## A292612.P4145639376485855492

`A000032(n)²-(2*A000045(n))²`
-/

namespace A292612.P4145639376485855492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n ^ 2 - (2 * A000045 n) ^ 2

end

end A292612.P4145639376485855492

namespace A292612

/-- `A000032(n)²-(2*A000045(n))²` -/
def P4145639376485855492.Spec : Prop :=
  ∀ n, P4145639376485855492.a n = A292612 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4145639376485855492.correct : P4145639376485855492.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292612] [A292612.P4145639376485855492.a, A292612.P16664878150405469067.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P1633355882836688186.a]

end A292612

/-!
# A292613: a(n) = [x^n] 1/(1-x)^n * Product_{k=1..n} 1/(1-x^k).

The programs for A292613, there is no canonical definition to state claims against.
-/

/-! ## A292613.P2619792740531028179

`A253829(∑[4*n])`
-/

namespace A292613.P2619792740531028179
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253829 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A292613.P2619792740531028179

/-! ## A292613.P168045223187469883

`A256193(abs(A056220(n)))+A056220(n)%(n+1)`
-/

namespace A292613.P168045223187469883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256193 |A056220 n|.toNat + Int.tmod (A056220 n) (n + 1 : ℤ)

end

end A292613.P168045223187469883

/-! ## A292613.P3089167586354404910

`A292508(2*(1+n)²-1)`
-/

namespace A292613.P3089167586354404910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292508 (2 * (1 + n) ^ 2 - 1)

end

end A292613.P3089167586354404910

/-! ## A292613.P1785137545195399955

`record[A292508(2*n+1)/A026552(n)]`
-/

namespace A292613.P1785137545195399955
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292508 (2 * n + 1) : ℚ) / (A026552 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292613.P1785137545195399955

/-!
# A292615: Number of maximal cones in the prime degree p>2 superelliptic locus of the moduli space of tropical curves of genus (p-1)(n/2-1) coming from coverings with n ramification points.

The programs for A292615, there is no canonical definition to state claims against.
-/

/-! ## A292615.P2976962238806709109

`A049840(A355989(n+2)+A095051(n))`
-/

namespace A292615.P2976962238806709109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049840 (A355989 (n + 2) + A095051 n).toNat

end

end A292615.P2976962238806709109

/-!
# A292616: a(n) = 3*a(n-2) - a(n-4) for n > 3, with a(0)=4, a(1)=3, a(2)=a(3)=6, a sequence related to bisections of Fibonacci numbers.

The programs for A292616, the canonical program `A292616.P14770346022958440635` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292616 has offset 0).

The definition of A292616 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-2)-a(n-4)` (program `A292616.P14770346022958440635`, by `A292616.P14770346022958440635.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A292616.P14955587955986857082

`ogf((4+3x-6x^2-3x^3)/(1-3x^2+x^4))`
-/

namespace A292616.P14955587955986857082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 3, -6, -3] [1, 0, -3, 0, 1] n

end

end A292616.P14955587955986857082

namespace A292616

/-- `ogf((4+3x-6x^2-3x^3)/(1-3x^2+x^4))` -/
def P14955587955986857082.Spec : Prop :=
  ∀ n, P14955587955986857082.a n = A292616 n

/-- Found by the tactic `generating_function`. -/
theorem P14955587955986857082.correct : P14955587955986857082.Spec := by
  sequence_tactic Tactics.generating_function [A292616] [A292616.P14955587955986857082.a, A292616.P14770346022958440635.a] [] {numerator := [4, 3, -6, -3], denominator := [1, 0, -3, 0, 1], expansion := "program", seeds := 4, shifts := [2, 4], features := []}

end A292616

/-! ## A292616.P14770346022958440635

`3*a(n-2)-a(n-4)` with `a(0)=4, a(1)=3, a(2)=6, a(3)=6`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292616

/-- `3*a(n-2)-a(n-4)` -/
def P14770346022958440635.Spec : Prop :=
  ∀ n, P14770346022958440635.a n = A292616 n

theorem P14770346022958440635.correct : P14770346022958440635.Spec := by
  intro n
  simp only [A292616]

end A292616

/-! ## A292616.P3054530239848538671

`A291660(n)+A292521(n)`
-/

namespace A292616.P3054530239848538671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291660 n + A292521 n

end

end A292616.P3054530239848538671

namespace A292616

/-- `A291660(n)+A292521(n)` -/
def P3054530239848538671.Spec : Prop :=
  ∀ n, P3054530239848538671.a n = A292616 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3054530239848538671.correct : P3054530239848538671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292616] [A292616.P3054530239848538671.a, A292616.P14770346022958440635.a] [A291660, A291660.P2948201270418205663.a, A292521, A292521.P17560249533653740863.a]

end A292616

/-! ## A292616.P10162335872859014169

`A005247(n)*A010693(n)`
-/

namespace A292616.P10162335872859014169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005247 n * A010693 n

end

end A292616.P10162335872859014169

namespace A292616

/-- `A005247(n)*A010693(n)` -/
def P10162335872859014169.Spec : Prop :=
  ∀ n, P10162335872859014169.a n = A292616 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10162335872859014169.correct : P10162335872859014169.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292616] [A292616.P10162335872859014169.a, A292616.P14770346022958440635.a] [A005247, A005247.P3125104772990869429.a, A010693, A010693.P9719559114122647880.a]

end A292616

/-! ## A292616.P13586134950727047492

`(A140081(2*n)+2)*A063726(2*n+1)`
-/

namespace A292616.P13586134950727047492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A140081 (2 * n) + 2) * A063726 (2 * n + 1)

end

end A292616.P13586134950727047492

namespace A292616

/-- `(A140081(2*n)+2)*A063726(2*n+1)` -/
def P13586134950727047492.Spec : Prop :=
  ∀ n, P13586134950727047492.a n = A292616 n

end A292616

/-! ## A292616.P9915096063681330459

`A005247(n)*A020639(A017233(n))`
-/

namespace A292616.P9915096063681330459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005247 n * A020639 (A017233 n).toNat

end

end A292616.P9915096063681330459

namespace A292616

/-- `A005247(n)*A020639(A017233(n))` -/
def P9915096063681330459.Spec : Prop :=
  ∀ n, P9915096063681330459.a n = A292616 n

end A292616

/-! ## A292616.P3274656075713827644

`A000032(n)+A292521(n)+A286350(n)`
-/

namespace A292616.P3274656075713827644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n + (A292521 n + A286350 n)

end

end A292616.P3274656075713827644

namespace A292616

/-- `A000032(n)+A292521(n)+A286350(n)` -/
def P3274656075713827644.Spec : Prop :=
  ∀ n, P3274656075713827644.a n = A292616 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3274656075713827644.correct : P3274656075713827644.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292616] [A292616.P3274656075713827644.a, A292616.P14770346022958440635.a] [A000032, A000032.P8352177345629330861.a, A286350, A286350.P7234812811995550699.a, A292521, A292521.P17560249533653740863.a]

end A292616

/-! ## A292616.P12670457219568337357

`A020639(A020639(n+1)+1)*A005247(n)`
-/

namespace A292616.P12670457219568337357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A020639 (n + 1) + 1).toNat * A005247 n

end

end A292616.P12670457219568337357

namespace A292616

/-- `A020639(A020639(n+1)+1)*A005247(n)` -/
def P12670457219568337357.Spec : Prop :=
  ∀ n, P12670457219568337357.a n = A292616 n

end A292616

/-! ## A292616.P15520551160784885420

`A005247(n)*A085058(n²)`
-/

namespace A292616.P15520551160784885420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005247 n * A085058 (n ^ 2)

end

end A292616.P15520551160784885420

namespace A292616

/-- `A005247(n)*A085058(n²)` -/
def P15520551160784885420.Spec : Prop :=
  ∀ n, P15520551160784885420.a n = A292616 n

end A292616

/-!
# A292617: Convolution of number of partitions into distinct parts and Catalan numbers.

The programs for A292617, there is no canonical definition to state claims against.
-/

/-! ## A292617.P13195996372207062136

`∑[A020915(∑[A058495(n)])]`
-/

namespace A292617.P13195996372207062136
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058495 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020915 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292617.P13195996372207062136

/-! ## A292617.P18344748716697649733

`A091107(n+1)+2-char[∑[n]]`
-/

namespace A292617.P18344748716697649733
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091107 (n + 1) + 2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A292617.P18344748716697649733

/-! ## A292617.P12967403616330526942

`A000006(∑[A113715(n)])`
-/

namespace A292617.P12967403616330526942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113715 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A292617.P12967403616330526942

/-!
# A292618: The first prime of 8 consecutive primes a, b, c, d, e, f, g, h such that a + g = c + e and b + h = d + f.

The programs for A292618, the canonical program `A292618.P456009917632285157` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292618 has offset 1).

The definition of A292618 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 600 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292618.P383499355716216353

`∩[A022891(n+1), A260179(n+1)]`
-/

namespace A292618.P383499355716216353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022891 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292618.P383499355716216353

namespace A292618

/-- `∩[A022891(n+1), A260179(n+1)]` -/
def P383499355716216353.Spec : Prop :=
  ∀ n, (P383499355716216353.a n : ℤ) = A292618 (n + 1)

end A292618

/-! ## A292618.P456009917632285157

`A022891(eq[1, A022890(n+2)-A022890(n+1)]+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A292618

/-- `A022891(eq[1, A022890(n+2)-A022890(n+1)]+1)` -/
def P456009917632285157.Spec : Prop :=
  ∀ n, P456009917632285157.a n = A292618 (n + 1)

theorem P456009917632285157.correct : P456009917632285157.Spec := by
  intro n
  simp only [A292618, Nat.add_sub_cancel]

end A292618

/-! ## A292618.P13884731796227570266

`∩[A008578(A022890(n+1)), A022891(n+1)]`
-/

namespace A292618.P13884731796227570266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A022890 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022891 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292618.P13884731796227570266

namespace A292618

/-- `∩[A008578(A022890(n+1)), A022891(n+1)]` -/
def P13884731796227570266.Spec : Prop :=
  ∀ n, (P13884731796227570266.a n : ℤ) = A292618 (n + 1)

end A292618

/-! ## A292618.P6377529159018097073

`∩[A000040(A022890(n+1)), A260179(n+1)]`
-/

namespace A292618.P6377529159018097073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A022890 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292618.P6377529159018097073

namespace A292618

/-- `∩[A000040(A022890(n+1)), A260179(n+1)]` -/
def P6377529159018097073.Spec : Prop :=
  ∀ n, (P6377529159018097073.a n : ℤ) = A292618 (n + 1)

end A292618

/-! ## A292618.P332131167012743485

`A008578(∩[A022890(n+1)+1, A022890(n+1)])`
-/

namespace A292618.P332131167012743485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022890 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022890 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A292618.P332131167012743485

namespace A292618

/-- `A008578(∩[A022890(n+1)+1, A022890(n+1)])` -/
def P332131167012743485.Spec : Prop :=
  ∀ n, P332131167012743485.a n = A292618 (n + 1)

end A292618

/-! ## A292618.P15099097223027739287

`A000040(∩[A022890(n+1)-1, A022890(n+1)])`
-/

namespace A292618.P15099097223027739287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022890 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022890 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A292618.P15099097223027739287

namespace A292618

/-- `A000040(∩[A022890(n+1)-1, A022890(n+1)])` -/
def P15099097223027739287.Spec : Prop :=
  ∀ n, P15099097223027739287.a n = A292618 (n + 1)

end A292618

/-!
# A292619: Convolution of number of overpartitions and Catalan numbers.

The programs for A292619, there is no canonical definition to state claims against.
-/

/-! ## A292619.P3572854989809883461

`A024417(A061557(n+1)-2)`
-/

namespace A292619.P3572854989809883461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A061557 (n + 1) - 2).toNat

end

end A292619.P3572854989809883461

/-! ## A292619.P6357667207472684850

`A066339(A292617(n+3)-A342139(n))`
-/

namespace A292619.P6357667207472684850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066339 (A292617 (n + 3) - A342139 n).toNat

end

end A292619.P6357667207472684850

/-!
# A292620: a(n) = a(n-1) + a(floor(log_2(n))), with a(1) = 1.

The programs for A292620, the canonical program `A292620.P17552517701715373524` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292620 has offset 1).

The definition of A292620 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(floor(log2(n+1))-1)` (program `A292620.P17552517701715373524`, by `A292620.P17552517701715373524.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A292620.P17552517701715373524

`a(n-1)+a(floor(log2(n+1))-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292620

/-- `a(n-1)+a(floor(log2(n+1))-1)` -/
def P17552517701715373524.Spec : Prop :=
  ∀ n, (P17552517701715373524.a n : ℤ) = A292620 (n + 1)

theorem P17552517701715373524.correct : P17552517701715373524.Spec := by
  intro n
  simp only [A292620, Nat.add_sub_cancel]

end A292620

/-! ## A292620.P3085687998358998358

`abs(a(n-1)+a(A000523(n+1)-1))` with `a(0)=1`
-/

namespace A292620.P3085687998358998358
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + a (A000523 (n + 1) - 1).toNat

end

end A292620.P3085687998358998358

namespace A292620

/-- `abs(a(n-1)+a(A000523(n+1)-1))` -/
def P3085687998358998358.Spec : Prop :=
  ∀ n, (P3085687998358998358.a n : ℤ) = A292620 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P3085687998358998358.correct : P3085687998358998358.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A292620] [A292620.P3085687998358998358.a, A292620.P17552517701715373524.a] [A000523, A000523.P3314682526375882520.a]

end A292620

/-! ## A292620.P7435779279057121759

`∑[A083652(A000523(n+1))-A000523(n+1)]`
-/

namespace A292620.P7435779279057121759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083652 (A000523 (n + 1)).toNat - A000523 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292620.P7435779279057121759

namespace A292620

/-- `∑[A083652(A000523(n+1))-A000523(n+1)]` -/
def P7435779279057121759.Spec : Prop :=
  ∀ n, P7435779279057121759.a n = A292620 (n + 1)

end A292620

/-! ## A292620.P16095994016739275367

`∑[A049108(A000523(1+n)!)]`
-/

namespace A292620.P16095994016739275367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049108 (Nat.factorial (A000523 (1 + n)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292620.P16095994016739275367

namespace A292620

/-- `∑[A049108(A000523(1+n)!)]` -/
def P16095994016739275367.Spec : Prop :=
  ∀ n, P16095994016739275367.a n = A292620 (n + 1)

end A292620

/-! ## A292620.P12839578179922821092

`A049108(A000523(n+1)!)+a(n-1)` with `a(0)=1`
-/

namespace A292620.P12839578179922821092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A049108 (Nat.factorial (A000523 (n + 1)).toNat) + a (n - 1)

end

end A292620.P12839578179922821092

namespace A292620

/-- `A049108(A000523(n+1)!)+a(n-1)` -/
def P12839578179922821092.Spec : Prop :=
  ∀ n, P12839578179922821092.a n = A292620 (n + 1)

end A292620

/-! ## A292620.P94186213484605021

`∑[A001222(A072376((A072376(n+1)+1)²))]`
-/

namespace A292620.P94186213484605021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A072376 ((A072376 (n + 1) + 1) ^ 2).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292620.P94186213484605021

namespace A292620

/-- `∑[A001222(A072376((A072376(n+1)+1)²))]` -/
def P94186213484605021.Spec : Prop :=
  ∀ n, P94186213484605021.a n = A292620 (n + 1)

end A292620

/-! ## A292620.P11727246251626442941

`∑[A064515(n+1-A053645(n+1))]+1`
-/

namespace A292620.P11727246251626442941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064515 ((n + 1 : ℤ) - A053645 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A292620.P11727246251626442941

namespace A292620

/-- `∑[A064515(n+1-A053645(n+1))]+1` -/
def P11727246251626442941.Spec : Prop :=
  ∀ n, P11727246251626442941.a n = A292620 (n + 1)

end A292620

/-! ## A292620.P17673898352091755883

`∑[A004233(A000040(A000523(n+1)!))]`
-/

namespace A292620.P17673898352091755883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004233 (A000040 (Nat.factorial (A000523 (n + 1)).toNat)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292620.P17673898352091755883

namespace A292620

/-- `∑[A004233(A000040(A000523(n+1)!))]` -/
def P17673898352091755883.Spec : Prop :=
  ∀ n, P17673898352091755883.a n = A292620 (n + 1)

end A292620

/-! ## A292620.P15328845629622355455

`∑[A006530(∏[A326515(n+1)])]`
-/

namespace A292620.P15328845629622355455
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326515 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292620.P15328845629622355455

namespace A292620

/-- `∑[A006530(∏[A326515(n+1)])]` -/
def P15328845629622355455.Spec : Prop :=
  ∀ n, P15328845629622355455.a n = A292620 (n + 1)

end A292620

/-!
# A292621: a(n) = a(n-1) + a(floor(log(n))) with a(1) = 1, a(2) = 2.

The programs for A292621, the canonical program `A292621.P5757289766000031833` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292621 has offset 1).

The definition of A292621 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(floor(log(n+1))-1)` (program `A292621.P5757289766000031833`, by `A292621.P5757289766000031833.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A292621.P5757289766000031833

`a(n-1)+a(floor(log(n+1))-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292621

/-- `a(n-1)+a(floor(log(n+1))-1)` -/
def P5757289766000031833.Spec : Prop :=
  ∀ n, (P5757289766000031833.a n : ℤ) = A292621 (n + 1)

theorem P5757289766000031833.correct : P5757289766000031833.Spec := by
  intro n
  simp only [A292621, Nat.add_sub_cancel]

end A292621

/-! ## A292621.P5336233927889605811

`∑[gcd(A214080(n)², A000195(n+1))]`
-/

namespace A292621.P5336233927889605811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A214080 n ^ 2) (A000195 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292621.P5336233927889605811

namespace A292621

/-- `∑[gcd(A214080(n)², A000195(n+1))]` -/
def P5336233927889605811.Spec : Prop :=
  ∀ n, (P5336233927889605811.a n : ℤ) = A292621 (n + 1)

end A292621

/-! ## A292621.P6605835003356330594

`∑[A000195(1+n)+A008683(A115639(n))]`
-/

namespace A292621.P6605835003356330594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000195 (1 + n) + A008683 (A115639 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292621.P6605835003356330594

namespace A292621

/-- `∑[A000195(1+n)+A008683(A115639(n))]` -/
def P6605835003356330594.Spec : Prop :=
  ∀ n, P6605835003356330594.a n = A292621 (n + 1)

end A292621

/-! ## A292621.P7736573452822931438

`∑[∏{e}[11^floor(log(n+1)), #]]`
-/

namespace A292621.P7736573452822931438
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (11 : ℚ) ^ (⌊Real.log (n + 1 : ℝ)⌋ : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f2 n)).natAbs, Nat.factorization (SequenceMachineLib.roundAway (f2 n)).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292621.P7736573452822931438

namespace A292621

/-- `∑[∏{e}[11^floor(log(n+1)), #]]` -/
def P7736573452822931438.Spec : Prop :=
  ∀ n, (P7736573452822931438.a n : ℤ) = A292621 (n + 1)

end A292621

/-! ## A292621.P14816380880051693501

`∑[A000195(n+1)]+2-A209229(n²+2)`
-/

namespace A292621.P14816380880051693501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000195 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 - A209229 (n ^ 2 + 2))

end

end A292621.P14816380880051693501

namespace A292621

/-- `∑[A000195(n+1)]+2-A209229(n²+2)` -/
def P14816380880051693501.Spec : Prop :=
  ∀ n, P14816380880051693501.a n = A292621 (n + 1)

end A292621

/-! ## A292621.P2118110729008903233

`∑[A322445(floor(log(n+1))!)]`
-/

namespace A292621.P2118110729008903233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322445 (Nat.factorial ⌊Real.log (n + 1 : ℝ)⌋.toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292621.P2118110729008903233

namespace A292621

/-- `∑[A322445(floor(log(n+1))!)]` -/
def P2118110729008903233.Spec : Prop :=
  ∀ n, P2118110729008903233.a n = A292621 (n + 1)

end A292621

/-! ## A292621.P1211469522537025728

`A092755(n+1)+A040000(n²)`
-/

namespace A292621.P1211469522537025728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092755 (n + 1) + A040000 (n ^ 2)

end

end A292621.P1211469522537025728

namespace A292621

/-- `A092755(n+1)+A040000(n²)` -/
def P1211469522537025728.Spec : Prop :=
  ∀ n, P1211469522537025728.a n = A292621 (n + 1)

end A292621

/-! ## A292621.P17809888261867631267

`∑[A000195(A003056(∑[n+1]+5))]`
-/

namespace A292621.P17809888261867631267
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000195 (A003056 (∑ j ∈ Finset.range (n + 1), f2 j + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292621.P17809888261867631267

namespace A292621

/-- `∑[A000195(A003056(∑[n+1]+5))]` -/
def P17809888261867631267.Spec : Prop :=
  ∀ n, P17809888261867631267.a n = A292621 (n + 1)

end A292621

/-! ## A292621.P3329202766047064464

`∑[A055642(∑[(1-A003987(n))²])]`
-/

namespace A292621.P3329202766047064464
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A003987 n) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292621.P3329202766047064464

namespace A292621

/-- `∑[A055642(∑[(1-A003987(n))²])]` -/
def P3329202766047064464.Spec : Prop :=
  ∀ n, P3329202766047064464.a n = A292621 (n + 1)

end A292621

/-! ## A292621.P9935838936683862577

`A000122(n²)+∑[A000195(n+1)]`
-/

namespace A292621.P9935838936683862577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000195 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (n ^ 2) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292621.P9935838936683862577

namespace A292621

/-- `A000122(n²)+∑[A000195(n+1)]` -/
def P9935838936683862577.Spec : Prop :=
  ∀ n, P9935838936683862577.a n = A292621 (n + 1)

end A292621

/-!
# A292622: Number A(n,k) of partitions of n with up to k distinct kinds of 1; square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A292622, there is no canonical definition to state claims against.
-/

/-! ## A292622.P4018349601414931242

`A045847(n)+A004218(A156953(n))`
-/

namespace A292622.P4018349601414931242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045847 n + A004218 (A156953 n).toNat

end

end A292622.P4018349601414931242

/-! ## A292622.P5485324963842911647

`A052553(n)+A004218(A156953(n))`
-/

namespace A292622.P5485324963842911647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052553 n + A004218 (A156953 n).toNat

end

end A292622.P5485324963842911647

/-! ## A292622.P7037717473282795635

`A290054(n)+A004218(A156953(n))`
-/

namespace A292622.P7037717473282795635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290054 n + A004218 (A156953 n).toNat

end

end A292622.P7037717473282795635

/-! ## A292622.P5070717250453058939

`A077029(n+1)+A004218(A156953(n))`
-/

namespace A292622.P5070717250453058939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077029 (n + 1) + A004218 (A156953 n).toNat

end

end A292622.P5070717250453058939

/-!
# A292624: Number of solutions to 4/p = 1/x + 1/y + 1/z in positive integers, where p is the n-th prime.

The programs for A292624, there is no canonical definition to state claims against.
-/

/-! ## A292624.P16997113620838011507

`A292581(A000040(n+1))`
-/

namespace A292624.P16997113620838011507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292581 (A000040 (n + 1)).toNat

end

end A292624.P16997113620838011507

/-! ## A292624.P14385527739399557096

`A292581(p?[a(n-1)+2])` with `a(0)=2, a(1)=1`
-/

namespace A292624.P14385527739399557096
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292581 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A292624.P14385527739399557096

/-!
# A292627: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals, where column k is the expansion of e.g.f. exp(k*x)*BesselI(0,2*x).

The programs for A292627, there is no canonical definition to state claims against.
-/

/-! ## A292627.P14288101898540657529

`A292630(n)-A292628(n)`
-/

namespace A292627.P14288101898540657529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292630 n - A292628 n

end

end A292627.P14288101898540657529

/-! ## A292627.P12176830398463033077

`A081572(n)+A011734(A156953(n))-A292628(n)`
-/

namespace A292627.P12176830398463033077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081572 n + (A011734 (A156953 n).toNat - A292628 n)

end

end A292627.P12176830398463033077

/-! ## A292627.P12369923175560466118

`A081572(n)+A133010(A135722(n))-A292628(n)`
-/

namespace A292627.P12369923175560466118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081572 n + (A133010 (A135722 n).toNat - A292628 n)

end

end A292627.P12369923175560466118

/-!
# A292628: Square array A(n,k), n>=0, k>=0, read by antidiagonals, where column k is the expansion of e.g.f. exp(k*x)*BesselI(1,2*x).

The programs for A292628, there is no canonical definition to state claims against.
-/

/-! ## A292628.P7199649291599436553

`A002262(n)*A247495(A056943(n))`
-/

namespace A292628.P7199649291599436553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n * A247495 (A056943 n).toNat

end

end A292628.P7199649291599436553

/-! ## A292628.P11435975195987805375

`A292630(n)-A292627(n)`
-/

namespace A292628.P11435975195987805375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292630 n - A292627 n

end

end A292628.P11435975195987805375

/-! ## A292628.P11617233942507991364

`A081572(n)+A011734(A156953(n))-A292627(n)`
-/

namespace A292628.P11617233942507991364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081572 n + (A011734 (A156953 n).toNat - A292627 n)

end

end A292628.P11617233942507991364

/-! ## A292628.P5004508421206840448

`A081572(n)+A133010(A135722(n))-A292627(n)`
-/

namespace A292628.P5004508421206840448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081572 n + (A133010 (A135722 n).toNat - A292627 n)

end

end A292628.P5004508421206840448

/-! ## A292628.P8482924647650593854

`A295883(A001405(n))+A081572(n)-A292627(n)`
-/

namespace A292628.P8482924647650593854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295883 (A001405 n).toNat + (A081572 n - A292627 n)

end

end A292628.P8482924647650593854

/-!
# A292629: a(n) = n! * [x^n] exp(n*x)*BesselI(1,2*x).

The programs for A292629, there is no canonical definition to state claims against.
-/

/-! ## A292629.P7684991367740663458

`A292628(C(n+n+1, 2)+n)`
-/

namespace A292629.P7684991367740663458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292628 (Nat.choose (n + n + 1) 2 + n)

end

end A292629.P7684991367740663458

/-! ## A292629.P12285155042396928628

`A292628(4*∑[n])`
-/

namespace A292629.P12285155042396928628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292628 (4 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A292629.P12285155042396928628

/-! ## A292629.P1252212576257685493

`n*A247495(2*n²)`
-/

namespace A292629.P1252212576257685493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A247495 (2 * n ^ 2)

end

end A292629.P1252212576257685493

/-! ## A292629.P18317353974266314589

`A292631(n)-A186925(n)`
-/

namespace A292629.P18317353974266314589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292631 n - A186925 n

end

end A292629.P18317353974266314589

/-! ## A292629.P14079725278136807939

`A292631(n)-A292627(∑[4*n])`
-/

namespace A292629.P14079725278136807939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292631 n - A292627 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A292629.P14079725278136807939

/-!
# A292630: Square array A(n,k), n>=0, k>=0, read by antidiagonals, where column k is the expansion of e.g.f. exp(k*x)*(BesselI(0,2*x) + BesselI(1,2*x)).

The programs for A292630, there is no canonical definition to state claims against.
-/

/-! ## A292630.P4701450172916659029

`A292628(n)+A292627(n)`
-/

namespace A292630.P4701450172916659029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292628 n + A292627 n

end

end A292630.P4701450172916659029

/-! ## A292630.P345189120377166002

`A085980(A162745(3*n))+A081572(n)`
-/

namespace A292630.P345189120377166002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085980 (A162745 (3 * n)).toNat + A081572 n

end

end A292630.P345189120377166002

/-! ## A292630.P8895111184814170699

`A081572(n)+A011734(A156953(n))`
-/

namespace A292630.P8895111184814170699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081572 n + A011734 (A156953 n).toNat

end

end A292630.P8895111184814170699

/-! ## A292630.P13945008145838730071

`A133010(A135722(n))+A081572(n)`
-/

namespace A292630.P13945008145838730071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133010 (A135722 n).toNat + A081572 n

end

end A292630.P13945008145838730071

/-! ## A292630.P5037731525613415593

`A295883(A001405(n))+A081572(n)`
-/

namespace A292630.P5037731525613415593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295883 (A001405 n).toNat + A081572 n

end

end A292630.P5037731525613415593

/-!
# A292631: a(n) = n! * [x^n] exp(n*x)*(BesselI(0,2*x) + BesselI(1,2*x)).

The programs for A292631, there is no canonical definition to state claims against.
-/

/-! ## A292631.P417739867959916621

`A292630(C(n+n+1, 2)+n)`
-/

namespace A292631.P417739867959916621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292630 (Nat.choose (n + n + 1) 2 + n)

end

end A292631.P417739867959916621

/-! ## A292631.P16156560694932031277

`A292630(4*∑[n])`
-/

namespace A292631.P16156560694932031277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292630 (4 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A292631.P16156560694932031277

/-! ## A292631.P4673641316330924019

`A292629(n)+A186925(n)`
-/

namespace A292631.P4673641316330924019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292629 n + A186925 n

end

end A292631.P4673641316330924019

/-! ## A292631.P15628885799517274377

`A292629(n)+A292627(∑[4*n])`
-/

namespace A292631.P15628885799517274377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292629 n + A292627 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A292631.P15628885799517274377

/-! ## A292631.P14742878874518418303

`A186925(n)+n*A247495(2*n²)`
-/

namespace A292631.P14742878874518418303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186925 n + (n : ℤ) * A247495 (2 * n ^ 2)

end

end A292631.P14742878874518418303

/-!
# A292632: a(n) = n! * [x^n] exp((n+2)*x)*(BesselI(0,2*x) - BesselI(1,2*x)).

The programs for A292632, the canonical program `A292632.P3061282366821017186` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292632 has offset 0).

The definition of A292632 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292632.P3061282366821017186

`∑{#}[n, C(n, #)*A000108(#)*n^(n-#)]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292632

/-- `∑{#}[n, C(n, #)*A000108(#)*n^(n-#)]` -/
def P3061282366821017186.Spec : Prop :=
  ∀ n, P3061282366821017186.a n = (A292632 n : ℚ)

end A292632

/-! ## A292632.P13921976852802193880

`A271025(C(n+n+1, 2)+n)`
-/

namespace A292632.P13921976852802193880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271025 (Nat.choose (n + n + 1) 2 + n)

end

end A292632.P13921976852802193880

namespace A292632

/-- `A271025(C(n+n+1, 2)+n)` -/
def P13921976852802193880.Spec : Prop :=
  ∀ n, P13921976852802193880.a n = A292632 n

end A292632

/-! ## A292632.P10606609539388159890

`A399179(A056220(n+1))`
-/

namespace A292632.P10606609539388159890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399179 (A056220 (n + 1)).toNat

end

end A292632.P10606609539388159890

namespace A292632

/-- `A399179(A056220(n+1))` -/
def P10606609539388159890.Spec : Prop :=
  ∀ n, P10606609539388159890.a n = A292632 n

end A292632

/-! ## A292632.P17516102383474204417

`A271025(∑[4*n])`
-/

namespace A292632.P17516102383474204417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271025 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A292632.P17516102383474204417

namespace A292632

/-- `A271025(∑[4*n])` -/
def P17516102383474204417.Spec : Prop :=
  ∀ n, P17516102383474204417.a n = A292632 n

end A292632

/-! ## A292632.P7118893315841053691

`record[A271025(A266725(n))]`
-/

namespace A292632.P7118893315841053691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271025 (A266725 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292632.P7118893315841053691

namespace A292632

/-- `record[A271025(A266725(n))]` -/
def P7118893315841053691.Spec : Prop :=
  ∀ n, P7118893315841053691.a n = A292632 n

end A292632

/-!
# A292633: a(n) = n! * [x^n] -exp(n*x)*LambertW(-x).

The programs for A292633, the canonical program `A292633.P15409772870097680916` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292633 has offset 0).

The definition of A292633 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292633.P15409772870097680916

`∑{#}[n-1, C(n, #)*#^#*A207833(n-#)]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292633

/-- `∑{#}[n-1, C(n, #)*#^#*A207833(n-#)]` -/
def P15409772870097680916.Spec : Prop :=
  ∀ n, P15409772870097680916.a n = A292633 n

theorem P15409772870097680916.correct : P15409772870097680916.Spec := by
  intro n
  simp only [A292633]

end A292633

/-! ## A292633.P10958159668565543102

`n*A401091(A028310(n))`
-/

namespace A292633.P10958159668565543102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A401091 (A028310 n).toNat

end

end A292633.P10958159668565543102

namespace A292633

/-- `n*A401091(A028310(n))` -/
def P10958159668565543102.Spec : Prop :=
  ∀ n, P10958159668565543102.a n = A292633 n

end A292633

/-! ## A292633.P3082193509744562478

`A294411(∑[4*n])`
-/

namespace A292633.P3082193509744562478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294411 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A292633.P3082193509744562478

namespace A292633

/-- `A294411(∑[4*n])` -/
def P3082193509744562478.Spec : Prop :=
  ∀ n, P3082193509744562478.a n = A292633 n

end A292633

/-! ## A292633.P239702698179288961

`record[A294411(n*A003982(n))]`
-/

namespace A292633.P239702698179288961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294411 ((n : ℤ) * A003982 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292633.P239702698179288961

namespace A292633

/-- `record[A294411(n*A003982(n))]` -/
def P239702698179288961.Spec : Prop :=
  ∀ n, P239702698179288961.a n = A292633 n

end A292633

/-!
# A292636: Rank of (3-r)*n when all the numbers (3-r)*j and (3+r)*k, where r = sqrt(2), j>=1, k>=1, are jointly ranked.

The programs for A292636, the canonical program `A292636.P15005814185417814161` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292636 has offset 1).

The definition of A292636 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292636.P15005814185417814161

`n+1+floor((n+1)*(3-sqrt(2))/(3+sqrt(2)))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292636

/-- `n+1+floor((n+1)*(3-sqrt(2))/(3+sqrt(2)))` -/
def P15005814185417814161.Spec : Prop :=
  ∀ n, P15005814185417814161.a n = A292636 (n + 1)

theorem P15005814185417814161.correct : P15005814185417814161.Spec := by
  intro n
  simp only [A292636, Nat.add_sub_cancel]

end A292636

/-! ## A292636.P2051136376184731432

`comp[floor(A008458(n)/(3-sqrt(2)))]`
-/

namespace A292636.P2051136376184731432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A008458 n : ℝ) / (3 - Real.sqrt (2 : ℝ))⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A292636.P2051136376184731432

namespace A292636

/-- `comp[floor(A008458(n)/(3-sqrt(2)))]` -/
def P2051136376184731432.Spec : Prop :=
  ∀ n, (P2051136376184731432.a n : ℤ) = A292636 (n + 1)

end A292636

/-! ## A292636.P13097363822352839297

`Δ[A045944(n)]%A286323(3*(n+1))`
-/

namespace A292636.P13097363822352839297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045944 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A286323 (3 * (n + 1)))

end

end A292636.P13097363822352839297

namespace A292636

/-- `Δ[A045944(n)]%A286323(3*(n+1))` -/
def P13097363822352839297.Spec : Prop :=
  ∀ n, P13097363822352839297.a n = A292636 (n + 1)

end A292636

/-! ## A292636.P14019736129101470378

`A016969(n+1)%(A286323(A008486(n+1))+6)`
-/

namespace A292636.P14019736129101470378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016969 (n + 1)) (A286323 (A008486 (n + 1)).toNat + 6)

end

end A292636.P14019736129101470378

namespace A292636

/-- `A016969(n+1)%(A286323(A008486(n+1))+6)` -/
def P14019736129101470378.Spec : Prop :=
  ∀ n, P14019736129101470378.a n = A292636 (n + 1)

end A292636

/-!
# A292637: Rank of (3+r)*n when all the numbers (3-r)*j and (3+r)*k, where r = sqrt(2), j>=1, k>=1, are jointly ranked.

The programs for A292637, the canonical program `A292637.P10829520132965915622` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292637 has offset 1).

The definition of A292637 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292637.P10829520132965915622

`n+1+floor((n+1)*(3+sqrt(2))/(3-sqrt(2)))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292637

/-- `n+1+floor((n+1)*(3+sqrt(2))/(3-sqrt(2)))` -/
def P10829520132965915622.Spec : Prop :=
  ∀ n, P10829520132965915622.a n = A292637 (n + 1)

theorem P10829520132965915622.correct : P10829520132965915622.Spec := by
  intro n
  simp only [A292637, Nat.add_sub_cancel]

end A292637

/-!
# A292638: Rank of (3-r)*n when all the numbers (3-r)*j and (3+r)*k, where r = sqrt(5), j>=1, k>=1, are jointly ranked.

The programs for A292638, the canonical program `A292638.P6012436071896694180` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292638 has offset 1).

The definition of A292638 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292638.P8226605973772201955

`comp[floor(3*n*ϕ²)]`
-/

namespace A292638.P8226605973772201955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * n : ℝ) * Real.goldenRatio ^ 2⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A292638.P8226605973772201955

namespace A292638

/-- `comp[floor(3*n*ϕ²)]` -/
def P8226605973772201955.Spec : Prop :=
  ∀ n, (P8226605973772201955.a n : ℤ) = A292638 (n + 1)

end A292638

/-! ## A292638.P7998099056564268706

`∑[xor(3, Δ[ceil(3*n/ϕ)])]`
-/

namespace A292638.P7998099056564268706
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 * n : ℝ) / Real.goldenRatio⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292638.P7998099056564268706

namespace A292638

/-- `∑[xor(3, Δ[ceil(3*n/ϕ)])]` -/
def P7998099056564268706.Spec : Prop :=
  ∀ n, P7998099056564268706.a n = A292638 (n + 1)

end A292638

/-! ## A292638.P13753425888264835982

`(3*(n+1))%ceil(3*(n+1)/ϕ)`
-/

namespace A292638.P13753425888264835982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (3 * (n + 1) : ℤ) ⌈(3 * (n + 1) : ℝ) / Real.goldenRatio⌉

end

end A292638.P13753425888264835982

namespace A292638

/-- `(3*(n+1))%ceil(3*(n+1)/ϕ)` -/
def P13753425888264835982.Spec : Prop :=
  ∀ n, P13753425888264835982.a n = A292638 (n + 1)

end A292638

/-! ## A292638.P6012436071896694180

`A195174(n+1)+n`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292638

/-- `A195174(n+1)+n` -/
def P6012436071896694180.Spec : Prop :=
  ∀ n, P6012436071896694180.a n = A292638 (n + 1)

theorem P6012436071896694180.correct : P6012436071896694180.Spec := by
  intro n
  simp only [A292638, Nat.add_sub_cancel]

end A292638

/-! ## A292638.P11221117044549329237

`comp[A003622(3*(n+1))]+1`
-/

namespace A292638.P11221117044549329237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003622 (3 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A292638.P11221117044549329237

namespace A292638

/-- `comp[A003622(3*(n+1))]+1` -/
def P11221117044549329237.Spec : Prop :=
  ∀ n, (P11221117044549329237.a n : ℤ) = A292638 (n + 1)

end A292638

/-! ## A292638.P10744027541085806254

`comp[A001950(3*(n+1))-1]+1`
-/

namespace A292638.P10744027541085806254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (3 * (n + 1)) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A292638.P10744027541085806254

namespace A292638

/-- `comp[A001950(3*(n+1))-1]+1` -/
def P10744027541085806254.Spec : Prop :=
  ∀ n, (P10744027541085806254.a n : ℤ) = A292638 (n + 1)

end A292638

/-! ## A292638.P13788678632455161568

`A017257(n)-A292639(n+1)`
-/

namespace A292638.P13788678632455161568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017257 n - A292639 (n + 1)

end

end A292638.P13788678632455161568

namespace A292638

/-- `A017257(n)-A292639(n+1)` -/
def P13788678632455161568.Spec : Prop :=
  ∀ n, P13788678632455161568.a n = A292638 (n + 1)

end A292638

/-! ## A292638.P17322706636375750211

`A008589(n+1)-A004919(n+1)+n`
-/

namespace A292638.P17322706636375750211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008589 (n + 1) - A004919 (n + 1) + (n : ℤ)

end

end A292638.P17322706636375750211

namespace A292638

/-- `A008589(n+1)-A004919(n+1)+n` -/
def P17322706636375750211.Spec : Prop :=
  ∀ n, P17322706636375750211.a n = A292638 (n + 1)

end A292638

/-! ## A292638.P725835688792888602

`A005206(A005206(3*n+1))`
-/

namespace A292638.P725835688792888602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (A005206 (3 * n + 1)).toNat

end

end A292638.P725835688792888602

namespace A292638

/-- `A005206(A005206(3*n+1))` -/
def P725835688792888602.Spec : Prop :=
  ∀ n, P725835688792888602.a n = A292638 (n + 1)

end A292638

/-! ## A292638.P15892635325731426581

`A016789(n)-A005206(A016789(n))`
-/

namespace A292638.P15892635325731426581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n - A005206 (A016789 n).toNat

end

end A292638.P15892635325731426581

namespace A292638

/-- `A016789(n)-A005206(A016789(n))` -/
def P15892635325731426581.Spec : Prop :=
  ∀ n, P15892635325731426581.a n = A292638 (n + 1)

end A292638

/-! ## A292638.P5253469846034372214

`A005378(A005378(3*n+1))`
-/

namespace A292638.P5253469846034372214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005378 (A005378 (3 * n + 1)).toNat

end

end A292638.P5253469846034372214

namespace A292638

/-- `A005378(A005378(3*n+1))` -/
def P5253469846034372214.Spec : Prop :=
  ∀ n, P5253469846034372214.a n = A292638 (n + 1)

end A292638

/-! ## A292638.P8394302171484609357

`A060144(3*(n+1))`
-/

namespace A292638.P8394302171484609357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060144 (3 * (n + 1))

end

end A292638.P8394302171484609357

namespace A292638

/-- `A060144(3*(n+1))` -/
def P8394302171484609357.Spec : Prop :=
  ∀ n, P8394302171484609357.a n = A292638 (n + 1)

end A292638

/-! ## A292638.P8594559971053608722

`A189663(3*n+4)-1`
-/

namespace A292638.P8594559971053608722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189663 (3 * n + 4) - 1

end

end A292638.P8594559971053608722

namespace A292638

/-- `A189663(3*n+4)-1` -/
def P8594559971053608722.Spec : Prop :=
  ∀ n, P8594559971053608722.a n = A292638 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8594559971053608722.correct : P8594559971053608722.Spec := by
  sequence_tactic Tactics.unfold_references [A292638] [A292638.P8594559971053608722.a, A292638.P6012436071896694180.a] [A189663, A189663.P2701264429035756382.a, A195174, A195174.P17306231674566011983.a] {features := ["sqrt"]}

end A292638

/-! ## A292638.P9736214900987368780

`A060143(A019446(3*n+2))`
-/

namespace A292638.P9736214900987368780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060143 (A019446 (3 * n + 2)).toNat

end

end A292638.P9736214900987368780

namespace A292638

/-- `A060143(A019446(3*n+2))` -/
def P9736214900987368780.Spec : Prop :=
  ∀ n, P9736214900987368780.a n = A292638 (n + 1)

end A292638

/-! ## A292638.P3101809643238835798

`A004526(A187329(2*n+n+3))`
-/

namespace A292638.P3101809643238835798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A187329 (2 * n + (n + 3))).toNat

end

end A292638.P3101809643238835798

namespace A292638

/-- `A004526(A187329(2*n+n+3))` -/
def P3101809643238835798.Spec : Prop :=
  ∀ n, P3101809643238835798.a n = A292638 (n + 1)

end A292638

/-! ## A292638.P12094737493384647590

`A028310(3*(n+1))-ceil(A028310(3*(n+1))/ϕ)`
-/

namespace A292638.P12094737493384647590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (3 * (n + 1)) - ⌈(A028310 (3 * (n + 1)) : ℝ) / Real.goldenRatio⌉

end

end A292638.P12094737493384647590

namespace A292638

/-- `A028310(3*(n+1))-ceil(A028310(3*(n+1))/ϕ)` -/
def P12094737493384647590.Spec : Prop :=
  ∀ n, P12094737493384647590.a n = A292638 (n + 1)

end A292638

/-! ## A292638.P2624467267593260848

`A016789(n)-A060143(A016789(n)+1)`
-/

namespace A292638.P2624467267593260848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n - A060143 (A016789 n + 1).toNat

end

end A292638.P2624467267593260848

namespace A292638

/-- `A016789(n)-A060143(A016789(n)+1)` -/
def P2624467267593260848.Spec : Prop :=
  ∀ n, P2624467267593260848.a n = A292638 (n + 1)

end A292638

/-! ## A292638.P14426972261690044564

`A249115(A008486(n+1))-A008486(n+1)`
-/

namespace A292638.P14426972261690044564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249115 (A008486 (n + 1)).toNat - A008486 (n + 1)

end

end A292638.P14426972261690044564

namespace A292638

/-- `A249115(A008486(n+1))-A008486(n+1)` -/
def P14426972261690044564.Spec : Prop :=
  ∀ n, P14426972261690044564.a n = A292638 (n + 1)

end A292638

/-! ## A292638.P17718263175942024167

`A016969(n)-A054084(A016969(n)+1)`
-/

namespace A292638.P17718263175942024167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016969 n - A054084 (A016969 n + 1).toNat

end

end A292638.P17718263175942024167

namespace A292638

/-- `A016969(n)-A054084(A016969(n)+1)` -/
def P17718263175942024167.Spec : Prop :=
  ∀ n, P17718263175942024167.a n = A292638 (n + 1)

end A292638

/-!
# A292639: Rank of (3+r)*n when all the numbers (3-r)*j and (3+r)*k, where r = sqrt(5), j>=1, k>=1, are jointly ranked.

The programs for A292639, the canonical program `A292639.P16554536473788705745` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292639 has offset 1).

The definition of A292639 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292639.P1174944415928545172

`comp[floor(3*n/ϕ²)]`
-/

namespace A292639.P1174944415928545172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * ((n : ℝ) / Real.goldenRatio ^ 2)⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A292639.P1174944415928545172

namespace A292639

/-- `comp[floor(3*n/ϕ²)]` -/
def P1174944415928545172.Spec : Prop :=
  ∀ n, (P1174944415928545172.a n : ℤ) = A292639 (n + 1)

end A292639

/-! ## A292639.P16554536473788705745

`A004959(n+1)+n`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292639

/-- `A004959(n+1)+n` -/
def P16554536473788705745.Spec : Prop :=
  ∀ n, P16554536473788705745.a n = A292639 (n + 1)

theorem P16554536473788705745.correct : P16554536473788705745.Spec := by
  intro n
  simp only [A292639, Nat.add_sub_cancel]

end A292639

/-! ## A292639.P2103846441596543040

`∑[A018246(n+1)+2]`
-/

namespace A292639.P2103846441596543040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018246 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292639.P2103846441596543040

namespace A292639

/-- `∑[A018246(n+1)+2]` -/
def P2103846441596543040.Spec : Prop :=
  ∀ n, P2103846441596543040.a n = A292639 (n + 1)

end A292639

/-! ## A292639.P8598411899406770237

`8*(n+1)-A195174(n+1)`
-/

namespace A292639.P8598411899406770237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * (n + 1) : ℤ) - A195174 (n + 1)

end

end A292639.P8598411899406770237

namespace A292639

/-- `8*(n+1)-A195174(n+1)` -/
def P8598411899406770237.Spec : Prop :=
  ∀ n, P8598411899406770237.a n = A292639 (n + 1)

end A292639

/-! ## A292639.P13983170813717774653

`A017257(n)-A292638(n+1)`
-/

namespace A292639.P13983170813717774653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017257 n - A292638 (n + 1)

end

end A292639.P13983170813717774653

namespace A292639

/-- `A017257(n)-A292638(n+1)` -/
def P13983170813717774653.Spec : Prop :=
  ∀ n, P13983170813717774653.a n = A292639 (n + 1)

end A292639

/-! ## A292639.P10184820768111736277

`A004919(n+1)+1+n`
-/

namespace A292639.P10184820768111736277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004919 (n + 1) + 1 + (n : ℤ)

end

end A292639.P10184820768111736277

namespace A292639

/-- `A004919(n+1)+1+n` -/
def P10184820768111736277.Spec : Prop :=
  ∀ n, P10184820768111736277.a n = A292639 (n + 1)

end A292639

/-! ## A292639.P17781617235961543596

`A003622(3*(n+1))+1`
-/

namespace A292639.P17781617235961543596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003622 (3 * (n + 1)) + 1

end

end A292639.P17781617235961543596

namespace A292639

/-- `A003622(3*(n+1))+1` -/
def P17781617235961543596.Spec : Prop :=
  ∀ n, P17781617235961543596.a n = A292639 (n + 1)

end A292639

/-! ## A292639.P2315104465257840640

`A001950(3*(1+n))`
-/

namespace A292639.P2315104465257840640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (3 * (1 + n))

end

end A292639.P2315104465257840640

namespace A292639

/-- `A001950(3*(1+n))` -/
def P2315104465257840640.Spec : Prop :=
  ∀ n, P2315104465257840640.a n = A292639 (n + 1)

end A292639

/-! ## A292639.P9460634078504272853

`A004957(3*(n+1))-1`
-/

namespace A292639.P9460634078504272853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004957 (3 * (n + 1)) - 1

end

end A292639.P9460634078504272853

namespace A292639

/-- `A004957(3*(n+1))-1` -/
def P9460634078504272853.Spec : Prop :=
  ∀ n, P9460634078504272853.a n = A292639 (n + 1)

end A292639

/-! ## A292639.P13151755061347998017

`A026352(3*(n+1))-1`
-/

namespace A292639.P13151755061347998017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026352 (3 * (n + 1)) - 1

end

end A292639.P13151755061347998017

namespace A292639

/-- `A026352(3*(n+1))-1` -/
def P13151755061347998017.Spec : Prop :=
  ∀ n, P13151755061347998017.a n = A292639 (n + 1)

end A292639

/-! ## A292639.P2734844093629950677

`A057843(3*(n+1))+3`
-/

namespace A292639.P2734844093629950677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057843 (3 * (n + 1)) + 3

end

end A292639.P2734844093629950677

namespace A292639

/-- `A057843(3*(n+1))+3` -/
def P2734844093629950677.Spec : Prop :=
  ∀ n, P2734844093629950677.a n = A292639 (n + 1)

end A292639

/-! ## A292639.P6212806422862273807

`A022413(3*(n+1))-3`
-/

namespace A292639.P6212806422862273807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022413 (3 * (n + 1)) - 3

end

end A292639.P6212806422862273807

namespace A292639

/-- `A022413(3*(n+1))-3` -/
def P6212806422862273807.Spec : Prop :=
  ∀ n, P6212806422862273807.a n = A292639 (n + 1)

end A292639

/-! ## A292639.P14919936232025587264

`A283234(3*(n+1))/2`
-/

namespace A292639.P14919936232025587264
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A283234 (3 * (n + 1)) : ℚ) / 2

end

end A292639.P14919936232025587264

namespace A292639

/-- `A283234(3*(n+1))/2` -/
def P14919936232025587264.Spec : Prop :=
  ∀ n, P14919936232025587264.a n = (A292639 (n + 1) : ℚ)

end A292639

/-! ## A292639.P8418524446853006438

`A026274(A016777(n)+1)+2`
-/

namespace A292639.P8418524446853006438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026274 (A016777 n + 1).toNat + 2

end

end A292639.P8418524446853006438

namespace A292639

/-- `A026274(A016777(n)+1)+2` -/
def P8418524446853006438.Spec : Prop :=
  ∀ n, P8418524446853006438.a n = A292639 (n + 1)

end A292639

/-! ## A292639.P11085112731363380506

`∩[A001950(n+1), A283772(n+1)]`
-/

namespace A292639.P11085112731363380506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283772 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292639.P11085112731363380506

namespace A292639

/-- `∩[A001950(n+1), A283772(n+1)]` -/
def P11085112731363380506.Spec : Prop :=
  ∀ n, (P11085112731363380506.a n : ℤ) = A292639 (n + 1)

end A292639

/-! ## A292639.P3446049428188690666

`A072061(6*(n+1))`
-/

namespace A292639.P3446049428188690666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072061 (6 * (n + 1))

end

end A292639.P3446049428188690666

namespace A292639

/-- `A072061(6*(n+1))` -/
def P3446049428188690666.Spec : Prop :=
  ∀ n, P3446049428188690666.a n = A292639 (n + 1)

end A292639

/-! ## A292639.P5559515353920122322

`A187485(6*(n+1))`
-/

namespace A292639.P5559515353920122322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187485 (6 * (n + 1))

end

end A292639.P5559515353920122322

namespace A292639

/-- `A187485(6*(n+1))` -/
def P5559515353920122322.Spec : Prop :=
  ∀ n, P5559515353920122322.a n = A292639 (n + 1)

end A292639

/-! ## A292639.P5783850758586938631

`A188222(6*(n+1))`
-/

namespace A292639.P5783850758586938631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188222 (6 * (n + 1))

end

end A292639.P5783850758586938631

namespace A292639

/-- `A188222(6*(n+1))` -/
def P5783850758586938631.Spec : Prop :=
  ∀ n, P5783850758586938631.a n = A292639 (n + 1)

end A292639

/-! ## A292639.P18009113751485337917

`A054084(A016969(n))`
-/

namespace A292639.P18009113751485337917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054084 (A016969 n).toNat

end

end A292639.P18009113751485337917

namespace A292639

/-- `A054084(A016969(n))` -/
def P18009113751485337917.Spec : Prop :=
  ∀ n, P18009113751485337917.a n = A292639 (n + 1)

end A292639

/-! ## A292639.P13226085848552312521

`A307295(A016957(n))`
-/

namespace A292639.P13226085848552312521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307295 (A016957 n).toNat

end

end A292639.P13226085848552312521

namespace A292639

/-- `A307295(A016957(n))` -/
def P13226085848552312521.Spec : Prop :=
  ∀ n, P13226085848552312521.a n = A292639 (n + 1)

end A292639

/-!
# A292640: Rank of (4-r)*n when all the numbers (4-r)*j and (4+r)*k, where r = sqrt(2), j>=1, k>=1, are jointly ranked.

The programs for A292640, the canonical program `A292640.P11122964414089063772` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292640 has offset 1).

The definition of A292640 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292640.P11122964414089063772

`n+1+floor((n+1)*(4-sqrt(2))/(4+sqrt(2)))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292640

/-- `n+1+floor((n+1)*(4-sqrt(2))/(4+sqrt(2)))` -/
def P11122964414089063772.Spec : Prop :=
  ∀ n, P11122964414089063772.a n = A292640 (n + 1)

theorem P11122964414089063772.correct : P11122964414089063772.Spec := by
  intro n
  simp only [A292640, Nat.add_sub_cancel]

end A292640

/-! ## A292640.P17463385615079269676

`∑[1+char[A137804(n+1)]]`
-/

namespace A292640.P17463385615079269676
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137804 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292640.P17463385615079269676

namespace A292640

/-- `∑[1+char[A137804(n+1)]]` -/
def P17463385615079269676.Spec : Prop :=
  ∀ n, (P17463385615079269676.a n : ℤ) = A292640 (n + 1)

end A292640

/-! ## A292640.P17763653241046695010

`comp[comp[A137803(n+1)]+n]`
-/

namespace A292640.P17763653241046695010
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137803 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A292640.P17763653241046695010

namespace A292640

/-- `comp[comp[A137803(n+1)]+n]` -/
def P17763653241046695010.Spec : Prop :=
  ∀ n, (P17763653241046695010.a n : ℤ) = A292640 (n + 1)

end A292640

/-! ## A292640.P14849991158546493265

`∑[A040000(n)-char[A137803(n+1)]]`
-/

namespace A292640.P14849991158546493265
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137803 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292640.P14849991158546493265

namespace A292640

/-- `∑[A040000(n)-char[A137803(n+1)]]` -/
def P14849991158546493265.Spec : Prop :=
  ∀ n, P14849991158546493265.a n = A292640 (n + 1)

end A292640

/-! ## A292640.P11954014047525346124

`A004396(A330184(n+1))`
-/

namespace A292640.P11954014047525346124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A330184 (n + 1)).toNat

end

end A292640.P11954014047525346124

namespace A292640

/-- `A004396(A330184(n+1))` -/
def P11954014047525346124.Spec : Prop :=
  ∀ n, P11954014047525346124.a n = A292640 (n + 1)

end A292640

/-! ## A292640.P17371969593730361860

`A003056(∑[or(1, A190058(n+1))])`
-/

namespace A292640.P17371969593730361860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A190058 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A292640.P17371969593730361860

namespace A292640

/-- `A003056(∑[or(1, A190058(n+1))])` -/
def P17371969593730361860.Spec : Prop :=
  ∀ n, P17371969593730361860.a n = A292640 (n + 1)

end A292640

/-! ## A292640.P897136459255305202

`A103128(A152785(n+2))`
-/

namespace A292640.P897136459255305202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103128 (A152785 (n + 2)).toNat

end

end A292640.P897136459255305202

namespace A292640

/-- `A103128(A152785(n+2))` -/
def P897136459255305202.Spec : Prop :=
  ∀ n, P897136459255305202.a n = A292640 (n + 1)

end A292640

/-!
# A292641: Rank of (4+r)*n when all the numbers (4-r)*j and (4+r)*k, where r = sqrt(2), j>=1, k>=1, are jointly ranked.

The programs for A292641, the canonical program `A292641.P5127975264525469496` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292641 has offset 1).

The definition of A292641 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292641.P16417570082883090191

`floor(8*(n+1)/(4-sqrt(2)))`
-/

namespace A292641.P16417570082883090191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊8 * ((n + 1 : ℝ) / (4 - Real.sqrt (2 : ℝ)))⌋

end

end A292641.P16417570082883090191

namespace A292641

/-- `floor(8*(n+1)/(4-sqrt(2)))` -/
def P16417570082883090191.Spec : Prop :=
  ∀ n, P16417570082883090191.a n = A292641 (n + 1)

end A292641

/-! ## A292641.P5127975264525469496

`1+A137804(1+n)+n`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292641

/-- `1+A137804(1+n)+n` -/
def P5127975264525469496.Spec : Prop :=
  ∀ n, P5127975264525469496.a n = A292641 (n + 1)

theorem P5127975264525469496.correct : P5127975264525469496.Spec := by
  intro n
  simp only [A292641, Nat.add_sub_cancel]

end A292641

/-! ## A292641.P9316155221511873016

`∑[Δ[comp[A137803(n+1)]]+1]`
-/

namespace A292641.P9316155221511873016
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137803 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292641.P9316155221511873016

namespace A292641

/-- `∑[Δ[comp[A137803(n+1)]]+1]` -/
def P9316155221511873016.Spec : Prop :=
  ∀ n, P9316155221511873016.a n = A292641 (n + 1)

end A292641

/-! ## A292641.P7013248449263408411

`∑[runs[floor((A022842(n+1)-n-e)/2)]+2]`
-/

namespace A292641.P7013248449263408411
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A022842 (n + 1) - (n : ℤ) : ℝ) - Real.exp 1) / 2⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292641.P7013248449263408411

namespace A292641

/-- `∑[runs[floor((A022842(n+1)-n-e)/2)]+2]` -/
def P7013248449263408411.Spec : Prop :=
  ∀ n, (P7013248449263408411.a n : ℤ) = A292641 (n + 1)

end A292641

/-! ## A292641.P9421750055369509222

`record[A137805(1+n)+1]+n`
-/

namespace A292641.P9421750055369509222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137805 (1 + n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n : ℤ)

end

end A292641.P9421750055369509222

namespace A292641

/-- `record[A137805(1+n)+1]+n` -/
def P9421750055369509222.Spec : Prop :=
  ∀ n, P9421750055369509222.a n = A292641 (n + 1)

end A292641

/-! ## A292641.P12662004826098630487

`A286323(2*(1+n))`
-/

namespace A292641.P12662004826098630487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286323 (2 * (1 + n))

end

end A292641.P12662004826098630487

namespace A292641

/-- `A286323(2*(1+n))` -/
def P12662004826098630487.Spec : Prop :=
  ∀ n, P12662004826098630487.a n = A292641 (n + 1)

end A292641

/-! ## A292641.P11413664653432551402

`A026249(A356057(n+1))+1+n`
-/

namespace A292641.P11413664653432551402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026249 (A356057 (n + 1)).toNat + 1 + (n : ℤ)

end

end A292641.P11413664653432551402

namespace A292641

/-- `A026249(A356057(n+1))+1+n` -/
def P11413664653432551402.Spec : Prop :=
  ∀ n, P11413664653432551402.a n = A292641 (n + 1)

end A292641

/-! ## A292641.P11535894144861003214

`A004396(A330183(n+1))`
-/

namespace A292641.P11535894144861003214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A330183 (n + 1)).toNat

end

end A292641.P11535894144861003214

namespace A292641

/-- `A004396(A330183(n+1))` -/
def P11535894144861003214.Spec : Prop :=
  ∀ n, P11535894144861003214.a n = A292641 (n + 1)

end A292641

/-! ## A292641.P11640477778345038732

`A026249(A356059(n+1))+1+n`
-/

namespace A292641.P11640477778345038732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026249 (A356059 (n + 1)).toNat + 1 + (n : ℤ)

end

end A292641.P11640477778345038732

namespace A292641

/-- `A026249(A356059(n+1))+1+n` -/
def P11640477778345038732.Spec : Prop :=
  ∀ n, P11640477778345038732.a n = A292641 (n + 1)

end A292641

/-! ## A292641.P4693592770862879705

`A002264(A330183(2*(n+1)))`
-/

namespace A292641.P4693592770862879705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A330183 (2 * (n + 1))).toNat

end

end A292641.P4693592770862879705

namespace A292641

/-- `A002264(A330183(2*(n+1)))` -/
def P4693592770862879705.Spec : Prop :=
  ∀ n, P4693592770862879705.a n = A292641 (n + 1)

end A292641

/-!
# A292642: Rank of (5-r)*n when all the numbers (5-r)*j and (5+r)*k, where r = sqrt(2), j>=1, k>=1, are jointly ranked.

The programs for A292642, the canonical program `A292642.P6729689468121564627` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292642 has offset 1).

The definition of A292642 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292642.P6729689468121564627

`n+1+floor((n+1)*(5-sqrt(2))/(5+sqrt(2)))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292642

/-- `n+1+floor((n+1)*(5-sqrt(2))/(5+sqrt(2)))` -/
def P6729689468121564627.Spec : Prop :=
  ∀ n, P6729689468121564627.a n = A292642 (n + 1)

theorem P6729689468121564627.correct : P6729689468121564627.Spec := by
  intro n
  simp only [A292642, Nat.add_sub_cancel]

end A292642

/-! ## A292642.P3402102322838118174

`A227568(A187224((1+n)²))`
-/

namespace A292642.P3402102322838118174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227568 (A187224 ((1 + n) ^ 2)).toNat

end

end A292642.P3402102322838118174

namespace A292642

/-- `A227568(A187224((1+n)²))` -/
def P3402102322838118174.Spec : Prop :=
  ∀ n, P3402102322838118174.a n = A292642 (n + 1)

end A292642

/-! ## A292642.P15424988329071684727

`A000194(∑[A314954(n)+1])`
-/

namespace A292642.P15424988329071684727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314954 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A292642.P15424988329071684727

namespace A292642

/-- `A000194(∑[A314954(n)+1])` -/
def P15424988329071684727.Spec : Prop :=
  ∀ n, P15424988329071684727.a n = A292642 (n + 1)

end A292642

/-! ## A292642.P2748522005940220336

`A367328(A058066(n+1))`
-/

namespace A292642.P2748522005940220336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367328 (A058066 (n + 1)).toNat

end

end A292642.P2748522005940220336

namespace A292642

/-- `A367328(A058066(n+1))` -/
def P2748522005940220336.Spec : Prop :=
  ∀ n, P2748522005940220336.a n = A292642 (n + 1)

end A292642

/-! ## A292642.P14273072953144136799

`A112318(A190373(n+1))`
-/

namespace A292642.P14273072953144136799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112318 (A190373 (n + 1)).toNat

end

end A292642.P14273072953144136799

namespace A292642

/-- `A112318(A190373(n+1))` -/
def P14273072953144136799.Spec : Prop :=
  ∀ n, P14273072953144136799.a n = A292642 (n + 1)

end A292642

/-!
# A292643: Rank of (5+r)*n when all the numbers (5-r)*j and (5+r)*k, where r = sqrt(2), j>=1, k>=1, are jointly ranked.

The programs for A292643, the canonical program `A292643.P17746998049388737075` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292643 has offset 1).

The definition of A292643 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292643.P17746998049388737075

`n+1+floor((n+1)*(5+sqrt(2))/(5-sqrt(2)))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292643

/-- `n+1+floor((n+1)*(5+sqrt(2))/(5-sqrt(2)))` -/
def P17746998049388737075.Spec : Prop :=
  ∀ n, P17746998049388737075.a n = A292643 (n + 1)

theorem P17746998049388737075.correct : P17746998049388737075.Spec := by
  intro n
  simp only [A292643, Nat.add_sub_cancel]

end A292643

/-! ## A292643.P12103556785221720757

`record[(A292642(n+1)+1)%A292642(n+2)]`
-/

namespace A292643.P12103556785221720757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A292642 (n + 1) + 1) (A292642 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292643.P12103556785221720757

namespace A292643

/-- `record[(A292642(n+1)+1)%A292642(n+2)]` -/
def P12103556785221720757.Spec : Prop :=
  ∀ n, P12103556785221720757.a n = A292643 (n + 1)

end A292643

/-! ## A292643.P9424150501596627264

`A339183(A022289(n+1))`
-/

namespace A292643.P9424150501596627264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339183 (A022289 (n + 1)).toNat

end

end A292643.P9424150501596627264

namespace A292643

/-- `A339183(A022289(n+1))` -/
def P9424150501596627264.Spec : Prop :=
  ∀ n, P9424150501596627264.a n = A292643 (n + 1)

end A292643

/-! ## A292643.P12898680362167604158

`A316846(A036659(n+1))`
-/

namespace A292643.P12898680362167604158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316846 (A036659 (n + 1)).toNat

end

end A292643.P12898680362167604158

namespace A292643

/-- `A316846(A036659(n+1))` -/
def P12898680362167604158.Spec : Prop :=
  ∀ n, P12898680362167604158.a n = A292643 (n + 1)

end A292643

/-! ## A292643.P2488468546918543473

`∑[A011558(3*(n+1))+A000034(A319613(n+1))]`
-/

namespace A292643.P2488468546918543473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011558 (3 * (n + 1)) + A000034 (A319613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292643.P2488468546918543473

namespace A292643

/-- `∑[A011558(3*(n+1))+A000034(A319613(n+1))]` -/
def P2488468546918543473.Spec : Prop :=
  ∀ n, P2488468546918543473.a n = A292643 (n + 1)

end A292643

/-!
# A292644: Rank of (6-r)*n when all the numbers (6-r)*j and (6+r)*k, where r = sqrt(2), j>=1, k>=1, are jointly ranked.

The programs for A292644, the canonical program `A292644.P4323142359451631737` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292644 has offset 1).

The definition of A292644 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292644.P4323142359451631737

`n+1+floor((n+1)*(6-sqrt(2))/(6+sqrt(2)))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292644

/-- `n+1+floor((n+1)*(6-sqrt(2))/(6+sqrt(2)))` -/
def P4323142359451631737.Spec : Prop :=
  ∀ n, P4323142359451631737.a n = A292644 (n + 1)

theorem P4323142359451631737.correct : P4323142359451631737.Spec := by
  intro n
  simp only [A292644, Nat.add_sub_cancel]

end A292644

/-! ## A292644.P6994192806463204530

`∑[A001468(A055649(n))]`
-/

namespace A292644.P6994192806463204530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001468 (A055649 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292644.P6994192806463204530

namespace A292644

/-- `∑[A001468(A055649(n))]` -/
def P6994192806463204530.Spec : Prop :=
  ∀ n, P6994192806463204530.a n = A292644 (n + 1)

end A292644

/-! ## A292644.P16177511177491794350

`or(A000201(n+1), A004198(A300056(n+1)))`
-/

namespace A292644.P16177511177491794350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000201 (n + 1)) (A004198 (A300056 (n + 1)).toNat)

end

end A292644.P16177511177491794350

namespace A292644

/-- `or(A000201(n+1), A004198(A300056(n+1)))` -/
def P16177511177491794350.Spec : Prop :=
  ∀ n, P16177511177491794350.a n = A292644 (n + 1)

end A292644

/-! ## A292644.P10650741384923312894

`A002024(∑[A187576(n+1)+n])`
-/

namespace A292644.P10650741384923312894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187576 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A292644.P10650741384923312894

namespace A292644

/-- `A002024(∑[A187576(n+1)+n])` -/
def P10650741384923312894.Spec : Prop :=
  ∀ n, P10650741384923312894.a n = A292644 (n + 1)

end A292644

/-! ## A292644.P1403407374127211558

`A003056(A056558(n)+∑[A001950(n+1)])`
-/

namespace A292644.P1403407374127211558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A056558 n + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A292644.P1403407374127211558

namespace A292644

/-- `A003056(A056558(n)+∑[A001950(n+1)])` -/
def P1403407374127211558.Spec : Prop :=
  ∀ n, P1403407374127211558.a n = A292644 (n + 1)

end A292644

/-!
# A292645: Rank of (6+r)*n when all the numbers (6-r)*j and (6+r)*k, where r = sqrt(2), j>=1, k>=1, are jointly ranked.

The programs for A292645, the canonical program `A292645.P11388070162325612990` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292645 has offset 1).

The definition of A292645 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292645.P11388070162325612990

`n+1+floor((n+1)*(6+sqrt(2))/(6-sqrt(2)))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292645

/-- `n+1+floor((n+1)*(6+sqrt(2))/(6-sqrt(2)))` -/
def P11388070162325612990.Spec : Prop :=
  ∀ n, P11388070162325612990.a n = A292645 (n + 1)

theorem P11388070162325612990.correct : P11388070162325612990.Spec := by
  intro n
  simp only [A292645, Nat.add_sub_cancel]

end A292645

/-! ## A292645.P11541671799266055533

`record[(A292644(n+1)+1)%A292644(n+2)]`
-/

namespace A292645.P11541671799266055533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A292644 (n + 1) + 1) (A292644 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292645.P11541671799266055533

namespace A292645

/-- `record[(A292644(n+1)+1)%A292644(n+2)]` -/
def P11541671799266055533.Spec : Prop :=
  ∀ n, P11541671799266055533.a n = A292645 (n + 1)

end A292645

/-! ## A292645.P13466265480128029447

`A002024(∑[A004767(n)+A140101(n)])`
-/

namespace A292645.P13466265480128029447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 n + A140101 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A292645.P13466265480128029447

namespace A292645

/-- `A002024(∑[A004767(n)+A140101(n)])` -/
def P13466265480128029447.Spec : Prop :=
  ∀ n, P13466265480128029447.a n = A292645 (n + 1)

end A292645

/-! ## A292645.P17368183222353111531

`floor((Δ[A250120(A001105(2*n+1))]-n)/29)`
-/

namespace A292645.P17368183222353111531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250120 (A001105 (2 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) - f1 n - (n : ℤ) : ℚ) / 29⌋

end

end A292645.P17368183222353111531

namespace A292645

/-- `floor((Δ[A250120(A001105(2*n+1))]-n)/29)` -/
def P17368183222353111531.Spec : Prop :=
  ∀ n, P17368183222353111531.a n = A292645 (n + 1)

end A292645

/-! ## A292645.P2381485824588361193

`∪[A001950(n+1), A053950(A005260(n))]`
-/

namespace A292645.P2381485824588361193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053950 (A005260 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A292645.P2381485824588361193

namespace A292645

/-- `∪[A001950(n+1), A053950(A005260(n))]` -/
def P2381485824588361193.Spec : Prop :=
  ∀ n, (P2381485824588361193.a n : ℤ) = A292645 (n + 1)

end A292645

/-!
# A292646: Rank of e*n when all the numbers e*j and (e+1)*k, for j>=1, k>=1, are jointly ranked.

The programs for A292646, the canonical program `A292646.P6989065873889510323` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292646 has offset 1).

The definition of A292646 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292646.P12084291229418057324

`comp[floor(n*(2+1/e))]`
-/

namespace A292646.P12084291229418057324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * (2 + 1 / Real.exp 1)⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A292646.P12084291229418057324

namespace A292646

/-- `comp[floor(n*(2+1/e))]` -/
def P12084291229418057324.Spec : Prop :=
  ∀ n, (P12084291229418057324.a n : ℤ) = A292646 (n + 1)

end A292646

/-! ## A292646.P1556072719835331179

`∑[char[A006594(1+n)]+1]`
-/

namespace A292646.P1556072719835331179
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006594 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292646.P1556072719835331179

namespace A292646

/-- `∑[char[A006594(1+n)]+1]` -/
def P1556072719835331179.Spec : Prop :=
  ∀ n, (P1556072719835331179.a n : ℤ) = A292646 (n + 1)

end A292646

/-! ## A292646.P8640375064252877584

`∑[2-char[A022843(n)+n]]`
-/

namespace A292646.P8640375064252877584
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022843 n + (n : ℤ)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292646.P8640375064252877584

namespace A292646

/-- `∑[2-char[A022843(n)+n]]` -/
def P8640375064252877584.Spec : Prop :=
  ∀ n, P8640375064252877584.a n = A292646 (n + 1)

end A292646

/-! ## A292646.P17358973254999875603

`∑[char[A032634(n)+n]]+n`
-/

namespace A292646.P17358973254999875603
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032634 n + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A292646.P17358973254999875603

namespace A292646

/-- `∑[char[A032634(n)+n]]+n` -/
def P17358973254999875603.Spec : Prop :=
  ∀ n, (P17358973254999875603.a n : ℤ) = A292646 (n + 1)

end A292646

/-! ## A292646.P10969441840324283069

`floor(A292665(n+1)/2)+n+1`
-/

namespace A292646.P10969441840324283069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A292665 (n + 1) : ℚ) / 2⌋ + (n : ℤ) + 1

end

end A292646.P10969441840324283069

namespace A292646

/-- `floor(A292665(n+1)/2)+n+1` -/
def P10969441840324283069.Spec : Prop :=
  ∀ n, P10969441840324283069.a n = A292646 (n + 1)

end A292646

/-! ## A292646.P6989065873889510323

`A189519(n+1)%A000572(n+1)+1+n`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A292646

/-- `A189519(n+1)%A000572(n+1)+1+n` -/
def P6989065873889510323.Spec : Prop :=
  ∀ n, P6989065873889510323.a n = A292646 (n + 1)

theorem P6989065873889510323.correct : P6989065873889510323.Spec := by
  intro n
  simp only [A292646, Nat.add_sub_cancel]

end A292646

/-! ## A292646.P3349544717218007021

`A008619(A292665(n+1))+n`
-/

namespace A292646.P3349544717218007021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A292665 (n + 1)).toNat + (n : ℤ)

end

end A292646.P3349544717218007021

namespace A292646

/-- `A008619(A292665(n+1))+n` -/
def P3349544717218007021.Spec : Prop :=
  ∀ n, P3349544717218007021.a n = A292646 (n + 1)

end A292646

/-! ## A292646.P2117773458319938655

`A110654(A292665(n+1)+1)+n`
-/

namespace A292646.P2117773458319938655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A292665 (n + 1) + 1).toNat + (n : ℤ)

end

end A292646.P2117773458319938655

namespace A292646

/-- `A110654(A292665(n+1)+1)+n` -/
def P2117773458319938655.Spec : Prop :=
  ∀ n, P2117773458319938655.a n = A292646 (n + 1)

end A292646

/-! ## A292646.P7237331530920897139

`A123108(A292665(n+1)+2)+n`
-/

namespace A292646.P7237331530920897139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A292665 (n + 1) + 2).toNat + (n : ℤ)

end

end A292646.P7237331530920897139

namespace A292646

/-- `A123108(A292665(n+1)+2)+n` -/
def P7237331530920897139.Spec : Prop :=
  ∀ n, P7237331530920897139.a n = A292646 (n + 1)

end A292646

/-! ## A292646.P4679191047348145807

`A002264(A330180(n+1))+1+n`
-/

namespace A292646.P4679191047348145807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A330180 (n + 1)).toNat + 1 + (n : ℤ)

end

end A292646.P4679191047348145807

namespace A292646

/-- `A002264(A330180(n+1))+1+n` -/
def P4679191047348145807.Spec : Prop :=
  ∀ n, P4679191047348145807.a n = A292646 (n + 1)

end A292646

/-! ## A292646.P2587953894033642004

`A004526(A292665(n+1)+A103517(n))`
-/

namespace A292646.P2587953894033642004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A292665 (n + 1) + A103517 n).toNat

end

end A292646.P2587953894033642004

namespace A292646

/-- `A004526(A292665(n+1)+A103517(n))` -/
def P2587953894033642004.Spec : Prop :=
  ∀ n, P2587953894033642004.a n = A292646 (n + 1)

end A292646

/-! ## A292646.P7902991266851780117

`floor(log(A356200(n+1)))`
-/

namespace A292646.P7902991266851780117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (A356200 (n + 1) : ℝ)⌋

end

end A292646.P7902991266851780117

namespace A292646

/-- `floor(log(A356200(n+1)))` -/
def P7902991266851780117.Spec : Prop :=
  ∀ n, P7902991266851780117.a n = A292646 (n + 1)

end A292646

/-!
# A292647: Rank of (e+1)*n when all the numbers e*j and (e+1)*k, for j>=1, k>=1, are jointly ranked.

The programs for A292647, the canonical program `A292647.P9286592926911121667` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292647 has offset 1).

The definition of A292647 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292647.P15598211437450973469

`∑[2+Δ[floor(n/e)]]`
-/

namespace A292647.P15598211437450973469
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.exp 1⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292647.P15598211437450973469

namespace A292647

/-- `∑[2+Δ[floor(n/e)]]` -/
def P15598211437450973469.Spec : Prop :=
  ∀ n, P15598211437450973469.a n = A292647 (n + 1)

end A292647

/-! ## A292647.P9286592926911121667

`1+A006594(1+n)+n`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292647

/-- `1+A006594(1+n)+n` -/
def P9286592926911121667.Spec : Prop :=
  ∀ n, P9286592926911121667.a n = A292647 (n + 1)

theorem P9286592926911121667.correct : P9286592926911121667.Spec := by
  intro n
  simp only [A292647, Nat.add_sub_cancel]

end A292647

/-! ## A292647.P12250177822306205279

`1+n+comp[A022843(n)+n]`
-/

namespace A292647.P12250177822306205279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022843 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A292647.P12250177822306205279

namespace A292647

/-- `1+n+comp[A022843(n)+n]` -/
def P12250177822306205279.Spec : Prop :=
  ∀ n, (P12250177822306205279.a n : ℤ) = A292647 (n + 1)

end A292647

/-! ## A292647.P6972711197574293721

`A032634(n+1)+2*(n+1)`
-/

namespace A292647.P6972711197574293721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032634 (n + 1) + (2 * (n + 1) : ℤ)

end

end A292647.P6972711197574293721

namespace A292647

/-- `A032634(n+1)+2*(n+1)` -/
def P6972711197574293721.Spec : Prop :=
  ∀ n, P6972711197574293721.a n = A292647 (n + 1)

end A292647

/-! ## A292647.P1333883082652893391

`4*n+3-A292663(n+1)`
-/

namespace A292647.P1333883082652893391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n + 3 : ℤ) - A292663 (n + 1)

end

end A292647.P1333883082652893391

namespace A292647

/-- `4*n+3-A292663(n+1)` -/
def P1333883082652893391.Spec : Prop :=
  ∀ n, P1333883082652893391.a n = A292647 (n + 1)

end A292647

/-! ## A292647.P6597207951650091242

`A189520(n+1)-A000572(n+1)`
-/

namespace A292647.P6597207951650091242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189520 (n + 1) - A000572 (n + 1)

end

end A292647.P6597207951650091242

namespace A292647

/-- `A189520(n+1)-A000572(n+1)` -/
def P6597207951650091242.Spec : Prop :=
  ∀ n, P6597207951650091242.a n = A292647 (n + 1)

end A292647

/-! ## A292647.P1046281745020245765

`A008574(n+1)-(A292663(n+1)+1)`
-/

namespace A292647.P1046281745020245765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (n + 1) - (A292663 (n + 1) + 1)

end

end A292647.P1046281745020245765

namespace A292647

/-- `A008574(n+1)-(A292663(n+1)+1)` -/
def P1046281745020245765.Spec : Prop :=
  ∀ n, P1046281745020245765.a n = A292647 (n + 1)

end A292647

/-! ## A292647.P4325891743632622818

`A292646(A006594(n+1))+1`
-/

namespace A292647.P4325891743632622818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292646 (A006594 (n + 1)).toNat + 1

end

end A292647.P4325891743632622818

namespace A292647

/-- `A292646(A006594(n+1))+1` -/
def P4325891743632622818.Spec : Prop :=
  ∀ n, P4325891743632622818.a n = A292647 (n + 1)

end A292647

/-! ## A292647.P4882207628877855987

`comp[A292646(n+1)-1]+1`
-/

namespace A292647.P4882207628877855987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292646 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A292647.P4882207628877855987

namespace A292647

/-- `comp[A292646(n+1)-1]+1` -/
def P4882207628877855987.Spec : Prop :=
  ∀ n, (P4882207628877855987.a n : ℤ) = A292647 (n + 1)

end A292647

/-! ## A292647.P2453699429122788630

`Δ[A022786(n+1)+n²]`
-/

namespace A292647.P2453699429122788630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022786 (n + 1) + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A292647.P2453699429122788630

namespace A292647

/-- `Δ[A022786(n+1)+n²]` -/
def P2453699429122788630.Spec : Prop :=
  ∀ n, P2453699429122788630.a n = A292647 (n + 1)

end A292647

/-! ## A292647.P8994300136893984938

`A189403(n+1)-A000210(n+1)`
-/

namespace A292647.P8994300136893984938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189403 (n + 1) - A000210 (n + 1)

end

end A292647.P8994300136893984938

namespace A292647

/-- `A189403(n+1)-A000210(n+1)` -/
def P8994300136893984938.Spec : Prop :=
  ∀ n, P8994300136893984938.a n = A292647 (n + 1)

end A292647

/-!
# A292648: Rank of Pi*n when all the numbers Pi*j and (Pi+1)*k, for j>=1, k>=1, are jointly ranked.

The programs for A292648, the canonical program `A292648.P6893800266416387129` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292648 has offset 1).

The definition of A292648 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292648.P10329405674024358427

`comp[floor(n/π)+2*n]`
-/

namespace A292648.P10329405674024358427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.pi⌋ + (2 * n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A292648.P10329405674024358427

namespace A292648

/-- `comp[floor(n/π)+2*n]` -/
def P10329405674024358427.Spec : Prop :=
  ∀ n, (P10329405674024358427.a n : ℤ) = A292648 (n + 1)

end A292648

/-! ## A292648.P6893800266416387129

`A069210(2+n)+n`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A292648

/-- `A069210(2+n)+n` -/
def P6893800266416387129.Spec : Prop :=
  ∀ n, P6893800266416387129.a n = A292648 (n + 1)

theorem P6893800266416387129.correct : P6893800266416387129.Spec := by
  intro n
  simp only [A292648, Nat.add_sub_cancel]

end A292648

/-! ## A292648.P11217963778619118519

`∑[char[A059531(1+n)]+1]`
-/

namespace A292648.P11217963778619118519
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059531 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292648.P11217963778619118519

namespace A292648

/-- `∑[char[A059531(1+n)]+1]` -/
def P11217963778619118519.Spec : Prop :=
  ∀ n, (P11217963778619118519.a n : ℤ) = A292648 (n + 1)

end A292648

/-! ## A292648.P12009457319158093831

`∑[2-char[A022844(n)+n]]`
-/

namespace A292648.P12009457319158093831
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022844 n + (n : ℤ)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292648.P12009457319158093831

namespace A292648

/-- `∑[2-char[A022844(n)+n]]` -/
def P12009457319158093831.Spec : Prop :=
  ∀ n, P12009457319158093831.a n = A292648 (n + 1)

end A292648

/-! ## A292648.P12775649094327036729

`comp[A292649(n+1)-1]+1`
-/

namespace A292648.P12775649094327036729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292649 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A292648.P12775649094327036729

namespace A292648

/-- `comp[A292649(n+1)-1]+1` -/
def P12775649094327036729.Spec : Prop :=
  ∀ n, (P12775649094327036729.a n : ℤ) = A292648 (n + 1)

end A292648

/-! ## A292648.P7750782332959301396

`A008620(A330182(n+1))+n`
-/

namespace A292648.P7750782332959301396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A330182 (n + 1)).toNat + (n : ℤ)

end

end A292648.P7750782332959301396

namespace A292648

/-- `A008620(A330182(n+1))+n` -/
def P7750782332959301396.Spec : Prop :=
  ∀ n, P7750782332959301396.a n = A292648 (n + 1)

end A292648

/-! ## A292648.P13600212705538022152

`A003056(∑[A140100(2*(n+1))]-A003056(n+1))`
-/

namespace A292648.P13600212705538022152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140100 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (∑ j ∈ Finset.range (n + 1), f1 j - A003056 (n + 1)).toNat

end

end A292648.P13600212705538022152

namespace A292648

/-- `A003056(∑[A140100(2*(n+1))]-A003056(n+1))` -/
def P13600212705538022152.Spec : Prop :=
  ∀ n, P13600212705538022152.a n = A292648 (n + 1)

end A292648

/-! ## A292648.P9338100626007061381

`Δ[n²]-A004526(A111660(n))`
-/

namespace A292648.P9338100626007061381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A004526 (A111660 n).toNat

end

end A292648.P9338100626007061381

namespace A292648

/-- `Δ[n²]-A004526(A111660(n))` -/
def P9338100626007061381.Spec : Prop :=
  ∀ n, P9338100626007061381.a n = A292648 (n + 1)

end A292648

/-! ## A292648.P6961571986267145144

`A008619(A016813(n)-A111660(n))`
-/

namespace A292648.P6961571986267145144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A016813 n - A111660 n).toNat

end

end A292648.P6961571986267145144

namespace A292648

/-- `A008619(A016813(n)-A111660(n))` -/
def P6961571986267145144.Spec : Prop :=
  ∀ n, P6961571986267145144.a n = A292648 (n + 1)

end A292648

/-!
# A292649: Rank of (Pi+1)*n when all the numbers Pi*j and (Pi+1)*k, for j>=1, k>=1, are jointly ranked.

The programs for A292649, the canonical program `A292649.P17765726387939033971` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292649 has offset 1).

The definition of A292649 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292649.P7015448251908635251

`∑[2+Δ[floor(n/π)]]`
-/

namespace A292649.P7015448251908635251
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.pi⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292649.P7015448251908635251

namespace A292649

/-- `∑[2+Δ[floor(n/π)]]` -/
def P7015448251908635251.Spec : Prop :=
  ∀ n, P7015448251908635251.a n = A292649 (n + 1)

end A292649

/-! ## A292649.P17906340384492285209

`fp[2*n*atan(2*n)]+2*n+1`
-/

namespace A292649.P17906340384492285209
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 * n : ℝ) * Real.arctan (2 * n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 + (2 * n + 1)

end

end A292649.P17906340384492285209

namespace A292649

/-- `fp[2*n*atan(2*n)]+2*n+1` -/
def P17906340384492285209.Spec : Prop :=
  ∀ n, (P17906340384492285209.a n : ℤ) = A292649 (n + 1)

end A292649

/-! ## A292649.P17765726387939033971

`A059531(1+n)+1+n`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A292649

/-- `A059531(1+n)+1+n` -/
def P17765726387939033971.Spec : Prop :=
  ∀ n, P17765726387939033971.a n = A292649 (n + 1)

theorem P17765726387939033971.correct : P17765726387939033971.Spec := by
  intro n
  simp only [A292649, Nat.add_sub_cancel]

end A292649

/-! ## A292649.P3982904356829162639

`A296357(n+1)+Δ[n²]`
-/

namespace A292649.P3982904356829162639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296357 (n + 1) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A292649.P3982904356829162639

namespace A292649

/-- `A296357(n+1)+Δ[n²]` -/
def P3982904356829162639.Spec : Prop :=
  ∀ n, P3982904356829162639.a n = A292649 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3982904356829162639.correct : P3982904356829162639.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292649] [A292649.P3982904356829162639.f1, A292649.P3982904356829162639.a, A292649.P17765726387939033971.a] [A059531, A059531.P12119826754383152989.a, A296357, A296357.P7696242937586898584.a]

end A292649

/-! ## A292649.P15650577729481574500

`A032615(n+1)+2*(n+1)`
-/

namespace A292649.P15650577729481574500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032615 (n + 1) + (2 * (n + 1) : ℤ)

end

end A292649.P15650577729481574500

namespace A292649

/-- `A032615(n+1)+2*(n+1)` -/
def P15650577729481574500.Spec : Prop :=
  ∀ n, P15650577729481574500.a n = A292649 (n + 1)

end A292649

/-! ## A292649.P15577336014194207370

`∑[runs[A069210(n+1)]]+n`
-/

namespace A292649.P15577336014194207370
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069210 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A292649.P15577336014194207370

namespace A292649

/-- `∑[runs[A069210(n+1)]]+n` -/
def P15577336014194207370.Spec : Prop :=
  ∀ n, (P15577336014194207370.a n : ℤ) = A292649 (n + 1)

end A292649

/-! ## A292649.P17617213704407597417

`Δ[A022796(n+1)+n²]`
-/

namespace A292649.P17617213704407597417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022796 (n + 1) + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A292649.P17617213704407597417

namespace A292649

/-- `Δ[A022796(n+1)+n²]` -/
def P17617213704407597417.Spec : Prop :=
  ∀ n, P17617213704407597417.a n = A292649 (n + 1)

end A292649

/-!
# A292650: Rank of n*e when all the numbers j*e and k*Pi, for j>=1, k>=1, are jointly ranked.

The programs for A292650, the canonical program `A292650.P1837875863464222190` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292650 has offset 1).

The definition of A292650 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292650.P1837875863464222190

`comp[A292651(n+1)-1]+1`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292650

/-- `comp[A292651(n+1)-1]+1` -/
def P1837875863464222190.Spec : Prop :=
  ∀ n, (P1837875863464222190.a n : ℤ) = A292650 (n + 1)

theorem P1837875863464222190.correct : P1837875863464222190.Spec := by
  intro n
  simp only [A292650, Nat.add_sub_cancel]

end A292650

/-! ## A292650.P3405898879675086634

`A292655(n+1)-(A001478(n+1)+A000572(n+1))`
-/

namespace A292650.P3405898879675086634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292655 (n + 1) - (A001478 (n + 1) + A000572 (n + 1))

end

end A292650.P3405898879675086634

namespace A292650

/-- `A292655(n+1)-(A001478(n+1)+A000572(n+1))` -/
def P3405898879675086634.Spec : Prop :=
  ∀ n, P3405898879675086634.a n = A292650 (n + 1)

end A292650

/-! ## A292650.P5530110151201381384

`A368942(A100752(n+1))-2`
-/

namespace A292650.P5530110151201381384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368942 (A100752 (n + 1)).toNat - 2

end

end A292650.P5530110151201381384

namespace A292650

/-- `A368942(A100752(n+1))-2` -/
def P5530110151201381384.Spec : Prop :=
  ∀ n, P5530110151201381384.a n = A292650 (n + 1)

end A292650

/-!
# A292651: Rank of n*Pi when all the numbers j*e and k*Pi, for j>=1, k>=1, are jointly ranked.

The programs for A292651, the canonical program `A292651.P14634784017642568073` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292651 has offset 1).

The definition of A292651 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292651.P14634784017642568073

`floor((π/e+1)*(n+1))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292651

/-- `floor((π/e+1)*(n+1))` -/
def P14634784017642568073.Spec : Prop :=
  ∀ n, P14634784017642568073.a n = A292651 (n + 1)

theorem P14634784017642568073.correct : P14634784017642568073.Spec := by
  intro n
  simp only [A292651, Nat.add_sub_cancel]

end A292651

/-! ## A292651.P11680957884215915775

`A292656(1+n)-A022844(n+1)`
-/

namespace A292651.P11680957884215915775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292656 (1 + n) - A022844 (n + 1)

end

end A292651.P11680957884215915775

namespace A292651

/-- `A292656(1+n)-A022844(n+1)` -/
def P11680957884215915775.Spec : Prop :=
  ∀ n, P11680957884215915775.a n = A292651 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11680957884215915775.correct : P11680957884215915775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292651] [A292651.P11680957884215915775.a, A292651.P14634784017642568073.a] [A022844, A022844.P11976428228251050705.a, A292656, A292656.P16638424281088665946.a]

end A292651

/-! ## A292651.P12963843433544384166

`A292656(n+1)%A022844(A000027(n+1))`
-/

namespace A292651.P12963843433544384166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A292656 (n + 1)) (A022844 (A000027 (n + 1)).toNat)

end

end A292651.P12963843433544384166

namespace A292651

/-- `A292656(n+1)%A022844(A000027(n+1))` -/
def P12963843433544384166.Spec : Prop :=
  ∀ n, P12963843433544384166.a n = A292651 (n + 1)

end A292651

/-! ## A292651.P10821803863891767210

`comp[A292650(n+1)-1]+1`
-/

namespace A292651.P10821803863891767210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292650 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A292651.P10821803863891767210

namespace A292651

/-- `comp[A292650(n+1)-1]+1` -/
def P10821803863891767210.Spec : Prop :=
  ∀ n, (P10821803863891767210.a n : ℤ) = A292651 (n + 1)

end A292651

/-! ## A292651.P10862477580694148040

`A097369(A190007(n+1))`
-/

namespace A292651.P10862477580694148040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097369 (A190007 (n + 1)).toNat

end

end A292651.P10862477580694148040

namespace A292651

/-- `A097369(A190007(n+1))` -/
def P10862477580694148040.Spec : Prop :=
  ∀ n, P10862477580694148040.a n = A292651 (n + 1)

end A292651

/-!
# A292652: Rank of n*cos(1) when all the numbers j*cos(1) and k*sin(1), for j>=1, k>=1, are jointly ranked.

The programs for A292652, the canonical program `A292652.P9827937049489949386` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292652 has offset 1).

The definition of A292652 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292652.P16220377770503557885

`floor((cot(1)+1)*(n+1))`
-/

namespace A292652.P16220377770503557885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.cot (1 : ℝ) + 1) * (n + 1 : ℝ)⌋

end

end A292652.P16220377770503557885

namespace A292652

/-- `floor((cot(1)+1)*(n+1))` -/
def P16220377770503557885.Spec : Prop :=
  ∀ n, P16220377770503557885.a n = A292652 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16220377770503557885.correct : P16220377770503557885.Spec := by
  sequence_tactic Tactics.unfold_references [A292652] [A292652.P16220377770503557885.a, A292652.P9827937049489949386.a] [A108120, A108120.P1406995678368216070.a, A189757, A189757.P6330049415454840961.a] {features := []}

end A292652

/-! ## A292652.P17887280609511527283

`ceil((n+1)/tan(1)+n)`
-/

namespace A292652.P17887280609511527283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.tan (1 : ℝ) + (n : ℝ)⌉

end

end A292652.P17887280609511527283

namespace A292652

/-- `ceil((n+1)/tan(1)+n)` -/
def P17887280609511527283.Spec : Prop :=
  ∀ n, P17887280609511527283.a n = A292652 (n + 1)

end A292652

/-! ## A292652.P13831304542866909004

`ceil((n+1)*cot(1)+n)`
-/

namespace A292652.P13831304542866909004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) * Real.cot (1 : ℝ) + (n : ℝ)⌉

end

end A292652.P13831304542866909004

namespace A292652

/-- `ceil((n+1)*cot(1)+n)` -/
def P13831304542866909004.Spec : Prop :=
  ∀ n, P13831304542866909004.a n = A292652 (n + 1)

end A292652

/-! ## A292652.P11146206878385641602

`floor((n+1)/tan(1)+n+1)`
-/

namespace A292652.P11146206878385641602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.tan (1 : ℝ) + (n + 1 : ℝ)⌋

end

end A292652.P11146206878385641602

namespace A292652

/-- `floor((n+1)/tan(1)+n+1)` -/
def P11146206878385641602.Spec : Prop :=
  ∀ n, P11146206878385641602.a n = A292652 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11146206878385641602.correct : P11146206878385641602.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292652] [A292652.P11146206878385641602.a, A292652.P9827937049489949386.a] [A108120, A108120.P1406995678368216070.a, A189757, A189757.P6330049415454840961.a]

end A292652

/-! ## A292652.P9827937049489949386

`A189757(n+1)-A108120(n+1)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292652

/-- `A189757(n+1)-A108120(n+1)` -/
def P9827937049489949386.Spec : Prop :=
  ∀ n, P9827937049489949386.a n = A292652 (n + 1)

theorem P9827937049489949386.correct : P9827937049489949386.Spec := by
  intro n
  simp only [A292652, Nat.add_sub_cancel]

end A292652

/-! ## A292652.P17682059799353843481

`fp[fp[(n+1)/tan(1)+n]]`
-/

namespace A292652.P17682059799353843481
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) / Real.tan (1 : ℝ) + (n : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A292652.P17682059799353843481

namespace A292652

/-- `fp[fp[(n+1)/tan(1)+n]]` -/
def P17682059799353843481.Spec : Prop :=
  ∀ n, (P17682059799353843481.a n : ℤ) = A292652 (n + 1)

end A292652

/-! ## A292652.P12107410660819853530

`fp[fp[(n+1)*cot(1)+n]]`
-/

namespace A292652.P12107410660819853530
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * Real.cot (1 : ℝ) + (n : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A292652.P12107410660819853530

namespace A292652

/-- `fp[fp[(n+1)*cot(1)+n]]` -/
def P12107410660819853530.Spec : Prop :=
  ∀ n, (P12107410660819853530.a n : ℤ) = A292652 (n + 1)

end A292652

/-!
# A292653: Rank of n*sin(1) when all the numbers j*cos(1) and k*sin(1), for j>=1, k>=1, are jointly ranked.

The programs for A292653, the canonical program `A292653.P3390227685089647685` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292653 has offset 1).

The definition of A292653 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292653.P3390227685089647685

`comp[floor(n/tan(1)+n)]`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292653

/-- `comp[floor(n/tan(1)+n)]` -/
def P3390227685089647685.Spec : Prop :=
  ∀ n, (P3390227685089647685.a n : ℤ) = A292653 (n + 1)

theorem P3390227685089647685.correct : P3390227685089647685.Spec := by
  intro n
  simp only [A292653, Nat.add_sub_cancel]

end A292653

/-! ## A292653.P17241137949705891512

`floor((tan(1)+1)*(n+1))`
-/

namespace A292653.P17241137949705891512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.tan (1 : ℝ) + 1) * (n + 1 : ℝ)⌋

end

end A292653.P17241137949705891512

namespace A292653

/-- `floor((tan(1)+1)*(n+1))` -/
def P17241137949705891512.Spec : Prop :=
  ∀ n, P17241137949705891512.a n = A292653 (n + 1)

end A292653

/-! ## A292653.P6273765954119011229

`ceil((n+1)*tan(1)+n)`
-/

namespace A292653.P6273765954119011229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) * Real.tan (1 : ℝ) + (n : ℝ)⌉

end

end A292653.P6273765954119011229

namespace A292653

/-- `ceil((n+1)*tan(1)+n)` -/
def P6273765954119011229.Spec : Prop :=
  ∀ n, P6273765954119011229.a n = A292653 (n + 1)

end A292653

/-! ## A292653.P12985227416340613098

`ceil((n+1)/cot(1)+n)`
-/

namespace A292653.P12985227416340613098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.cot (1 : ℝ) + (n : ℝ)⌉

end

end A292653.P12985227416340613098

namespace A292653

/-- `ceil((n+1)/cot(1)+n)` -/
def P12985227416340613098.Spec : Prop :=
  ∀ n, P12985227416340613098.a n = A292653 (n + 1)

end A292653

/-! ## A292653.P2810627138309584653

`floor((n+1)/cot(1)+n+1)`
-/

namespace A292653.P2810627138309584653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.cot (1 : ℝ) + (n + 1 : ℝ)⌋

end

end A292653.P2810627138309584653

namespace A292653

/-- `floor((n+1)/cot(1)+n+1)` -/
def P2810627138309584653.Spec : Prop :=
  ∀ n, P2810627138309584653.a n = A292653 (n + 1)

end A292653

/-! ## A292653.P10260448029461096063

`fp[fp[(n+1)*tan(1)+n]]`
-/

namespace A292653.P10260448029461096063
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * Real.tan (1 : ℝ) + (n : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A292653.P10260448029461096063

namespace A292653

/-- `fp[fp[(n+1)*tan(1)+n]]` -/
def P10260448029461096063.Spec : Prop :=
  ∀ n, (P10260448029461096063.a n : ℤ) = A292653 (n + 1)

end A292653

/-! ## A292653.P12858974899196454607

`fp[fp[(n+1)/cot(1)+n]]`
-/

namespace A292653.P12858974899196454607
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) / Real.cot (1 : ℝ) + (n : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A292653.P12858974899196454607

namespace A292653

/-- `fp[fp[(n+1)/cot(1)+n]]` -/
def P12858974899196454607.Spec : Prop :=
  ∀ n, (P12858974899196454607.a n : ℤ) = A292653 (n + 1)

end A292653

/-! ## A292653.P6503221051330046261

`A008620(A038123(n+1))+n`
-/

namespace A292653.P6503221051330046261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A038123 (n + 1)).toNat + (n : ℤ)

end

end A292653.P6503221051330046261

namespace A292653

/-- `A008620(A038123(n+1))+n` -/
def P6503221051330046261.Spec : Prop :=
  ∀ n, P6503221051330046261.a n = A292653 (n + 1)

end A292653

/-!
# A292654: Rank of n when all the numbers h, j*e, k*Pi, for h>=1, j>=1, k>=1, are jointly ranked.

The programs for A292654, the canonical program `A292654.P15541501622060807161` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292654 has offset 1).

The definition of A292654 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292654.P14550885929616333883

`floor(A006594(n+1)+(n+1)/π)`
-/

namespace A292654.P14550885929616333883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006594 (n + 1) : ℝ) + (n + 1 : ℝ) / Real.pi⌋

end

end A292654.P14550885929616333883

namespace A292654

/-- `floor(A006594(n+1)+(n+1)/π)` -/
def P14550885929616333883.Spec : Prop :=
  ∀ n, P14550885929616333883.a n = A292654 (n + 1)

end A292654

/-! ## A292654.P1368189892137868598

`A292649(1+n)-A292663(n+1)+n`
-/

namespace A292654.P1368189892137868598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292649 (1 + n) - A292663 (n + 1) + (n : ℤ)

end

end A292654.P1368189892137868598

namespace A292654

/-- `A292649(1+n)-A292663(n+1)+n` -/
def P1368189892137868598.Spec : Prop :=
  ∀ n, P1368189892137868598.a n = A292654 (n + 1)

end A292654

/-! ## A292654.P15541501622060807161

`A059531(n+1)+A006594(n+1)-(n+1)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A292654

/-- `A059531(n+1)+A006594(n+1)-(n+1)` -/
def P15541501622060807161.Spec : Prop :=
  ∀ n, P15541501622060807161.a n = A292654 (n + 1)

theorem P15541501622060807161.correct : P15541501622060807161.Spec := by
  intro n
  simp only [A292654, Nat.add_sub_cancel]

end A292654

/-! ## A292654.P3801602253461055214

`A292647(n+1)-(3*(n+1)-A292649(n+1))`
-/

namespace A292654.P3801602253461055214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292647 (n + 1) - ((3 * (n + 1) : ℤ) - A292649 (n + 1))

end

end A292654.P3801602253461055214

namespace A292654

/-- `A292647(n+1)-(3*(n+1)-A292649(n+1))` -/
def P3801602253461055214.Spec : Prop :=
  ∀ n, P3801602253461055214.a n = A292654 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3801602253461055214.correct : P3801602253461055214.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292654] [A292654.P3801602253461055214.a, A292654.P15541501622060807161.a] [A006594, A006594.P9683677640447089103.a, A059531, A059531.P12119826754383152989.a, A292647, A292647.P9286592926911121667.a, A292649, A292649.P17765726387939033971.a, A296357, A296357.P7696242937586898584.a]

end A292654

/-! ## A292654.P14285429664100679600

`A001478(n+1)+A059531(n+1)+A006594(n+1)`
-/

namespace A292654.P14285429664100679600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) + (A059531 (n + 1) + A006594 (n + 1))

end

end A292654.P14285429664100679600

namespace A292654

/-- `A001478(n+1)+A059531(n+1)+A006594(n+1)` -/
def P14285429664100679600.Spec : Prop :=
  ∀ n, P14285429664100679600.a n = A292654 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14285429664100679600.correct : P14285429664100679600.Spec := by
  sequence_tactic Tactics.unfold_references [A292654] [A292654.P14285429664100679600.a, A292654.P15541501622060807161.a] [A001478, A001478.P11279598861711037921.a, A006594, A006594.P9683677640447089103.a, A059531, A059531.P12119826754383152989.a, A296357, A296357.P7696242937586898584.a] {features := []}

end A292654

/-! ## A292654.P8330800766204865065

`A032615(n+1)+A006594(n+1)`
-/

namespace A292654.P8330800766204865065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032615 (n + 1) + A006594 (n + 1)

end

end A292654.P8330800766204865065

namespace A292654

/-- `A032615(n+1)+A006594(n+1)` -/
def P8330800766204865065.Spec : Prop :=
  ∀ n, P8330800766204865065.a n = A292654 (n + 1)

end A292654

/-!
# A292655: Rank of n*e when all the numbers h, j*e, k*Pi, for h>=1, j>=1, k>=1, are jointly ranked. T.

The programs for A292655, there is no canonical definition to state claims against.
-/

/-! ## A292655.P1591799697290255719

`A022843(n+1)+∑[A054977(A340983(n)²)]`
-/

namespace A292655.P1591799697290255719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 (A340983 (n + 10) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022843 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292655.P1591799697290255719

/-! ## A292655.P16094043218747250686

`A115180(A000572(n+1))`
-/

namespace A292655.P16094043218747250686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115180 (A000572 (n + 1)).toNat

end

end A292655.P16094043218747250686

/-! ## A292655.P16390974233806704699

`A047203(floor(log2(A169777(2*n+7))))`
-/

namespace A292655.P16390974233806704699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047203 (Nat.log 2 (A169777 (2 * n + 7)).toNat)

end

end A292655.P16390974233806704699

/-! ## A292655.P17744217366627191090

`A020914(3*n+1)+A010052(A349402(n+1))`
-/

namespace A292655.P17744217366627191090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020914 (3 * n + 1) + A010052 (A349402 (n + 1)).toNat

end

end A292655.P17744217366627191090

/-! ## A292655.P10201856605385610587

`A189405(n+1)+A083025(A000110(n))`
-/

namespace A292655.P10201856605385610587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189405 (n + 1) + A083025 (A000110 n).toNat

end

end A292655.P10201856605385610587

/-!
# A292656: Rank of n*Pi when all the numbers h, j*e, k*Pi, for h>=1, j>=1, k>=1, are jointly ranked.

The programs for A292656, the canonical program `A292656.P16638424281088665946` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292656 has offset 1).

The definition of A292656 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292656.P17368768677617246360

`A022844(n+1)+floor((π/e+1)*(n+1))`
-/

namespace A292656.P17368768677617246360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022844 (n + 1) + ⌊(Real.pi / Real.exp 1 + 1) * (n + 1 : ℝ)⌋

end

end A292656.P17368768677617246360

namespace A292656

/-- `A022844(n+1)+floor((π/e+1)*(n+1))` -/
def P17368768677617246360.Spec : Prop :=
  ∀ n, P17368768677617246360.a n = A292656 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17368768677617246360.correct : P17368768677617246360.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292656] [A292656.P17368768677617246360.a, A292656.P16638424281088665946.a] [A022844, A022844.P11976428228251050705.a, A292651, A292651.P14634784017642568073.a]

end A292656

/-! ## A292656.P16638424281088665946

`A292651(1+n)+A022844(n+1)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292656

/-- `A292651(1+n)+A022844(n+1)` -/
def P16638424281088665946.Spec : Prop :=
  ∀ n, P16638424281088665946.a n = A292656 (n + 1)

theorem P16638424281088665946.correct : P16638424281088665946.Spec := by
  intro n
  simp only [A292656, Nat.add_sub_cancel]

end A292656

/-! ## A292656.P14593220862542054014

`∑[A286939(A058123(n+1))+5]`
-/

namespace A292656.P14593220862542054014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286939 (A058123 (n + 1)).toNat + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292656.P14593220862542054014

namespace A292656

/-- `∑[A286939(A058123(n+1))+5]` -/
def P14593220862542054014.Spec : Prop :=
  ∀ n, P14593220862542054014.a n = A292656 (n + 1)

end A292656

/-! ## A292656.P16145037711370521612

`∑[A064911(A281306(n))+5]`
-/

namespace A292656.P16145037711370521612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064911 (A281306 n).toNat + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292656.P16145037711370521612

namespace A292656

/-- `∑[A064911(A281306(n))+5]` -/
def P16145037711370521612.Spec : Prop :=
  ∀ n, P16145037711370521612.a n = A292656 (n + 1)

end A292656

/-! ## A292656.P14958910321585084316

`∑[A026492(A295862(n)-1)+4]`
-/

namespace A292656.P14958910321585084316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026492 (A295862 n - 1).toNat + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292656.P14958910321585084316

namespace A292656

/-- `∑[A026492(A295862(n)-1)+4]` -/
def P14958910321585084316.Spec : Prop :=
  ∀ n, P14958910321585084316.a n = A292656 (n + 1)

end A292656

/-!
# A292657: Rank of n when all the numbers h, j*cos(1), k*sin(1), for h>=1, j>=1, k>=1, are jointly ranked.

The programs for A292657, there is no canonical definition to state claims against.
-/

/-! ## A292657.P7618477921157104850

`A329840(1+n)+A108611(n)`
-/

namespace A292657.P7618477921157104850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329840 (1 + n) + A108611 n

end

end A292657.P7618477921157104850

/-! ## A292657.P11534843593876116305

`record[A330098(3*n+5)+A064680(n+1)]`
-/

namespace A292657.P11534843593876116305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330098 (3 * n + 5) + A064680 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292657.P11534843593876116305

/-! ## A292657.P7124137167871707746

`A107688(A094302(n+1))+A016825(n)`
-/

namespace A292657.P7124137167871707746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107688 (A094302 (n + 1)).toNat + A016825 n

end

end A292657.P7124137167871707746

/-! ## A292657.P11073564187556152218

`A016825(n)+A001876(A225626(n+1))`
-/

namespace A292657.P11073564187556152218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 n + A001876 (A225626 (n + 1)).toNat

end

end A292657.P11073564187556152218

/-! ## A292657.P6615146266385830281

`A327253(A298050(n+5))+A004767(n)`
-/

namespace A292657.P6615146266385830281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327253 (A298050 (n + 5)).toNat + A004767 n

end

end A292657.P6615146266385830281

/-!
# A292658: Rank of n*cos(1) when all the numbers h, j*cos(1), k*sin(1), for h>=1, j>=1, k>=1, are jointly ranked.

The programs for A292658, there is no canonical definition to state claims against.
-/

/-! ## A292658.P8326173723468415870

`A259361(A316965(∑[A215247(n+1)]))`
-/

namespace A292658.P8326173723468415870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215247 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A316965 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A292658.P8326173723468415870

/-! ## A292658.P14687229750645152158

`A026806(A020753(n+1))+2*n`
-/

namespace A292658.P14687229750645152158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026806 (A020753 (n + 1)).toNat + (2 * n : ℤ)

end

end A292658.P14687229750645152158

/-! ## A292658.P1626198377406245684

`A008615(A020753(n+1))+A005408(n)`
-/

namespace A292658.P1626198377406245684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (A020753 (n + 1)).toNat + A005408 n

end

end A292658.P1626198377406245684

/-! ## A292658.P15165657525445497090

`A089684(n+1)+A008615(A020753(n+1))`
-/

namespace A292658.P15165657525445497090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089684 (n + 1) + A008615 (A020753 (n + 1)).toNat

end

end A292658.P15165657525445497090

/-! ## A292658.P12688251005243157770

`A182774(n+1)+A004526(A020753(n+1))`
-/

namespace A292658.P12688251005243157770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182774 (n + 1) + A004526 (A020753 (n + 1)).toNat

end

end A292658.P12688251005243157770

/-!
# A292659: Rank of n*sin(1) when all the numbers h, j*cos(1), k*sin(1), for h>=1, j>=1, k>=1, are jointly ranked.

The programs for A292659, there is no canonical definition to state claims against.
-/

/-! ## A292659.P2116398505688584571

`A278040(n)+A022303(A156289(n+1))`
-/

namespace A292659.P2116398505688584571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278040 n + A022303 (A156289 (n + 1)).toNat

end

end A292659.P2116398505688584571

/-! ## A292659.P10070748639656040877

`A184821(n+1)+A010051(A027053(n+2))`
-/

namespace A292659.P10070748639656040877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184821 (n + 1) + A010051 (A027053 (n + 2)).toNat

end

end A292659.P10070748639656040877

/-! ## A292659.P2509393593214643786

`A004773(A028250(n+1))-A016389(A086645(n))`
-/

namespace A292659.P2509393593214643786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004773 (A028250 (n + 1)).toNat - A016389 (A086645 n).toNat

end

end A292659.P2509393593214643786

/-! ## A292659.P17297086690231599311

`A004773(A028250(n+1))-A262693(A101127(n))`
-/

namespace A292659.P17297086690231599311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004773 (A028250 (n + 1)).toNat - A262693 (A101127 n).toNat

end

end A292659.P17297086690231599311

/-! ## A292659.P12548347660007136038

`A020987(A364589(n))+A158919(n+1)+A140098(n+1)`
-/

namespace A292659.P12548347660007136038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020987 (A364589 n).toNat + (A158919 (n + 1) + A140098 (n + 1))

end

end A292659.P12548347660007136038

/-!
# A292660: Rank of n*sqrt(2) when all the numbers h*sqrt(2), j*sqrt(3), k*sqrt(5), for h>=1, j>=1, k>=1, are jointly ranked.

The programs for A292660, there is no canonical definition to state claims against.
-/

/-! ## A292660.P8384990323140433440

`A171974(n+1)+A118759(floor((n+1)*(2-1/e)))`
-/

namespace A292660.P8384990323140433440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171974 (n + 1) + A118759 ⌊(n + 1 : ℝ) * (2 - 1 / Real.exp 1)⌋.toNat

end

end A292660.P8384990323140433440

/-! ## A292660.P7294611280608059829

`A032766(A109259(n+1)%A336329(n+1))`
-/

namespace A292660.P7294611280608059829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 (Int.tmod (A109259 (n + 1)) (A336329 (n + 1))).toNat

end

end A292660.P7294611280608059829

/-!
# A292661: Rank of n*sqrt(3) when all the numbers h*sqrt(2), j*sqrt(3), k*sqrt(5), for h>=1, j>=1, k>=1, are jointly ranked.

The programs for A292661, there is no canonical definition to state claims against.
-/

/-! ## A292661.P16790283508992016934

`A133011(A192719(n+1))+3*n+1`
-/

namespace A292661.P16790283508992016934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133011 (A192719 (n + 1)).toNat + (3 * n + 1 : ℤ)

end

end A292661.P16790283508992016934

/-! ## A292661.P1232376525638785897

`A016789(n)-val(n+1, A151689(n))`
-/

namespace A292661.P1232376525638785897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n - (SequenceMachineLib.valuation (n + 1) (A151689 n).toNat : ℤ)

end

end A292661.P1232376525638785897

/-! ## A292661.P4483393554276814892

`Δ[A005449(n)]-val(n+1, A151689(n))`
-/

namespace A292661.P4483393554276814892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005449 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (SequenceMachineLib.valuation (n + 1) (A151689 n).toNat : ℤ)

end

end A292661.P4483393554276814892

/-! ## A292661.P658005480246692669

`3*n+A178334(A280188(n+1))+1`
-/

namespace A292661.P658005480246692669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) + (A178334 (A280188 (n + 1)).toNat + 1)

end

end A292661.P658005480246692669

/-! ## A292661.P3634597320298124130

`3*n+2-A080116(A023545(n+1))`
-/

namespace A292661.P3634597320298124130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n + 2 : ℤ) - A080116 (A023545 (n + 1)).toNat

end

end A292661.P3634597320298124130

/-! ## A292661.P15832822280366470147

`3*n+2-A324848(A255419(n+1))`
-/

namespace A292661.P15832822280366470147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n + 2 : ℤ) - A324848 (A255419 (n + 1)).toNat

end

end A292661.P15832822280366470147

/-! ## A292661.P4353316149787775822

`A000032(val(n+1, A151689(n)))+3*n`
-/

namespace A292661.P4353316149787775822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (SequenceMachineLib.valuation (n + 1) (A151689 n).toNat) + (3 * n : ℤ)

end

end A292661.P4353316149787775822

/-! ## A292661.P5312549271125159239

`A016789(n)-A000007(A280188(n+1))`
-/

namespace A292661.P5312549271125159239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n - A000007 (A280188 (n + 1)).toNat

end

end A292661.P5312549271125159239

/-! ## A292661.P8029561202218814094

`A008585(n)+A000032(val(n+1, A151689(n)))`
-/

namespace A292661.P8029561202218814094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 n + A000032 (SequenceMachineLib.valuation (n + 1) (A151689 n).toNat)

end

end A292661.P8029561202218814094

/-!
# A292662: Rank of n*sqrt(5) when all the numbers h*sqrt(2), j*sqrt(3), k*sqrt(5), for h>=1, j>=1, k>=1, are jointly ranked.

The programs for A292662, there is no canonical definition to state claims against.
-/

/-! ## A292662.P10035599237073944720

`A032766(A109260(1+n))%A080739(n)²`
-/

namespace A292662.P10035599237073944720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A032766 (A109260 (1 + n)).toNat) (A080739 n ^ 2)

end

end A292662.P10035599237073944720

/-! ## A292662.P10861674497980083510

`A032766(A109260(n+1))+C(n, A327347(n+1))`
-/

namespace A292662.P10861674497980083510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 (A109260 (n + 1)).toNat + (Nat.choose n (A327347 (n + 1)).toNat : ℤ)

end

end A292662.P10861674497980083510

/-! ## A292662.P4716484164959523191

`A032766(A109260(n+1))*A350070(A002269(n+1))`
-/

namespace A292662.P4716484164959523191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 (A109260 (n + 1)).toNat * A350070 (A002269 (n + 1)).toNat

end

end A292662.P4716484164959523191

/-!
# A292663: Rank of n*(e-1) when all the numbers j*(e-1) and k*e, for j>=1, k>=1, are jointly ranked.

The programs for A292663, the canonical program `A292663.P11006181685462935153` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292663 has offset 1).

The definition of A292663 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292663.P7417265590078409529

`floor((1+n)*(2-1/e))`
-/

namespace A292663.P7417265590078409529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) * (2 - 1 / Real.exp 1)⌋

end

end A292663.P7417265590078409529

namespace A292663

/-- `floor((1+n)*(2-1/e))` -/
def P7417265590078409529.Spec : Prop :=
  ∀ n, P7417265590078409529.a n = A292663 (n + 1)

end A292663

/-! ## A292663.P18058596391182272265

`∑[2-char[A022843(n)]]`
-/

namespace A292663.P18058596391182272265
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022843 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292663.P18058596391182272265

namespace A292663

/-- `∑[2-char[A022843(n)]]` -/
def P18058596391182272265.Spec : Prop :=
  ∀ n, P18058596391182272265.a n = A292663 (n + 1)

end A292663

/-! ## A292663.P270168696105701197

`Δ[n²-∑[A032634(n)]]`
-/

namespace A292663.P270168696105701197
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032634 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A292663.P270168696105701197

namespace A292663

/-- `Δ[n²-∑[A032634(n)]]` -/
def P270168696105701197.Spec : Prop :=
  ∀ n, P270168696105701197.a n = A292663 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P270168696105701197.correct : P270168696105701197.Spec := by
  sequence_tactic Tactics.window7_closers_references [A292663] [A292663.P270168696105701197.f2, A292663.P270168696105701197.f1, A292663.P270168696105701197.a, A292663.P11006181685462935153.f1, A292663.P11006181685462935153.a] [A032634, A032634.P6588867285997603959.a]

end A292663

/-! ## A292663.P5697281197673142397

`∑[char[A054385(1+n)]+1]`
-/

namespace A292663.P5697281197673142397
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054385 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292663.P5697281197673142397

namespace A292663

/-- `∑[char[A054385(1+n)]+1]` -/
def P5697281197673142397.Spec : Prop :=
  ∀ n, (P5697281197673142397.a n : ℤ) = A292663 (n + 1)

end A292663

/-! ## A292663.P11006181685462935153

`Δ[n²]-A032634(n+1)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292663

/-- `Δ[n²]-A032634(n+1)` -/
def P11006181685462935153.Spec : Prop :=
  ∀ n, P11006181685462935153.a n = A292663 (n + 1)

theorem P11006181685462935153.correct : P11006181685462935153.Spec := by
  intro n
  simp only [A292663, Nat.add_sub_cancel]

end A292663

/-! ## A292663.P10173309300142869508

`comp[comp[A022843(n+1)]+n]`
-/

namespace A292663.P10173309300142869508
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022843 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A292663.P10173309300142869508

namespace A292663

/-- `comp[comp[A022843(n+1)]+n]` -/
def P10173309300142869508.Spec : Prop :=
  ∀ n, (P10173309300142869508.a n : ℤ) = A292663 (n + 1)

end A292663

/-! ## A292663.P9169602405130950360

`comp[comp[A184589(n+1)+1]+n]`
-/

namespace A292663.P9169602405130950360
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184589 (n + 1) + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A292663.P9169602405130950360

namespace A292663

/-- `comp[comp[A184589(n+1)+1]+n]` -/
def P9169602405130950360.Spec : Prop :=
  ∀ n, (P9169602405130950360.a n : ℤ) = A292663 (n + 1)

end A292663

/-! ## A292663.P2881312038953196783

`4*(n+1)-(A292647(n+1)+1)`
-/

namespace A292663.P2881312038953196783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (n + 1) : ℤ) - (A292647 (n + 1) + 1)

end

end A292663.P2881312038953196783

namespace A292663

/-- `4*(n+1)-(A292647(n+1)+1)` -/
def P2881312038953196783.Spec : Prop :=
  ∀ n, P2881312038953196783.a n = A292663 (n + 1)

end A292663

/-! ## A292663.P7706945619477989752

`A016789(n)-A006594(n+1)`
-/

namespace A292663.P7706945619477989752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n - A006594 (n + 1)

end

end A292663.P7706945619477989752

namespace A292663

/-- `A016789(n)-A006594(n+1)` -/
def P7706945619477989752.Spec : Prop :=
  ∀ n, P7706945619477989752.a n = A292663 (n + 1)

end A292663

/-! ## A292663.P7595430403060776755

`A004767(n)-A292647(n+1)`
-/

namespace A292663.P7595430403060776755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 n - A292647 (n + 1)

end

end A292663.P7595430403060776755

namespace A292663

/-- `A004767(n)-A292647(n+1)` -/
def P7595430403060776755.Spec : Prop :=
  ∀ n, P7595430403060776755.a n = A292663 (n + 1)

end A292663

/-! ## A292663.P5885436462294463029

`A005843(n+1)-(A032634(n+1)+1)`
-/

namespace A292663.P5885436462294463029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (n + 1) - (A032634 (n + 1) + 1)

end

end A292663.P5885436462294463029

namespace A292663

/-- `A005843(n+1)-(A032634(n+1)+1)` -/
def P5885436462294463029.Spec : Prop :=
  ∀ n, P5885436462294463029.a n = A292663 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5885436462294463029.correct : P5885436462294463029.Spec := by
  sequence_tactic Tactics.unfold_references [A292663] [A292663.P5885436462294463029.a, A292663.P11006181685462935153.f1, A292663.P11006181685462935153.a] [A005843, A005843.P3167286115683555970.a, A032634, A032634.P6588867285997603959.a] {features := []}

end A292663

/-! ## A292663.P2867756040398106911

`A000217(2*n+1)-(A032634(n+1)+A000217(2*n))`
-/

namespace A292663.P2867756040398106911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (2 * n + 1) - (A032634 (n + 1) + A000217 (2 * n))

end

end A292663.P2867756040398106911

namespace A292663

/-- `A000217(2*n+1)-(A032634(n+1)+A000217(2*n))` -/
def P2867756040398106911.Spec : Prop :=
  ∀ n, P2867756040398106911.a n = A292663 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2867756040398106911.correct : P2867756040398106911.Spec := by
  sequence_tactic Tactics.unfold_references [A292663] [A292663.P2867756040398106911.a, A292663.P11006181685462935153.f1, A292663.P11006181685462935153.a] [A000217, A000217.P10269402890581615239.a, A032634, A032634.P6588867285997603959.a] {features := ["choose"]}

end A292663

/-! ## A292663.P3810453028753339761

`record[n+1-A032634(A066043(n+2)/2)]`
-/

namespace A292663.P3810453028753339761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A032634 (SequenceMachineLib.roundAway ((A066043 (n + 2) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292663.P3810453028753339761

namespace A292663

/-- `record[n+1-A032634(A066043(n+2)/2)]` -/
def P3810453028753339761.Spec : Prop :=
  ∀ n, P3810453028753339761.a n = A292663 (n + 1)

end A292663

/-! ## A292663.P4814178487402778865

`A066043(2*(n+1))-(A032634(n+1)+1)`
-/

namespace A292663.P4814178487402778865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066043 (2 * (n + 1)) - (A032634 (n + 1) + 1)

end

end A292663.P4814178487402778865

namespace A292663

/-- `A066043(2*(n+1))-(A032634(n+1)+1)` -/
def P4814178487402778865.Spec : Prop :=
  ∀ n, P4814178487402778865.a n = A292663 (n + 1)

end A292663

/-! ## A292663.P18401747318767852715

`A065033(2*n+1)-A032634(n+1)+n`
-/

namespace A292663.P18401747318767852715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (2 * n + 1) - A032634 (n + 1) + (n : ℤ)

end

end A292663.P18401747318767852715

namespace A292663

/-- `A065033(2*n+1)-A032634(n+1)+n` -/
def P18401747318767852715.Spec : Prop :=
  ∀ n, P18401747318767852715.a n = A292663 (n + 1)

end A292663

/-!
# A292664: Rank of n*e when all the numbers j*(e-1) and k*e, for j>=1, k>=1, are jointly ranked.

The programs for A292664, the canonical program `A292664.P8404220288731294852` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292664 has offset 1).

The definition of A292664 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292664.P7869034110955245220

`comp[floor(e*n)]+1+n`
-/

namespace A292664.P7869034110955245220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.exp 1 * (n : ℝ)⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + (1 + n)

end

end A292664.P7869034110955245220

namespace A292664

/-- `comp[floor(e*n)]+1+n` -/
def P7869034110955245220.Spec : Prop :=
  ∀ n, (P7869034110955245220.a n : ℤ) = A292664 (n + 1)

end A292664

/-! ## A292664.P8404220288731294852

`floor(A330179(n+1)/3+n+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A292664

/-- `floor(A330179(n+1)/3+n+1)` -/
def P8404220288731294852.Spec : Prop :=
  ∀ n, P8404220288731294852.a n = A292664 (n + 1)

theorem P8404220288731294852.correct : P8404220288731294852.Spec := by
  intro n
  simp only [A292664, Nat.add_sub_cancel]

end A292664

/-! ## A292664.P9960059637274390948

`ceil((A292666(n+1)-1)/2+1+n)`
-/

namespace A292664.P9960059637274390948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A292666 (n + 1) - 1 : ℚ) / 2 + 1 + (n : ℚ)⌉

end

end A292664.P9960059637274390948

namespace A292664

/-- `ceil((A292666(n+1)-1)/2+1+n)` -/
def P9960059637274390948.Spec : Prop :=
  ∀ n, P9960059637274390948.a n = A292664 (n + 1)

end A292664

/-! ## A292664.P7941079895712176935

`∑[char[A000210(n+1)]+2]`
-/

namespace A292664.P7941079895712176935
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000210 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292664.P7941079895712176935

namespace A292664

/-- `∑[char[A000210(n+1)]+2]` -/
def P7941079895712176935.Spec : Prop :=
  ∀ n, (P7941079895712176935.a n : ℤ) = A292664 (n + 1)

end A292664

/-! ## A292664.P3120703578387309478

`record[A328399(n)+A054385(A008619(n))]`
-/

namespace A292664.P3120703578387309478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328399 n + A054385 (A008619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292664.P3120703578387309478

namespace A292664

/-- `record[A328399(n)+A054385(A008619(n))]` -/
def P3120703578387309478.Spec : Prop :=
  ∀ n, P3120703578387309478.a n = A292664 (n + 1)

end A292664

/-! ## A292664.P1905188186355662308

`A020725(A054385(n+1)+n)`
-/

namespace A292664.P1905188186355662308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A054385 (n + 1) + (n : ℤ)).toNat

end

end A292664.P1905188186355662308

namespace A292664

/-- `A020725(A054385(n+1)+n)` -/
def P1905188186355662308.Spec : Prop :=
  ∀ n, P1905188186355662308.a n = A292664 (n + 1)

end A292664

/-! ## A292664.P2893797658110936275

`A023443(A054385(n+1)+n+2)`
-/

namespace A292664.P2893797658110936275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A054385 (n + 1) + (n + 2 : ℤ)).toNat

end

end A292664.P2893797658110936275

namespace A292664

/-- `A023443(A054385(n+1)+n+2)` -/
def P2893797658110936275.Spec : Prop :=
  ∀ n, P2893797658110936275.a n = A292664 (n + 1)

end A292664

/-! ## A292664.P17585101259748198291

`record[A263111(n)+A054385(A263111(n))]`
-/

namespace A292664.P17585101259748198291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263111 n + A054385 (A263111 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292664.P17585101259748198291

namespace A292664

/-- `record[A263111(n)+A054385(A263111(n))]` -/
def P17585101259748198291.Spec : Prop :=
  ∀ n, P17585101259748198291.a n = A292664 (n + 1)

end A292664

/-! ## A292664.P15644985401752196274

`A028242(2*(A054385(n+1)+n))`
-/

namespace A292664.P15644985401752196274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (2 * (A054385 (n + 1) + (n : ℤ))).toNat

end

end A292664.P15644985401752196274

namespace A292664

/-- `A028242(2*(A054385(n+1)+n))` -/
def P15644985401752196274.Spec : Prop :=
  ∀ n, P15644985401752196274.a n = A292664 (n + 1)

end A292664

/-! ## A292664.P5180739735398388534

`record[A101504(n)+A054385(A101504(n))]`
-/

namespace A292664.P5180739735398388534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101504 n + A054385 (A101504 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292664.P5180739735398388534

namespace A292664

/-- `record[A101504(n)+A054385(A101504(n))]` -/
def P5180739735398388534.Spec : Prop :=
  ∀ n, P5180739735398388534.a n = A292664 (n + 1)

end A292664

/-!
# A292665: Rank of n*(e-1) when all the numbers j*(e-1) and k*(e+1), for j>=1, k>=1, are jointly ranked.

The programs for A292665, the canonical program `A292665.P4146152898967565164` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292665 has offset 1).

The definition of A292665 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292665.P2155020997574702829

`comp[A292666(1+n)-1]+1`
-/

namespace A292665.P2155020997574702829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292666 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A292665.P2155020997574702829

namespace A292665

/-- `comp[A292666(1+n)-1]+1` -/
def P2155020997574702829.Spec : Prop :=
  ∀ n, (P2155020997574702829.a n : ℤ) = A292665 (n + 1)

end A292665

/-! ## A292665.P4146152898967565164

`comp[A184590(1+2*n)]+1`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292665

/-- `comp[A184590(1+2*n)]+1` -/
def P4146152898967565164.Spec : Prop :=
  ∀ n, (P4146152898967565164.a n : ℤ) = A292665 (n + 1)

theorem P4146152898967565164.correct : P4146152898967565164.Spec := by
  intro n
  simp only [A292665, Nat.add_sub_cancel]

end A292665

/-! ## A292665.P87539349397392764

`A292646(2*(n+1))-2*(n+1)`
-/

namespace A292665.P87539349397392764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292646 (2 * (n + 1)) - (2 * (n + 1) : ℤ)

end

end A292665.P87539349397392764

namespace A292665

/-- `A292646(2*(n+1))-2*(n+1)` -/
def P87539349397392764.Spec : Prop :=
  ∀ n, P87539349397392764.a n = A292665 (n + 1)

end A292665

/-! ## A292665.P14783059211253522492

`A189519(2*(n+1))-A000572(2*(n+1))`
-/

namespace A292665.P14783059211253522492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189519 (2 * (n + 1)) - A000572 (2 * (n + 1))

end

end A292665.P14783059211253522492

namespace A292665

/-- `A189519(2*(n+1))-A000572(2*(n+1))` -/
def P14783059211253522492.Spec : Prop :=
  ∀ n, P14783059211253522492.a n = A292665 (n + 1)

end A292665

/-! ## A292665.P276760902821242422

`A004396(A330180(n+1))`
-/

namespace A292665.P276760902821242422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A330180 (n + 1)).toNat

end

end A292665.P276760902821242422

namespace A292665

/-- `A004396(A330180(n+1))` -/
def P276760902821242422.Spec : Prop :=
  ∀ n, P276760902821242422.a n = A292665 (n + 1)

end A292665

/-! ## A292665.P13963742596448837838

`A189522(n+1)-A000210(n+1)`
-/

namespace A292665.P13963742596448837838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189522 (n + 1) - A000210 (n + 1)

end

end A292665.P13963742596448837838

namespace A292665

/-- `A189522(n+1)-A000210(n+1)` -/
def P13963742596448837838.Spec : Prop :=
  ∀ n, P13963742596448837838.a n = A292665 (n + 1)

end A292665

/-! ## A292665.P14080162699409362695

`A002264(A330180(2*(n+1)))`
-/

namespace A292665.P14080162699409362695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A330180 (2 * (n + 1))).toNat

end

end A292665.P14080162699409362695

namespace A292665

/-- `A002264(A330180(2*(n+1)))` -/
def P14080162699409362695.Spec : Prop :=
  ∀ n, P14080162699409362695.a n = A292665 (n + 1)

end A292665

/-!
# A292666: Rank of n*(e+1) when all the numbers j*(e-1) and k*(e+1), for j>=1, k>=1, are jointly ranked.

The programs for A292666, the canonical program `A292666.P16137424853136077463` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292666 has offset 1).

The definition of A292666 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292666.P9242112156289479529

`floor((2*A330179(n+1)+1)/3)`
-/

namespace A292666.P9242112156289479529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * A330179 (n + 1) + 1 : ℚ) / 3⌋

end

end A292666.P9242112156289479529

namespace A292666

/-- `floor((2*A330179(n+1)+1)/3)` -/
def P9242112156289479529.Spec : Prop :=
  ∀ n, P9242112156289479529.a n = A292666 (n + 1)

end A292666

/-! ## A292666.P16137424853136077463

`A189523(n+1)-A000572(n+1)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A292666

/-- `A189523(n+1)-A000572(n+1)` -/
def P16137424853136077463.Spec : Prop :=
  ∀ n, P16137424853136077463.a n = A292666 (n + 1)

theorem P16137424853136077463.correct : P16137424853136077463.Spec := by
  intro n
  simp only [A292666, Nat.add_sub_cancel]

end A292666

/-! ## A292666.P4418720958284364811

`A330179(n+1)-A054385(n+1)`
-/

namespace A292666.P4418720958284364811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330179 (n + 1) - A054385 (n + 1)

end

end A292666.P4418720958284364811

namespace A292666

/-- `A330179(n+1)-A054385(n+1)` -/
def P4418720958284364811.Spec : Prop :=
  ∀ n, P4418720958284364811.a n = A292666 (n + 1)

end A292666

/-! ## A292666.P18020485370649400255

`A054385((1+n)*2)`
-/

namespace A292666.P18020485370649400255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054385 ((1 + n) * 2)

end

end A292666.P18020485370649400255

namespace A292666

/-- `A054385((1+n)*2)` -/
def P18020485370649400255.Spec : Prop :=
  ∀ n, P18020485370649400255.a n = A292666 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18020485370649400255.correct : P18020485370649400255.Spec := by
  sequence_tactic Tactics.unfold_references [A292666] [A292666.P18020485370649400255.a, A292666.P16137424853136077463.a] [A000572, A000572.P3578859663019225295.a, A054385, A054385.P13327735877817480647.a, A189523, A189523.P10443734360291970356.a, A014246, A014246.P5171102780274933907.a, A022843, A022843.P5357273111751487291.a] {features := []}

end A292666

/-! ## A292666.P6693268867826965660

`A184590(Δ[n²])+1`
-/

namespace A292666.P6693268867826965660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184590 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A292666.P6693268867826965660

namespace A292666

/-- `A184590(Δ[n²])+1` -/
def P6693268867826965660.Spec : Prop :=
  ∀ n, P6693268867826965660.a n = A292666 (n + 1)

end A292666

/-! ## A292666.P12527139905261130613

`floor(A330179(2*(n+1))/3)`
-/

namespace A292666.P12527139905261130613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A330179 (2 * (n + 1)) : ℚ) / 3⌋

end

end A292666.P12527139905261130613

namespace A292666

/-- `floor(A330179(2*(n+1))/3)` -/
def P12527139905261130613.Spec : Prop :=
  ∀ n, P12527139905261130613.a n = A292666 (n + 1)

end A292666

/-! ## A292666.P11819342666944338386

`record[A054385(and(n, n+1)+2)]`
-/

namespace A292666.P11819342666944338386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054385 (Nat.land n (n + 1) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292666.P11819342666944338386

namespace A292666

/-- `record[A054385(and(n, n+1)+2)]` -/
def P11819342666944338386.Spec : Prop :=
  ∀ n, P11819342666944338386.a n = A292666 (n + 1)

end A292666

/-! ## A292666.P16026203666745161729

`record[A054385((n+1)%4+n+1)]`
-/

namespace A292666.P16026203666745161729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054385 ((n + 1) % 4 + (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292666.P16026203666745161729

namespace A292666

/-- `record[A054385((n+1)%4+n+1)]` -/
def P16026203666745161729.Spec : Prop :=
  ∀ n, P16026203666745161729.a n = A292666 (n + 1)

end A292666

/-! ## A292666.P4837906476984991543

`record[A054385(A133265(n))]`
-/

namespace A292666.P4837906476984991543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054385 (A133265 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292666.P4837906476984991543

namespace A292666

/-- `record[A054385(A133265(n))]` -/
def P4837906476984991543.Spec : Prop :=
  ∀ n, P4837906476984991543.a n = A292666 (n + 1)

end A292666

/-! ## A292666.P2905621478354480508

`record[A054385(2*A328399(n))]`
-/

namespace A292666.P2905621478354480508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054385 (2 * A328399 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292666.P2905621478354480508

namespace A292666

/-- `record[A054385(2*A328399(n))]` -/
def P2905621478354480508.Spec : Prop :=
  ∀ n, P2905621478354480508.a n = A292666 (n + 1)

end A292666

/-! ## A292666.P164966805409219576

`record[A054385(3-A020639(n+1)+n)]`
-/

namespace A292666.P164966805409219576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054385 (3 - A020639 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292666.P164966805409219576

namespace A292666

/-- `record[A054385(3-A020639(n+1)+n)]` -/
def P164966805409219576.Spec : Prop :=
  ∀ n, P164966805409219576.a n = A292666 (n + 1)

end A292666

/-! ## A292666.P7522597248795822150

`A276853(n+1)-A014246(2*(n+1))`
-/

namespace A292666.P7522597248795822150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276853 (n + 1) - A014246 (2 * (n + 1))

end

end A292666.P7522597248795822150

namespace A292666

/-- `A276853(n+1)-A014246(2*(n+1))` -/
def P7522597248795822150.Spec : Prop :=
  ∀ n, P7522597248795822150.a n = A292666 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7522597248795822150.correct : P7522597248795822150.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292666] [A292666.P7522597248795822150.a, A292666.P16137424853136077463.a] [A000572, A000572.P3578859663019225295.a, A014246, A014246.P5171102780274933907.a, A189523, A189523.P10443734360291970356.a, A276853, A276853.P13809500962673387750.a, A054385, A054385.P13327735877817480647.a, A022843, A022843.P5357273111751487291.a]

end A292666

/-! ## A292666.P1683393233943527673

`A022806(2*(n+1))-A276853(n+1)`
-/

namespace A292666.P1683393233943527673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022806 (2 * (n + 1)) - A276853 (n + 1)

end

end A292666.P1683393233943527673

namespace A292666

/-- `A022806(2*(n+1))-A276853(n+1)` -/
def P1683393233943527673.Spec : Prop :=
  ∀ n, P1683393233943527673.a n = A292666 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1683393233943527673.correct : P1683393233943527673.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292666] [A292666.P1683393233943527673.a, A292666.P16137424853136077463.a] [A000572, A000572.P3578859663019225295.a, A022806, A022806.P955735887301753164.a, A189523, A189523.P10443734360291970356.a, A276853, A276853.P13809500962673387750.a, A022843, A022843.P5357273111751487291.a, A054385, A054385.P13327735877817480647.a, A014246, A014246.P5171102780274933907.a]

end A292666

/-! ## A292666.P13219767033501643267

`record[A054385(n+2)/A009531(n+1)²]`
-/

namespace A292666.P13219767033501643267
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054385 (n + 2) : ℚ) / (A009531 (n + 1) ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292666.P13219767033501643267

namespace A292666

/-- `record[A054385(n+2)/A009531(n+1)²]` -/
def P13219767033501643267.Spec : Prop :=
  ∀ n, P13219767033501643267.a n = (A292666 (n + 1) : ℚ)

end A292666

/-! ## A292666.P7126002738436887722

`A022843(2*(n+1))-A014246(2*(n+1))`
-/

namespace A292666.P7126002738436887722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022843 (2 * (n + 1)) - A014246 (2 * (n + 1))

end

end A292666.P7126002738436887722

namespace A292666

/-- `A022843(2*(n+1))-A014246(2*(n+1))` -/
def P7126002738436887722.Spec : Prop :=
  ∀ n, P7126002738436887722.a n = A292666 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7126002738436887722.correct : P7126002738436887722.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292666] [A292666.P7126002738436887722.a, A292666.P16137424853136077463.a] [A000572, A000572.P3578859663019225295.a, A014246, A014246.P5171102780274933907.a, A022843, A022843.P5357273111751487291.a, A189523, A189523.P10443734360291970356.a, A054385, A054385.P13327735877817480647.a]

end A292666

/-! ## A292666.P2810907546420294509

`comp[A292665(n+1)-1]+1`
-/

namespace A292666.P2810907546420294509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292665 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A292666.P2810907546420294509

namespace A292666

/-- `comp[A292665(n+1)-1]+1` -/
def P2810907546420294509.Spec : Prop :=
  ∀ n, (P2810907546420294509.a n : ℤ) = A292666 (n + 1)

end A292666

/-! ## A292666.P15173735243617318086

`record[A054385(A009531(n+1+n)+n+1)]`
-/

namespace A292666.P15173735243617318086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054385 (A009531 (n + 1 + n) + (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292666.P15173735243617318086

namespace A292666

/-- `record[A054385(A009531(n+1+n)+n+1)]` -/
def P15173735243617318086.Spec : Prop :=
  ∀ n, P15173735243617318086.a n = A292666 (n + 1)

end A292666

/-! ## A292666.P6910023967241070549

`record[A054385(2*A263111(n))]`
-/

namespace A292666.P6910023967241070549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054385 (2 * A263111 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292666.P6910023967241070549

namespace A292666

/-- `record[A054385(2*A263111(n))]` -/
def P6910023967241070549.Spec : Prop :=
  ∀ n, P6910023967241070549.a n = A292666 (n + 1)

end A292666

/-! ## A292666.P3382421768068420873

`A004396(A330179(n+1))`
-/

namespace A292666.P3382421768068420873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A330179 (n + 1)).toNat

end

end A292666.P3382421768068420873

namespace A292666

/-- `A004396(A330179(n+1))` -/
def P3382421768068420873.Spec : Prop :=
  ∀ n, P3382421768068420873.a n = A292666 (n + 1)

end A292666

/-! ## A292666.P9583079542239528438

`A108599(A276853(n+1))`
-/

namespace A292666.P9583079542239528438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108599 (A276853 (n + 1)).toNat

end

end A292666.P9583079542239528438

namespace A292666

/-- `A108599(A276853(n+1))` -/
def P9583079542239528438.Spec : Prop :=
  ∀ n, P9583079542239528438.a n = A292666 (n + 1)

end A292666

/-!
# A292668: Number of forests of exactly n (unlabeled) ordered rooted trees with a total of 2n non-root nodes.

The programs for A292668, there is no canonical definition to state claims against.
-/

/-! ## A292668.P11409494188840812823

`A275431(∑[4*n]+1)`
-/

namespace A292668.P11409494188840812823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275431 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A292668.P11409494188840812823

/-! ## A292668.P1270778391172700770

`record[gcd(A112467(n), A275431(n+1))]`
-/

namespace A292668.P1270778391172700770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A112467 n) (A275431 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292668.P1270778391172700770

/-! ## A292668.P7033008839833150829

`record[A275431(round(A004202(n+1)/2))]`
-/

namespace A292668.P7033008839833150829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275431 (SequenceMachineLib.roundAway ((A004202 (n + 1) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292668.P7033008839833150829

/-! ## A292668.P3057284130694690885

`record[and(A185917(n+1), A275431(n+1))]`
-/

namespace A292668.P3057284130694690885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A185917 (n + 1)) (A275431 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292668.P3057284130694690885

/-!
# A292670: Least number of symbols required to fill a grid of size n^2 X n^2 row by row in the greedy way such that in no row or column or n X n square any symbol occurs twice.

The programs for A292670, there is no canonical definition to state claims against.
-/

/-! ## A292670.P3852687663941740667

`A292671(A101374(n+1))`
-/

namespace A292670.P3852687663941740667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292671 (A101374 (n + 1)).toNat

end

end A292670.P3852687663941740667

/-!
# A292672: Least number of symbols required to fill a grid of size n X n row by row in the greedy way such that in any row or column or rectangular 2 X 2 block no symbol occurs twice.

The programs for A292672, there is no canonical definition to state claims against.
-/

/-! ## A292672.P10518450157298647865

`A292671(∑[char[1]+n]+1)`
-/

namespace A292672.P10518450157298647865
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292671 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A292672.P10518450157298647865

/-!
# A292673: Least number of symbols required to fill a grid of size n X n row by row in the greedy way such that in any row or column or rectangular 3 X 3 block no symbol occurs twice.

The programs for A292673, there is no canonical definition to state claims against.
-/

/-! ## A292673.P16000812781123334288

`A292671(A122553(n)+∑[n])`
-/

namespace A292673.P16000812781123334288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292671 (A122553 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A292673.P16000812781123334288

/-!
# A292674: Least number of symbols required to fill a grid of size n X n row by row in the greedy way such that in any row or column or rectangular 4 X 4 block no symbol occurs twice.

The programs for A292674, there is no canonical definition to state claims against.
-/

/-! ## A292674.P16868923617488171799

`A292671(A077169(n+1)-1)`
-/

namespace A292674.P16868923617488171799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292671 (A077169 (n + 1) - 1).toNat

end

end A292674.P16868923617488171799

/-!
# A292675: Least number of symbols required to fill a grid of size n X n row by row in the greedy way such that in any row or column or rectangular 5 X 5 block no symbol occurs twice.

The programs for A292675, there is no canonical definition to state claims against.
-/

/-! ## A292675.P7726304306002731825

`A292671(A077169(n)+n)`
-/

namespace A292675.P7726304306002731825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292671 (A077169 n + (n : ℤ)).toNat

end

end A292675.P7726304306002731825

/-! ## A292675.P16947849711585201537

`eq[A002828(n), A035115(n+1)]`
-/

namespace A292675.P16947849711585201537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035115 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A292675.P16947849711585201537

/-!
# A292677: Least number of symbols required to fill a grid of size n X n row by row in the greedy way such that in no row or column or 7 X 7 square any symbol occurs twice.

The programs for A292677, there is no canonical definition to state claims against.
-/

/-! ## A292677.P13557060325894784637

`A292671(∑[floor((n+1)²/A000032(n+2))+n]+1)`
-/

namespace A292677.P13557060325894784637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 1) ^ 2 : ℚ) / (A000032 (n + 2) : ℚ)⌋ + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292671 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A292677.P13557060325894784637

/-! ## A292677.P5185493900927190979

`∑[A005361(A317440(4^n))]`
-/

namespace A292677.P5185493900927190979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (A317440 (4 ^ n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292677.P5185493900927190979

/-! ## A292677.P9860844512719727405

`∑[A112739(∑[A033865(n+3)])]`
-/

namespace A292677.P9860844512719727405
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033865 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112739 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292677.P9860844512719727405

/-! ## A292677.P7611421641320516117

`∑[A167430(∑[A000015(2*n+1)])]`
-/

namespace A292677.P7611421641320516117
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167430 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292677.P7611421641320516117

/-!
# A292678: Least number of symbols required to fill a grid of size n X n row by row in the greedy way such that in any row or column or rectangular 8 X 8 block no symbol occurs twice.

The programs for A292678, there is no canonical definition to state claims against.
-/

/-! ## A292678.P17444324012336582079

`∑[A000005(char[8]+4^n)]`
-/

namespace A292678.P17444324012336582079
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 ((if ∃ j, f2 j = n then 1 else 0) + 4 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292678.P17444324012336582079

/-! ## A292678.P10153665310288279960

`(n+1)²-A184955(2*n)/6`
-/

namespace A292678.P10153665310288279960
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) - (A184955 (2 * n) : ℚ) / 6

end

end A292678.P10153665310288279960

/-! ## A292678.P8170994768308290970

`∑[Δ[n²]%A384070(3*n+1)]`
-/

namespace A292678.P8170994768308290970
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) (A384070 (3 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292678.P8170994768308290970

/-! ## A292678.P4049741442432064953

`eq[A072325(n+2), A272188(n)]`
-/

namespace A292678.P4049741442432064953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072325 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272188 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A292678.P4049741442432064953

/-!
# A292679: Least number of symbols required to fill a grid of size n X n row by row in the greedy way such that in any row or column or rectangular 9 X 9 block no symbol occurs twice.

The programs for A292679, there is no canonical definition to state claims against.
-/

/-! ## A292679.P6049941890554934391

`∑[A008619(A162502(n+1)%A105758(n+1))]`
-/

namespace A292679.P6049941890554934391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (Int.tmod (A162502 (n + 1)) (A105758 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A292679.P6049941890554934391

/-! ## A292679.P8305926294660354131

`or(A080151(n+1), A186717(A001612(n)))`
-/

namespace A292679.P8305926294660354131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A080151 (n + 1)) (A186717 (A001612 n).toNat)

end

end A292679.P8305926294660354131

/-! ## A292679.P8031497649780046759

`A102683(A102713(n+1))+A080151(n+1)`
-/

namespace A292679.P8031497649780046759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102683 (A102713 (n + 1)).toNat + A080151 (n + 1)

end

end A292679.P8031497649780046759

/-! ## A292679.P13505153776260316046

`or(A055641(A005586(3*n+4)), A080151(n+1))`
-/

namespace A292679.P13505153776260316046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A055641 (A005586 (3 * n + 4)).toNat) (A080151 (n + 1))

end

end A292679.P13505153776260316046

/-! ## A292679.P462779133827358228

`eq[A353349(n+1), A373088(n)]`
-/

namespace A292679.P462779133827358228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353349 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373088 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A292679.P462779133827358228

/-!
# A292680: Rule 6: 000, ..., 111 -> 0, 1, 1, 0, 0, 0, 0, 0.

The programs for A292680, the canonical program `A292680.P5442810627652405133` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292680 has offset 0).

The definition of A292680 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292680.P5442810627652405133

`and(2*xor(n, 2*n), -n)`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292680

/-- `and(2*xor(n, 2*n), -n)` -/
def P5442810627652405133.Spec : Prop :=
  ∀ n, P5442810627652405133.a n = A292680 n

theorem P5442810627652405133.correct : P5442810627652405133.Spec := by
  intro n
  simp only [A292680]

end A292680

/-! ## A292680.P11046216474618341897

`or(n, 2*xor(n, 2*n))-n`
-/

namespace A292680.P11046216474618341897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor n (2 * Nat.xor n (2 * n)) : ℤ) - (n : ℤ)

end

end A292680.P11046216474618341897

namespace A292680

/-- `or(n, 2*xor(n, 2*n))-n` -/
def P11046216474618341897.Spec : Prop :=
  ∀ n, P11046216474618341897.a n = A292680 n

end A292680

/-! ## A292680.P4316311854234990204

`xor(n, or(n, 2*xor(n, 2*n)))`
-/

namespace A292680.P4316311854234990204
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (Nat.lor n (2 * Nat.xor n (2 * n)))

end

end A292680.P4316311854234990204

namespace A292680

/-- `xor(n, or(n, 2*xor(n, 2*n)))` -/
def P4316311854234990204.Spec : Prop :=
  ∀ n, (P4316311854234990204.a n : ℤ) = A292680 n

end A292680

/-! ## A292680.P9710884936211499286

`and(n-2*n, 2*xor(n, 2*n))`
-/

namespace A292680.P9710884936211499286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((n : ℤ) - (2 * n : ℤ)) (2 * Nat.xor n (2 * n) : ℤ)

end

end A292680.P9710884936211499286

namespace A292680

/-- `and(n-2*n, 2*xor(n, 2*n))` -/
def P9710884936211499286.Spec : Prop :=
  ∀ n, P9710884936211499286.a n = A292680 n

end A292680

/-! ## A292680.P14887026363707043141

`and(-n, xor(n+n, (sqrt(n)+sqrt(n))²))`
-/

namespace A292680.P14887026363707043141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-(n : ℤ)) (Int.xor (n + n : ℤ) (SequenceMachineLib.roundAway ((Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ)) ^ 2)))

end

end A292680.P14887026363707043141

namespace A292680

/-- `and(-n, xor(n+n, (sqrt(n)+sqrt(n))²))` -/
def P14887026363707043141.Spec : Prop :=
  ∀ n, P14887026363707043141.a n = A292680 n

end A292680

/-! ## A292680.P10979714369162748850

`xor(2*xor(n, 2*n), and(n, 2*xor(n, 2*n)))`
-/

namespace A292680.P10979714369162748850
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * Nat.xor n (2 * n)) (Nat.land n (2 * Nat.xor n (2 * n)))

end

end A292680.P10979714369162748850

namespace A292680

/-- `xor(2*xor(n, 2*n), and(n, 2*xor(n, 2*n)))` -/
def P10979714369162748850.Spec : Prop :=
  ∀ n, (P10979714369162748850.a n : ℤ) = A292680 n

end A292680

/-! ## A292680.P13367157790607873680

`2*A292681(n)`
-/

namespace A292680.P13367157790607873680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A292681 n

end

end A292680.P13367157790607873680

namespace A292680

/-- `2*A292681(n)` -/
def P13367157790607873680.Spec : Prop :=
  ∀ n, P13367157790607873680.a n = A292680 n

end A292680

/-! ## A292680.P4778754724977922563

`or(n, A048726(n))-n`
-/

namespace A292680.P4778754724977922563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (A048726 n) - (n : ℤ)

end

end A292680.P4778754724977922563

namespace A292680

/-- `or(n, A048726(n))-n` -/
def P4778754724977922563.Spec : Prop :=
  ∀ n, P4778754724977922563.a n = A292680 n

end A292680

/-! ## A292680.P4011624845756376267

`or(n, A269161(n))-n`
-/

namespace A292680.P4011624845756376267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (A269161 n) - (n : ℤ)

end

end A292680.P4011624845756376267

namespace A292680

/-- `or(n, A269161(n))-n` -/
def P4011624845756376267.Spec : Prop :=
  ∀ n, P4011624845756376267.a n = A292680 n

end A292680

/-! ## A292680.P11587550054557388141

`and(A001489(n), A048726(n))`
-/

namespace A292680.P11587550054557388141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001489 n) (A048726 n)

end

end A292680.P11587550054557388141

namespace A292680

/-- `and(A001489(n), A048726(n))` -/
def P11587550054557388141.Spec : Prop :=
  ∀ n, P11587550054557388141.a n = A292680 n

end A292680

/-! ## A292680.P5040377802274361680

`and(A048726(n), A048727(n))`
-/

namespace A292680.P5040377802274361680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A048726 n) (A048727 n)

end

end A292680.P5040377802274361680

namespace A292680

/-- `and(A048726(n), A048727(n))` -/
def P5040377802274361680.Spec : Prop :=
  ∀ n, P5040377802274361680.a n = A292680 n

end A292680

/-! ## A292680.P7322663237854329577

`and(A048726(n), A114285(n))`
-/

namespace A292680.P7322663237854329577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A048726 n) (A114285 n)

end

end A292680.P7322663237854329577

namespace A292680

/-- `and(A048726(n), A114285(n))` -/
def P7322663237854329577.Spec : Prop :=
  ∀ n, P7322663237854329577.a n = A292680 n

end A292680

/-! ## A292680.P6204138347061082124

`and(A048726(n), A269160(n))`
-/

namespace A292680.P6204138347061082124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A048726 n) (A269160 n)

end

end A292680.P6204138347061082124

namespace A292680

/-- `and(A048726(n), A269160(n))` -/
def P6204138347061082124.Spec : Prop :=
  ∀ n, P6204138347061082124.a n = A292680 n

end A292680

/-! ## A292680.P5038102171158107366

`xor(A163617(n), A178891(n))`
-/

namespace A292680.P5038102171158107366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A163617 n) (A178891 n)

end

end A292680.P5038102171158107366

namespace A292680

/-- `xor(A163617(n), A178891(n))` -/
def P5038102171158107366.Spec : Prop :=
  ∀ n, P5038102171158107366.a n = A292680 n

end A292680

/-! ## A292680.P13007992732092662802

`and(A001478(n+1), A048726(n))`
-/

namespace A292680.P13007992732092662802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001478 (n + 1)) (A048726 n)

end

end A292680.P13007992732092662802

namespace A292680

/-- `and(A001478(n+1), A048726(n))` -/
def P13007992732092662802.Spec : Prop :=
  ∀ n, P13007992732092662802.a n = A292680 n

end A292680

/-! ## A292680.P4896556452819684670

`and(A001478(n+1), A048727(n))`
-/

namespace A292680.P4896556452819684670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001478 (n + 1)) (A048727 n)

end

end A292680.P4896556452819684670

namespace A292680

/-- `and(A001478(n+1), A048727(n))` -/
def P4896556452819684670.Spec : Prop :=
  ∀ n, P4896556452819684670.a n = A292680 n

end A292680

/-! ## A292680.P8417132211438745073

`and(A001478(n+1), A269161(n))`
-/

namespace A292680.P8417132211438745073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001478 (n + 1)) (A269161 n)

end

end A292680.P8417132211438745073

namespace A292680

/-- `and(A001478(n+1), A269161(n))` -/
def P8417132211438745073.Spec : Prop :=
  ∀ n, P8417132211438745073.a n = A292680 n

end A292680

/-! ## A292680.P18174971753133041924

`A292681(2*n)`
-/

namespace A292680.P18174971753133041924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292681 (2 * n)

end

end A292680.P18174971753133041924

namespace A292680

/-- `A292681(2*n)` -/
def P18174971753133041924.Spec : Prop :=
  ∀ n, P18174971753133041924.a n = A292680 n

end A292680

/-! ## A292680.P7949603815318219137

`and(-n, A048724(2*n))`
-/

namespace A292680.P7949603815318219137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-(n : ℤ)) (A048724 (2 * n))

end

end A292680.P7949603815318219137

namespace A292680

/-- `and(-n, A048724(2*n))` -/
def P7949603815318219137.Spec : Prop :=
  ∀ n, P7949603815318219137.a n = A292680 n

end A292680

/-! ## A292680.P18075522294349206409

`and(A048726(n), A095768(n+1))`
-/

namespace A292680.P18075522294349206409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A048726 n) (A095768 (n + 1))

end

end A292680.P18075522294349206409

namespace A292680

/-- `and(A048726(n), A095768(n+1))` -/
def P18075522294349206409.Spec : Prop :=
  ∀ n, P18075522294349206409.a n = A292680 n

end A292680

/-!
# A292681: Rule 6: (000, ..., 111) -> (0, 1, 1, 0, 0, 0, 0, 0), without extending to the right of input bit 0.

The programs for A292681, the canonical program `A292681.P7295347581459500140` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292681 has offset 0).

The definition of A292681 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292681.P7295347581459500140

`and(xor(n, 2*n), floor(-(n/2)))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292681

/-- `and(xor(n, 2*n), floor(-(n/2)))` -/
def P7295347581459500140.Spec : Prop :=
  ∀ n, P7295347581459500140.a n = A292681 n

theorem P7295347581459500140.correct : P7295347581459500140.Spec := by
  intro n
  simp only [A292681]

end A292681

/-! ## A292681.P8549437541431144118

`and(-ceil(n/2), xor(2*n, n))`
-/

namespace A292681.P8549437541431144118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-⌈(n : ℚ) / 2⌉) (Nat.xor (2 * n) n : ℤ)

end

end A292681.P8549437541431144118

namespace A292681

/-- `and(-ceil(n/2), xor(2*n, n))` -/
def P8549437541431144118.Spec : Prop :=
  ∀ n, P8549437541431144118.a n = A292681 n

end A292681

/-! ## A292681.P13869948417944305932

`and(2*xor(n, 2*n), -n)/2`
-/

namespace A292681.P13869948417944305932
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (2 * Nat.xor n (2 * n) : ℤ) (-(n : ℤ)) : ℚ) / 2

end

end A292681.P13869948417944305932

namespace A292681

/-- `and(2*xor(n, 2*n), -n)/2` -/
def P13869948417944305932.Spec : Prop :=
  ∀ n, P13869948417944305932.a n = (A292681 n : ℚ)

end A292681

/-! ## A292681.P16543219977090860238

`(or(n, 2*xor(n, 2*n))-n)/2`
-/

namespace A292681.P16543219977090860238
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lor n (2 * Nat.xor n (2 * n)) : ℤ) - (n : ℤ) : ℚ) / 2

end

end A292681.P16543219977090860238

namespace A292681

/-- `(or(n, 2*xor(n, 2*n))-n)/2` -/
def P16543219977090860238.Spec : Prop :=
  ∀ n, P16543219977090860238.a n = (A292681 n : ℚ)

end A292681

/-! ## A292681.P9114446566410145395

`xor(n, or(n, 2*xor(n, 2*n)))/2`
-/

namespace A292681.P9114446566410145395
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor n (Nat.lor n (2 * Nat.xor n (2 * n))) : ℚ) / 2

end

end A292681.P9114446566410145395

namespace A292681

/-- `xor(n, or(n, 2*xor(n, 2*n)))/2` -/
def P9114446566410145395.Spec : Prop :=
  ∀ n, P9114446566410145395.a n = (A292681 n : ℚ)

end A292681

/-! ## A292681.P14325201146897472001

`and(n-2*n, 2*xor(n, 2*n))/2`
-/

namespace A292681.P14325201146897472001
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land ((n : ℤ) - (2 * n : ℤ)) (2 * Nat.xor n (2 * n) : ℤ) : ℚ) / 2

end

end A292681.P14325201146897472001

namespace A292681

/-- `and(n-2*n, 2*xor(n, 2*n))/2` -/
def P14325201146897472001.Spec : Prop :=
  ∀ n, P14325201146897472001.a n = (A292681 n : ℚ)

end A292681

/-! ## A292681.P4082391564689953404

`and(-xor(n-1, Δ[-n²]), -ceil(n/2))`
-/

namespace A292681.P4082391564689953404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-Int.xor ((n : ℤ) - 1) (f1 (n + 1) - f1 n)) (-⌈(n : ℚ) / 2⌉)

end

end A292681.P4082391564689953404

namespace A292681

/-- `and(-xor(n-1, Δ[-n²]), -ceil(n/2))` -/
def P4082391564689953404.Spec : Prop :=
  ∀ n, P4082391564689953404.a n = A292681 n

end A292681

/-! ## A292681.P7865792069452995239

`A292680(n)/2`
-/

namespace A292681.P7865792069452995239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292680 n : ℚ) / 2

end

end A292681.P7865792069452995239

namespace A292681

/-- `A292680(n)/2` -/
def P7865792069452995239.Spec : Prop :=
  ∀ n, P7865792069452995239.a n = (A292681 n : ℚ)

end A292681

/-! ## A292681.P14504210460929511166

`and(∑[-(n%2)], A048724(n))`
-/

namespace A292681.P14504210460929511166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f1 j) (A048724 n)

end

end A292681.P14504210460929511166

namespace A292681

/-- `and(∑[-(n%2)], A048724(n))` -/
def P14504210460929511166.Spec : Prop :=
  ∀ n, P14504210460929511166.a n = A292681 n

end A292681

/-! ## A292681.P10656591586756636411

`A163617(n)-A048733(n)`
-/

namespace A292681.P10656591586756636411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163617 n - A048733 n

end

end A292681.P10656591586756636411

namespace A292681

/-- `A163617(n)-A048733(n)` -/
def P10656591586756636411.Spec : Prop :=
  ∀ n, P10656591586756636411.a n = A292681 n

end A292681

/-! ## A292681.P17222029449485565892

`and(A048724(n), A387312(n))`
-/

namespace A292681.P17222029449485565892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A048724 n) (A387312 n)

end

end A292681.P17222029449485565892

namespace A292681

/-- `and(A048724(n), A387312(n))` -/
def P17222029449485565892.Spec : Prop :=
  ∀ n, P17222029449485565892.a n = A292681 n

end A292681

/-! ## A292681.P2333211267777407885

`and(A292682(n), A387312(n))`
-/

namespace A292681.P2333211267777407885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A292682 n) (A387312 n)

end

end A292681.P2333211267777407885

namespace A292681

/-- `and(A292682(n), A387312(n))` -/
def P2333211267777407885.Spec : Prop :=
  ∀ n, P2333211267777407885.a n = A292681 n

end A292681

/-! ## A292681.P12290753363998235426

`A001281(A292680(n))`
-/

namespace A292681.P12290753363998235426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A292680 n).toNat

end

end A292681.P12290753363998235426

namespace A292681

/-- `A001281(A292680(n))` -/
def P12290753363998235426.Spec : Prop :=
  ∀ n, P12290753363998235426.a n = A292681 n

end A292681

/-!
# A292682: Rule 230: (000, ..., 111) -> (0, 1, 1, 0, 0, 1, 1, 1), without extending to the right of input bit 0.

The programs for A292682, the canonical program `A292682.P8134054778546280074` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292682 has offset 0).

The definition of A292682 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292682.P8134054778546280074

`or(and(n, floor(n/2)), xor(2*n, n))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292682

/-- `or(and(n, floor(n/2)), xor(2*n, n))` -/
def P8134054778546280074.Spec : Prop :=
  ∀ n, P8134054778546280074.a n = A292682 n

theorem P8134054778546280074.correct : P8134054778546280074.Spec := by
  intro n
  simp only [A292682]

end A292682

/-! ## A292682.P5594089582160896701

`or(and(n, 2*n)/2, xor(n, 2*n))`
-/

namespace A292682.P5594089582160896701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.roundAway ((Nat.land n (2 * n) : ℚ) / 2)) (Nat.xor n (2 * n) : ℤ)

end

end A292682.P5594089582160896701

namespace A292682

/-- `or(and(n, 2*n)/2, xor(n, 2*n))` -/
def P5594089582160896701.Spec : Prop :=
  ∀ n, P5594089582160896701.a n = A292682 n

end A292682

/-! ## A292682.P15677230122742557595

`or(n-and(n, ∑[-and(1, n)]), xor(n, 2*n))`
-/

namespace A292682.P15677230122742557595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((n : ℤ) - Int.land (n : ℤ) (∑ j ∈ Finset.range (n + 1), f1 j)) (Nat.xor n (2 * n) : ℤ)

end

end A292682.P15677230122742557595

namespace A292682

/-- `or(n-and(n, ∑[-and(1, n)]), xor(n, 2*n))` -/
def P15677230122742557595.Spec : Prop :=
  ∀ n, P15677230122742557595.a n = A292682 n

end A292682

/-! ## A292682.P8565050323195045296

`or((or(2*n, -n)+n)/2, xor(n, 2*n))`
-/

namespace A292682.P8565050323195045296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.roundAway ((Int.lor (2 * n : ℤ) (-(n : ℤ)) + (n : ℤ) : ℚ) / 2)) (Nat.xor n (2 * n) : ℤ)

end

end A292682.P8565050323195045296

namespace A292682

/-- `or((or(2*n, -n)+n)/2, xor(n, 2*n))` -/
def P8565050323195045296.Spec : Prop :=
  ∀ n, P8565050323195045296.a n = A292682 n

end A292682

/-! ## A292682.P13820695104475581414

`xor(n, 2*n)+and(2*n, and(n, floor(n/2)))`
-/

namespace A292682.P13820695104475581414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor n (2 * n) : ℤ) + Int.land (2 * n : ℤ) (Int.land (n : ℤ) ⌊(n : ℚ) / 2⌋)

end

end A292682.P13820695104475581414

namespace A292682

/-- `xor(n, 2*n)+and(2*n, and(n, floor(n/2)))` -/
def P13820695104475581414.Spec : Prop :=
  ∀ n, P13820695104475581414.a n = A292682 n

end A292682

/-! ## A292682.P11158650318257368995

`or(n, 2*n)-and(2*n, and(n, floor(-(n/2))))`
-/

namespace A292682.P11158650318257368995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor n (2 * n) : ℤ) - Int.land (2 * n : ℤ) (Int.land (n : ℤ) ⌊-((n : ℚ) / 2)⌋)

end

end A292682.P11158650318257368995

namespace A292682

/-- `or(n, 2*n)-and(2*n, and(n, floor(-(n/2))))` -/
def P11158650318257368995.Spec : Prop :=
  ∀ n, P11158650318257368995.a n = A292682 n

end A292682

/-! ## A292682.P6723521650350739683

`or(2*and(2*n, -n)-n, and(n, 2*n)/2)`
-/

namespace A292682.P6723521650350739683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 * Int.land (2 * n : ℤ) (-(n : ℤ)) - (n : ℤ)) (SequenceMachineLib.roundAway ((Nat.land n (2 * n) : ℚ) / 2))

end

end A292682.P6723521650350739683

namespace A292682

/-- `or(2*and(2*n, -n)-n, and(n, 2*n)/2)` -/
def P6723521650350739683.Spec : Prop :=
  ∀ n, P6723521650350739683.a n = A292682 n

end A292682

/-! ## A292682.P18437636052358045216

`or(3*n-2*and(n, 2*n), and(n, floor(n/2)))`
-/

namespace A292682.P18437636052358045216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((3 * n : ℤ) - (2 * Nat.land n (2 * n) : ℤ)) (Int.land (n : ℤ) ⌊(n : ℚ) / 2⌋)

end

end A292682.P18437636052358045216

namespace A292682

/-- `or(3*n-2*and(n, 2*n), and(n, floor(n/2)))` -/
def P18437636052358045216.Spec : Prop :=
  ∀ n, P18437636052358045216.a n = A292682 n

end A292682

/-! ## A292682.P1071906528151043476

`or(2*n-and(n, 2*n)/2, n-and(n, 2*n))`
-/

namespace A292682.P1071906528151043476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.roundAway ((2 * n : ℚ) - (Nat.land n (2 * n) : ℚ) / 2)) ((n : ℤ) - (Nat.land n (2 * n) : ℤ))

end

end A292682.P1071906528151043476

namespace A292682

/-- `or(2*n-and(n, 2*n)/2, n-and(n, 2*n))` -/
def P1071906528151043476.Spec : Prop :=
  ∀ n, P1071906528151043476.a n = A292682 n

end A292682

/-! ## A292682.P16015964452818733094

`or(xor(n, 2*n), A048735(n))`
-/

namespace A292682.P16015964452818733094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Nat.xor n (2 * n) : ℤ) (A048735 n)

end

end A292682.P16015964452818733094

namespace A292682

/-- `or(xor(n, 2*n), A048735(n))` -/
def P16015964452818733094.Spec : Prop :=
  ∀ n, P16015964452818733094.a n = A292682 n

end A292682

/-! ## A292682.P8778860988958779838

`xor(A161903(n), A213370(n))`
-/

namespace A292682.P8778860988958779838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A161903 n) (A213370 n)

end

end A292682.P8778860988958779838

namespace A292682

/-- `xor(A161903(n), A213370(n))` -/
def P8778860988958779838.Spec : Prop :=
  ∀ n, P8778860988958779838.a n = A292682 n

end A292682

/-! ## A292682.P14902474215179559096

`A213370(A048735(n))+A048724(n)`
-/

namespace A292682.P14902474215179559096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213370 (A048735 n).toNat + A048724 n

end

end A292682.P14902474215179559096

namespace A292682

/-- `A213370(A048735(n))+A048724(n)` -/
def P14902474215179559096.Spec : Prop :=
  ∀ n, P14902474215179559096.a n = A292682 n

end A292682

/-! ## A292682.P8017605128402474702

`A161903(n)+A048724(n)-A269174(n)`
-/

namespace A292682.P8017605128402474702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161903 n + A048724 n - A269174 n

end

end A292682.P8017605128402474702

namespace A292682

/-- `A161903(n)+A048724(n)-A269174(n)` -/
def P8017605128402474702.Spec : Prop :=
  ∀ n, P8017605128402474702.a n = A292682 n

end A292682

/-!
# A292683: Numbers divisible by themselves with first digit removed (A217657), excluding multiples of 10.

The programs for A292683, there is no canonical definition to state claims against.
-/

/-! ## A292683.P17578183751265603614

`∩[A034709(n+1), A357929(n+1)]`
-/

namespace A292683.P17578183751265603614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034709 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357929 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292683.P17578183751265603614

/-! ## A292683.P7519800861531903036

`∩[A178158(n+1), A357929(n+1)]`
-/

namespace A292683.P7519800861531903036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178158 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357929 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292683.P7519800861531903036

/-! ## A292683.P715167454187028526

`∩[A178158(n+1), A236403(n+1)]`
-/

namespace A292683.P715167454187028526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178158 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236403 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292683.P715167454187028526

/-! ## A292683.P8699097380585926878

`∩[A034709(n+1), A088476(n+1)]`
-/

namespace A292683.P8699097380585926878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034709 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088476 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292683.P8699097380585926878

/-! ## A292683.P2225658578872209815

`∩[A088476(n+1), A178158(n+1)]`
-/

namespace A292683.P2225658578872209815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088476 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178158 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292683.P2225658578872209815

/-!
# A292687: a(n) = Product_{k=0..n-1} (4^(3^k) + 1) = decimal value of the Sierpinski-type iteration result A292686(n) (replace 0 with 000 and 1 with 101) considered as a binary number.

The programs for A292687, there is no canonical definition to state claims against.
-/

/-! ## A292687.P15594599329690120606

`(4^3^(n-1)+1)*a(n-1)` with `a(0)=1`
-/

namespace A292687.P15594599329690120606
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  ((4 : ℝ) ^ ((3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) : ℝ) + 1) * a (n - 1)

end

end A292687.P15594599329690120606

/-!
# A292688: Antidiagonals of the Sierpinski carpet (as binary numbers).

The programs for A292688, there is no canonical definition to state claims against.
-/

/-! ## A292688.P12718024654081693734

`A007088(A292689(n+1))`
-/

namespace A292688.P12718024654081693734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A292689 (n + 1)).toNat

end

end A292688.P12718024654081693734

/-! ## A292688.P2872859208690857257

`A305989(or(A000122(n), A292689(n+1)))`
-/

namespace A292688.P2872859208690857257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (Int.lor (A000122 n) (A292689 (n + 1))).toNat

end

end A292688.P2872859208690857257

/-!
# A292689: Decimal values of the antidiagonals of the Sierpinski carpet considered as binary numbers.

The programs for A292689, there is no canonical definition to state claims against.
-/

/-! ## A292689.P10712111841419277467

`record[A185587(A186413(n+1))]`
-/

namespace A292689.P10712111841419277467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185587 (A186413 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292689.P10712111841419277467

/-!
# A292692: a(n) = A258220(2n,n).

The programs for A292692, there is no canonical definition to state claims against.
-/

/-! ## A292692.P6248496876684504560

`A258220(C(2*n+1, 2)+n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A292692.P6248496876684504560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258220 (Nat.choose (2 * n + 1) 2 + n)

end

end A292692.P6248496876684504560

/-! ## A292692.P9906102686023553199

`A258220(∑[4*n])`
-/

namespace A292692.P9906102686023553199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258220 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A292692.P9906102686023553199

/-! ## A292692.P12790043256677918791

`record[gcd(A112467(n), A258220(n))]`
-/

namespace A292692.P12790043256677918791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A112467 n) (A258220 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292692.P12790043256677918791

/-! ## A292692.P3165611132229699576

`record[A077606(n+1)*A258220(n)]`
-/

namespace A292692.P3165611132229699576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077606 (n + 1) * A258220 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292692.P3165611132229699576

/-!
# A292693: Sum over all Dyck paths of semilength n of products over all peaks p of (x_p+n*y_p)/y_p, where x_p and y_p are the coordinates of peak p.

The programs for A292693, there is no canonical definition to state claims against.
-/

/-! ## A292693.P14426702088966803964

`A258219(C(n+n+1, 2)+n)`
-/

namespace A292693.P14426702088966803964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258219 (Nat.choose (n + n + 1) 2 + n)

end

end A292693.P14426702088966803964

/-! ## A292693.P15143696926241028440

`A258219(∑[4*n])`
-/

namespace A292693.P15143696926241028440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258219 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A292693.P15143696926241028440

/-! ## A292693.P5332727653273245701

`record[A003982(n)*A258219(n)]`
-/

namespace A292693.P5332727653273245701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A258219 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292693.P5332727653273245701

/-!
# A292694: Sum over all Dyck paths of semilength n of products over all peaks p of (n*x_p+y_p)/y_p, where x_p and y_p are the coordinates of peak p.

The programs for A292694, there is no canonical definition to state claims against.
-/

/-! ## A292694.P16752238784489429844

`A258222(C(n+n+1, 2)+n)`
-/

namespace A292694.P16752238784489429844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258222 (Nat.choose (n + n + 1) 2 + n)

end

end A292694.P16752238784489429844

/-! ## A292694.P11999131411373477192

`A258222(∑[4*n])`
-/

namespace A292694.P11999131411373477192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258222 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A292694.P11999131411373477192

/-! ## A292694.P17368292289511468674

`record[A003982(n)*A258222(n)]`
-/

namespace A292694.P17368292289511468674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A258222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292694.P17368292289511468674

/-!
# A292695: a(n) = A258223(2n,n).

The programs for A292695, there is no canonical definition to state claims against.
-/

/-! ## A292695.P2451042399462344862

`A258223(C(2*n+1, 2)+n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A292695.P2451042399462344862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258223 (Nat.choose (2 * n + 1) 2 + n)

end

end A292695.P2451042399462344862

/-! ## A292695.P1216221665085001318

`A258223(∑[4*n])`
-/

namespace A292695.P1216221665085001318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258223 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A292695.P1216221665085001318

/-!
# A292696: a(n) = L(n)^2 - 5*(-1)^n = L(n+1)*L(n-1), where L = A000032.

The programs for A292696, the canonical program `A292696.P8942247901209252536` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292696 has offset 0).

The definition of A292696 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292696.P4164298995153389630

`ogf((-1+8x-6x^2)/(1-2x-2x^2+x^3))`
-/

namespace A292696.P4164298995153389630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 8, -6] [1, -2, -2, 1] n

end

end A292696.P4164298995153389630

namespace A292696

/-- `ogf((-1+8x-6x^2)/(1-2x-2x^2+x^3))` -/
def P4164298995153389630.Spec : Prop :=
  ∀ n, P4164298995153389630.a n = A292696 n

/-- Found by the tactic `generating_function`. -/
theorem P4164298995153389630.correct : P4164298995153389630.Spec := by
  sequence_tactic Tactics.generating_function [A292696] [A292696.P4164298995153389630.a, A292696.P8942247901209252536.a] [] {numerator := [-1, 8, -6], denominator := [1, -2, -2, 1], expansion := "program", seeds := 3, shifts := [1, 2, 3], features := []}

end A292696

/-! ## A292696.P8942247901209252536

`2*a(n-1)+2*a(n-2)-a(n-3)` with `a(0)=-1, a(1)=6, a(2)=4`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292696

/-- `2*a(n-1)+2*a(n-2)-a(n-3)` -/
def P8942247901209252536.Spec : Prop :=
  ∀ n, P8942247901209252536.a n = A292696 n

theorem P8942247901209252536.correct : P8942247901209252536.Spec := by
  intro n
  simp only [A292696]

end A292696

/-! ## A292696.P14186978951952293537

`A000032(n)²-5*(-1)^n`
-/

namespace A292696.P14186978951952293537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n ^ 2 - 5 * (-1) ^ n

end

end A292696.P14186978951952293537

namespace A292696

/-- `A000032(n)²-5*(-1)^n` -/
def P14186978951952293537.Spec : Prop :=
  ∀ n, P14186978951952293537.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14186978951952293537.correct : P14186978951952293537.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P14186978951952293537.a, A292696.P8942247901209252536.a] [A000032, A000032.P8352177345629330861.a]

end A292696

/-! ## A292696.P3462933483422771698

`5*A000045(n)²-(-1)^n`
-/

namespace A292696.P3462933483422771698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000045 n ^ 2 - (-1) ^ n

end

end A292696.P3462933483422771698

namespace A292696

/-- `5*A000045(n)²-(-1)^n` -/
def P3462933483422771698.Spec : Prop :=
  ∀ n, P3462933483422771698.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3462933483422771698.correct : P3462933483422771698.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P3462933483422771698.a, A292696.P8942247901209252536.a] [A000045, A000045.P1633355882836688186.a]

end A292696

/-! ## A292696.P5003940071210627348

`A000032(2*n)-3*(-1)^n`
-/

namespace A292696.P5003940071210627348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (2 * n) - 3 * (-1) ^ n

end

end A292696.P5003940071210627348

namespace A292696

/-- `A000032(2*n)-3*(-1)^n` -/
def P5003940071210627348.Spec : Prop :=
  ∀ n, P5003940071210627348.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5003940071210627348.correct : P5003940071210627348.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P5003940071210627348.a, A292696.P8942247901209252536.a] [A000032, A000032.P8352177345629330861.a]

end A292696

/-! ## A292696.P8287778121330574009

`A005248(n)-A174971(n)`
-/

namespace A292696.P8287778121330574009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005248 n - A174971 n

end

end A292696.P8287778121330574009

namespace A292696

/-- `A005248(n)-A174971(n)` -/
def P8287778121330574009.Spec : Prop :=
  ∀ n, P8287778121330574009.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8287778121330574009.correct : P8287778121330574009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P8287778121330574009.a, A292696.P8942247901209252536.a] [A005248, A005248.P3255906601217542815.a, A174971, A174971.P17313138148612007809.a, A000032, A000032.P8352177345629330861.a]

end A292696

/-! ## A292696.P4777963209564660962

`-(A061084(n)*A075193(n))`
-/

namespace A292696.P4777963209564660962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A061084 n * A075193 n)

end

end A292696.P4777963209564660962

namespace A292696

/-- `-(A061084(n)*A075193(n))` -/
def P4777963209564660962.Spec : Prop :=
  ∀ n, P4777963209564660962.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4777963209564660962.correct : P4777963209564660962.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P4777963209564660962.a, A292696.P8942247901209252536.a] [A061084, A061084.P3983370791363787033.a, A075193, A075193.P1648427573293607510.a]

end A292696

/-! ## A292696.P6711843253200543792

`A005592(n)+Δ[A097062(n)]`
-/

namespace A292696.P6711843253200543792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005592 n + (f1 (n + 1) - f1 n)

end

end A292696.P6711843253200543792

namespace A292696

/-- `A005592(n)+Δ[A097062(n)]` -/
def P6711843253200543792.Spec : Prop :=
  ∀ n, P6711843253200543792.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6711843253200543792.correct : P6711843253200543792.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P6711843253200543792.f1, A292696.P6711843253200543792.a, A292696.P8942247901209252536.a] [A005592, A005592.P14150685278040946245.a, A097062, A097062.P7069015406246749501.a, A004146, A004146.P7346826017881566823.a, A000032, A000032.P8352177345629330861.a]

end A292696

/-! ## A292696.P1643505621738360668

`A081714(n)+Δ[A128535(n)]`
-/

namespace A292696.P1643505621738360668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128535 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081714 n + (f1 (n + 1) - f1 n)

end

end A292696.P1643505621738360668

namespace A292696

/-- `A081714(n)+Δ[A128535(n)]` -/
def P1643505621738360668.Spec : Prop :=
  ∀ n, P1643505621738360668.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1643505621738360668.correct : P1643505621738360668.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P1643505621738360668.f1, A292696.P1643505621738360668.a, A292696.P8942247901209252536.a] [A081714, A081714.P7362606135924003935.a, A128535, A128535.P16286000846977753610.a, A122367, A122367.P7867433205098725434.a]

end A292696

/-! ## A292696.P17902814252870391723

`A174971(n+1)+A005248(n)`
-/

namespace A292696.P17902814252870391723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174971 (n + 1) + A005248 n

end

end A292696.P17902814252870391723

namespace A292696

/-- `A174971(n+1)+A005248(n)` -/
def P17902814252870391723.Spec : Prop :=
  ∀ n, P17902814252870391723.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17902814252870391723.correct : P17902814252870391723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P17902814252870391723.a, A292696.P8942247901209252536.a] [A005248, A005248.P3255906601217542815.a, A174971, A174971.P17313138148612007809.a, A000032, A000032.P8352177345629330861.a]

end A292696

/-! ## A292696.P2169784287583963616

`A061084(n+2)*A061084(n)`
-/

namespace A292696.P2169784287583963616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061084 (n + 2) * A061084 n

end

end A292696.P2169784287583963616

namespace A292696

/-- `A061084(n+2)*A061084(n)` -/
def P2169784287583963616.Spec : Prop :=
  ∀ n, P2169784287583963616.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2169784287583963616.correct : P2169784287583963616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P2169784287583963616.a, A292696.P8942247901209252536.a] [A061084, A061084.P3983370791363787033.a]

end A292696

/-! ## A292696.P14612757260845056774

`A192921(n)+2*A260259(n)`
-/

namespace A292696.P14612757260845056774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192921 n + 2 * A260259 n

end

end A292696.P14612757260845056774

namespace A292696

/-- `A192921(n)+2*A260259(n)` -/
def P14612757260845056774.Spec : Prop :=
  ∀ n, P14612757260845056774.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14612757260845056774.correct : P14612757260845056774.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P14612757260845056774.a, A292696.P8942247901209252536.a] [A192921, A192921.P15778030975407703346.a, A260259, A260259.P6252358067135330401.a, A000045, A000045.P1633355882836688186.a]

end A292696

/-! ## A292696.P12012263099139287842

`abs(A075193(n))*Δ[A000032(n)]`
-/

namespace A292696.P12012263099139287842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A075193 n| * (f1 (n + 1) - f1 n)

end

end A292696.P12012263099139287842

namespace A292696

/-- `abs(A075193(n))*Δ[A000032(n)]` -/
def P12012263099139287842.Spec : Prop :=
  ∀ n, P12012263099139287842.a n = A292696 n

end A292696

/-! ## A292696.P452238292102711936

`Δ[A000032(n)]*Δ[A014739(n)]`
-/

namespace A292696.P452238292102711936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014739 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (f2 (n + 1) - f2 n)

end

end A292696.P452238292102711936

namespace A292696

/-- `Δ[A000032(n)]*Δ[A014739(n)]` -/
def P452238292102711936.Spec : Prop :=
  ∀ n, P452238292102711936.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P452238292102711936.correct : P452238292102711936.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P452238292102711936.f1, A292696.P452238292102711936.f2, A292696.P452238292102711936.a, A292696.P8942247901209252536.a] [A000032, A000032.P8352177345629330861.a, A014739, A014739.P6366722670631811608.a]

end A292696

/-! ## A292696.P12778857916579827807

`A000032(n+1)*Δ[A000032(n)]`
-/

namespace A292696.P12778857916579827807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) * (f1 (n + 1) - f1 n)

end

end A292696.P12778857916579827807

namespace A292696

/-- `A000032(n+1)*Δ[A000032(n)]` -/
def P12778857916579827807.Spec : Prop :=
  ∀ n, P12778857916579827807.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12778857916579827807.correct : P12778857916579827807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P12778857916579827807.f1, A292696.P12778857916579827807.a, A292696.P8942247901209252536.a] [A000032, A000032.P8352177345629330861.a]

end A292696

/-! ## A292696.P9935841708642942888

`Δ[A000211(n)]*A000204(n+1)`
-/

namespace A292696.P9935841708642942888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000211 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000204 (n + 1)

end

end A292696.P9935841708642942888

namespace A292696

/-- `Δ[A000211(n)]*A000204(n+1)` -/
def P9935841708642942888.Spec : Prop :=
  ∀ n, P9935841708642942888.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9935841708642942888.correct : P9935841708642942888.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P9935841708642942888.f1, A292696.P9935841708642942888.a, A292696.P8942247901209252536.a] [A000204, A000204.P16665566879852712575.a, A000211, A000211.P1894842817277107205.a]

end A292696

/-! ## A292696.P13115565550975817640

`Δ[A001612(n)]*A000204(n+1)`
-/

namespace A292696.P13115565550975817640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001612 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000204 (n + 1)

end

end A292696.P13115565550975817640

namespace A292696

/-- `Δ[A001612(n)]*A000204(n+1)` -/
def P13115565550975817640.Spec : Prop :=
  ∀ n, P13115565550975817640.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13115565550975817640.correct : P13115565550975817640.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P13115565550975817640.f1, A292696.P13115565550975817640.a, A292696.P8942247901209252536.a] [A000204, A000204.P16665566879852712575.a, A001612, A001612.P7920110830441227794.a]

end A292696

/-! ## A292696.P9858103221268898085

`Δ[A000032(n)/2]*A022112(n)`
-/

namespace A292696.P9858103221268898085
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (A022112 n : ℚ)

end

end A292696.P9858103221268898085

namespace A292696

/-- `Δ[A000032(n)/2]*A022112(n)` -/
def P9858103221268898085.Spec : Prop :=
  ∀ n, P9858103221268898085.a n = (A292696 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9858103221268898085.correct : P9858103221268898085.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P9858103221268898085.f1, A292696.P9858103221268898085.a, A292696.P8942247901209252536.a] [A000032, A000032.P8352177345629330861.a, A022112, A022112.P1023022218861032666.a]

end A292696

/-! ## A292696.P8649077667671621683

`A128535(n+1)+2*A128534(n)`
-/

namespace A292696.P8649077667671621683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128535 (n + 1) + 2 * A128534 n

end

end A292696.P8649077667671621683

namespace A292696

/-- `A128535(n+1)+2*A128534(n)` -/
def P8649077667671621683.Spec : Prop :=
  ∀ n, P8649077667671621683.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8649077667671621683.correct : P8649077667671621683.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P8649077667671621683.a, A292696.P8942247901209252536.a] [A128534, A128534.P16204297167918983794.a, A128535, A128535.P16286000846977753610.a]

end A292696

/-! ## A292696.P11196991812546424095

`Δ[Δ[A001610(n)]]*A000204(n+1)`
-/

namespace A292696.P11196991812546424095
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001610 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000204 (n + 1)

end

end A292696.P11196991812546424095

namespace A292696

/-- `Δ[Δ[A001610(n)]]*A000204(n+1)` -/
def P11196991812546424095.Spec : Prop :=
  ∀ n, P11196991812546424095.a n = A292696 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11196991812546424095.correct : P11196991812546424095.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292696] [A292696.P11196991812546424095.f2, A292696.P11196991812546424095.f1, A292696.P11196991812546424095.a, A292696.P8942247901209252536.a] [A000204, A000204.P16665566879852712575.a, A001610, A001610.P768124038299274592.a]

end A292696

/-!
# A292698: Number of solutions to 3 +- 7 +- 13 +- 19 +- ... +- prime(4*n) = 0.

The programs for A292698, there is no canonical definition to state claims against.
-/

/-! ## A292698.P11075513413797970913

`A292700(n+1)/A292699(A031285(n))`
-/

namespace A292698.P11075513413797970913
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292700 (n + 1) : ℚ) / (A292699 (A031285 n).toNat : ℚ)

end

end A292698.P11075513413797970913

/-! ## A292698.P13910815618629906399

`A292700(n+1)/A292699(A028310(n)+1)`
-/

namespace A292698.P13910815618629906399
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292700 (n + 1) : ℚ) / (A292699 (A028310 n + 1).toNat : ℚ)

end

end A292698.P13910815618629906399

/-! ## A292698.P1151984975401133969

`A292700(n+1)/A292699(A151621(n)+1+n)`
-/

namespace A292698.P1151984975401133969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292700 (n + 1) : ℚ) / (A292699 (A151621 n + 1 + (n : ℤ)).toNat : ℚ)

end

end A292698.P1151984975401133969

/-!
# A292699: Number of solutions to 5 +- 11 +- 17 +- 23 +- ... +- prime(4*n+1) = 0.

The programs for A292699, there is no canonical definition to state claims against.
-/

/-! ## A292699.P11960225293808247172

`A138328(lcm(A072154(n), A138356(n)))`
-/

namespace A292699.P11960225293808247172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138328 (Int.lcm (A072154 n) (A138356 n))

end

end A292699.P11960225293808247172

/-! ## A292699.P5441982722127878856

`A000619(A257698(n+1))%A000079(n)`
-/

namespace A292699.P5441982722127878856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000619 (A257698 (n + 1)).toNat) (A000079 n)

end

end A292699.P5441982722127878856

