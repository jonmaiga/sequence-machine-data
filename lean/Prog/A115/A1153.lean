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
import Seq.B000.C051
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
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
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
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C012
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A115300: Greatest digit of n * least digit of n.

The programs for A115300, the canonical program `A115300.P5587035240963865168` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115300 has offset 1).

The definition of A115300 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A054054, A054055, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A115300.P5587035240963865168

`A054054(n+1)*A054055(n+1)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A115300

/-- `A054054(n+1)*A054055(n+1)` -/
def P5587035240963865168.Spec : Prop :=
  ∀ n, P5587035240963865168.a n = A115300 (n + 1)

theorem P5587035240963865168.correct : P5587035240963865168.Spec := by
  intro n
  simp only [A115300, Nat.add_sub_cancel]

end A115300

/-! ## A115300.P11650396118030067665

`∏{digits}[A073730(1+n), #]`
-/

namespace A115300.P11650396118030067665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073730 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).prod

end

end A115300.P11650396118030067665

namespace A115300

/-- `∏{digits}[A073730(1+n), #]` -/
def P11650396118030067665.Spec : Prop :=
  ∀ n, (P11650396118030067665.a n : ℤ) = A115300 (n + 1)

end A115300

/-! ## A115300.P9852436169589861433

`A007954(A073730(1+n))`
-/

namespace A115300.P9852436169589861433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007954 (A073730 (1 + n)).toNat

end

end A115300.P9852436169589861433

namespace A115300

/-- `A007954(A073730(1+n))` -/
def P9852436169589861433.Spec : Prop :=
  ∀ n, P9852436169589861433.a n = A115300 (n + 1)

end A115300

/-! ## A115300.P5701166165431814714

`∏{digits}[A073729(A004186(n+1)), #]`
-/

namespace A115300.P5701166165431814714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073729 (A004186 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).prod

end

end A115300.P5701166165431814714

namespace A115300

/-- `∏{digits}[A073729(A004186(n+1)), #]` -/
def P5701166165431814714.Spec : Prop :=
  ∀ n, (P5701166165431814714.a n : ℤ) = A115300 (n + 1)

end A115300

/-! ## A115300.P14345392990170220139

`A054054(n+1)*A070958(A095815(n+1)-n)`
-/

namespace A115300.P14345392990170220139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054054 (n + 1) * A070958 (A095815 (n + 1) - (n : ℤ)).toNat

end

end A115300.P14345392990170220139

namespace A115300

/-- `A054054(n+1)*A070958(A095815(n+1)-n)` -/
def P14345392990170220139.Spec : Prop :=
  ∀ n, P14345392990170220139.a n = A115300 (n + 1)

end A115300

/-! ## A115300.P7726063577901308221

`(A054054(n+1)+A037904(n+1))*A054054(n+1)`
-/

namespace A115300.P7726063577901308221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A054054 (n + 1) + A037904 (n + 1)) * A054054 (n + 1)

end

end A115300.P7726063577901308221

namespace A115300

/-- `(A054054(n+1)+A037904(n+1))*A054054(n+1)` -/
def P7726063577901308221.Spec : Prop :=
  ∀ n, P7726063577901308221.a n = A115300 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7726063577901308221.correct : P7726063577901308221.Spec := by
  intro n
  simp only [A115300, Nat.add_sub_cancel, A115300.P7726063577901308221.a, A115300.P5587035240963865168.a, A037904, A037904.P3734509193850289562.a, A054054, A054054.P2265909657191604686.a, A054055, A054055.P9530533000838630807.f2, A054055.P9530533000838630807.f1, A054055.P9530533000838630807.f3, A054055.P9530533000838630807.a, A061601, A061601.P11117984480287527776.a, A055642, A055642.P2478179801723442865.a, A196563, A196563.P12192156625480906411.a, A196564, A196564.P8945567313368503187.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A115300

/-! ## A115300.P10334677920471643439

`(A054055(n+1)-A037904(n+1))*A054055(n+1)`
-/

namespace A115300.P10334677920471643439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A054055 (n + 1) - A037904 (n + 1)) * A054055 (n + 1)

end

end A115300.P10334677920471643439

namespace A115300

/-- `(A054055(n+1)-A037904(n+1))*A054055(n+1)` -/
def P10334677920471643439.Spec : Prop :=
  ∀ n, P10334677920471643439.a n = A115300 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10334677920471643439.correct : P10334677920471643439.Spec := by
  intro n
  simp only [A115300, Nat.add_sub_cancel, A115300.P10334677920471643439.a, A115300.P5587035240963865168.a, A037904, A037904.P3734509193850289562.a, A054054, A054054.P2265909657191604686.a, A054055, A054055.P9530533000838630807.f2, A054055.P9530533000838630807.f1, A054055.P9530533000838630807.f3, A054055.P9530533000838630807.a, A061601, A061601.P11117984480287527776.a, A055642, A055642.P2478179801723442865.a, A196563, A196563.P12192156625480906411.a, A196564, A196564.P8945567313368503187.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A115300

/-! ## A115300.P277003958271056465

`A054054(n+1)*A054054(A095815(n+1)-(n+1))`
-/

namespace A115300.P277003958271056465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054054 (n + 1) * A054054 (A095815 (n + 1) - (n + 1 : ℤ)).toNat

end

end A115300.P277003958271056465

namespace A115300

/-- `A054054(n+1)*A054054(A095815(n+1)-(n+1))` -/
def P277003958271056465.Spec : Prop :=
  ∀ n, P277003958271056465.a n = A115300 (n + 1)

end A115300

/-! ## A115300.P15732662512045901564

`(A228822(n+1)+A055642(n+1))*A054054(n+1)`
-/

namespace A115300.P15732662512045901564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A228822 (n + 1) + A055642 (n + 1)) * A054054 (n + 1)

end

end A115300.P15732662512045901564

namespace A115300

/-- `(A228822(n+1)+A055642(n+1))*A054054(n+1)` -/
def P15732662512045901564.Spec : Prop :=
  ∀ n, P15732662512045901564.a n = A115300 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15732662512045901564.correct : P15732662512045901564.Spec := by
  intro n
  simp only [A115300, Nat.add_sub_cancel, A115300.P15732662512045901564.a, A115300.P5587035240963865168.a, A054054, A054054.P2265909657191604686.a, A054055, A054055.P9530533000838630807.f2, A054055.P9530533000838630807.f1, A054055.P9530533000838630807.f3, A054055.P9530533000838630807.a, A055642, A055642.P2478179801723442865.a, A228822, A228822.P6281530338051954029.a, A061601, A061601.P11117984480287527776.a, A196563, A196563.P12192156625480906411.a, A196564, A196564.P8945567313368503187.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A115300

/-!
# A115302: Permutation of natural numbers generated by 3-rowed array shown below.

The programs for A115302, there is no canonical definition to state claims against.
-/

/-! ## A115302.P17257325723801139923

`a(n-3)+3` with `a(0)=1, a(1)=4, a(2)=2, a(3)=7, a(4)=5, a(5)=3`
-/

namespace A115302.P17257325723801139923
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 2, 7, 5, 3] fun n a =>
  a (n - 3) + 3

end

end A115302.P17257325723801139923

/-! ## A115302.P11318972611975270372

`1+A116551(n+1)`
-/

namespace A115302.P11318972611975270372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A116551 (n + 1)

end

end A115302.P11318972611975270372

/-! ## A115302.P8092485896160080971

`A131717(A088520(n+1))`
-/

namespace A115302.P8092485896160080971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131717 (A088520 (n + 1)).toNat

end

end A115302.P8092485896160080971

/-! ## A115302.P13941260107930921574

`A133259(A115731(n+1)-1)`
-/

namespace A115302.P13941260107930921574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133259 (A115731 (n + 1) - 1).toNat

end

end A115302.P13941260107930921574

/-! ## A115302.P8969026995361583928

`xor(∏{d}[1-n, #%2]%A143098(n+1), A088520(n+1))`
-/

namespace A115302.P8969026995361583928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.tmod ((∏ d ∈ Nat.divisors (f1 n).natAbs, d % 2 : ℕ) : ℤ) (A143098 (n + 1))) (A088520 (n + 1))

end

end A115302.P8969026995361583928

/-! ## A115302.P5855177293197254509

`xor(A181440(n+1)%A143098(n+1), A088520(n+1))`
-/

namespace A115302.P5855177293197254509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.tmod (A181440 (n + 1)) (A143098 (n + 1))) (A088520 (n + 1))

end

end A115302.P5855177293197254509

/-!
# A115303: a(n) = n if n < 3, otherwise 3*a(floor(n/3)) + 2 - n mod 3.

The programs for A115303, the canonical program `A115303.P7620217816236469190` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115303 has offset 1).

The definition of A115303 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(floor((n+1)/3)-1)+2-(n+1)%3` (program `A115303.P7620217816236469190`, by `A115303.P7620217816236469190.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115303.P7620217816236469190

`3*a(floor((n+1)/3)-1)+2-(n+1)%3` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115303

/-- `3*a(floor((n+1)/3)-1)+2-(n+1)%3` -/
def P7620217816236469190.Spec : Prop :=
  ∀ n, P7620217816236469190.a n = A115303 (n + 1)

theorem P7620217816236469190.correct : P7620217816236469190.Spec := by
  intro n
  simp only [A115303, Nat.add_sub_cancel]

end A115303

/-! ## A115303.P7396775082801348268

`A004488(A372783(A004488(n+1)))`
-/

namespace A115303.P7396775082801348268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004488 (A372783 (A004488 (n + 1)).toNat).toNat

end

end A115303.P7396775082801348268

namespace A115303

/-- `A004488(A372783(A004488(n+1)))` -/
def P7396775082801348268.Spec : Prop :=
  ∀ n, P7396775082801348268.a n = A115303 (n + 1)

end A115303

/-!
# A115304: a(n) = n if n < 4, otherwise 4*a(floor(n/4)) + 3 - n mod 4.

The programs for A115304, the canonical program `A115304.P2095391194761847463` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115304 has offset 1).

The definition of A115304 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(floor((n+1)/4)-1)+3-(n+1)%4` (program `A115304.P2095391194761847463`, by `A115304.P2095391194761847463.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115304.P2095391194761847463

`4*a(floor((n+1)/4)-1)+3-(n+1)%4` with `a(0)=1, a(1)=2, a(2)=3`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115304

/-- `4*a(floor((n+1)/4)-1)+3-(n+1)%4` -/
def P2095391194761847463.Spec : Prop :=
  ∀ n, P2095391194761847463.a n = A115304 (n + 1)

theorem P2095391194761847463.correct : P2095391194761847463.Spec := by
  intro n
  simp only [A115304, Nat.add_sub_cancel]

end A115304

/-! ## A115304.P9941621260946113063

`A063946(2*a(floor((n+1)/2)-1)+1-(n+1)%2)` with `a(0)=1`
-/

namespace A115304.P9941621260946113063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A063946 (2 * a (⌊(n + 1 : ℚ) / 2⌋ - 1).toNat + 1 - (((n + 1) % 2 : ℕ) : ℤ)).toNat

end

end A115304.P9941621260946113063

namespace A115304

/-- `A063946(2*a(floor((n+1)/2)-1)+1-(n+1)%2)` -/
def P9941621260946113063.Spec : Prop :=
  ∀ n, P9941621260946113063.a n = A115304 (n + 1)

end A115304

/-! ## A115304.P7252876194527594313

`xor(A003188(A258996(1+n)), A110654(n))`
-/

namespace A115304.P7252876194527594313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A003188 (A258996 (1 + n)).toNat) (A110654 n)

end

end A115304.P7252876194527594313

namespace A115304

/-- `xor(A003188(A258996(1+n)), A110654(n))` -/
def P7252876194527594313.Spec : Prop :=
  ∀ n, P7252876194527594313.a n = A115304 (n + 1)

end A115304

/-! ## A115304.P7302673037319456784

`A003188(A258996(A006068(n+1)))`
-/

namespace A115304.P7302673037319456784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 (A258996 (A006068 (n + 1)).toNat).toNat

end

end A115304.P7302673037319456784

namespace A115304

/-- `A003188(A258996(A006068(n+1)))` -/
def P7302673037319456784.Spec : Prop :=
  ∀ n, P7302673037319456784.a n = A115304 (n + 1)

end A115304

/-! ## A115304.P7652751646611142296

`A059894(xor(A030301(n+1), A059893(n+1)))`
-/

namespace A115304.P7652751646611142296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059894 (Int.xor (A030301 (n + 1)) (A059893 (n + 1))).toNat

end

end A115304.P7652751646611142296

namespace A115304

/-- `A059894(xor(A030301(n+1), A059893(n+1)))` -/
def P7652751646611142296.Spec : Prop :=
  ∀ n, P7652751646611142296.a n = A115304 (n + 1)

end A115304

/-! ## A115304.P16521797173173566057

`A233280(A258996(A233279(n+1)))`
-/

namespace A115304.P16521797173173566057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233280 (A258996 (A233279 (n + 1)).toNat).toNat

end

end A115304.P16521797173173566057

namespace A115304

/-- `A233280(A258996(A233279(n+1)))` -/
def P16521797173173566057.Spec : Prop :=
  ∀ n, P16521797173173566057.a n = A115304 (n + 1)

end A115304

/-! ## A115304.P576629507559938634

`xor(A110654(n), A233280(A332769(n+1)))`
-/

namespace A115304.P576629507559938634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A110654 n) (A233280 (A332769 (n + 1)).toNat)

end

end A115304.P576629507559938634

namespace A115304

/-- `xor(A110654(n), A233280(A332769(n+1)))` -/
def P576629507559938634.Spec : Prop :=
  ∀ n, P576629507559938634.a n = A115304 (n + 1)

end A115304

/-! ## A115304.P15965060955365019109

`xor(A003188(A332769(n+1)), A164089(n+1))`
-/

namespace A115304.P15965060955365019109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A003188 (A332769 (n + 1)).toNat) (A164089 (n + 1))

end

end A115304.P15965060955365019109

namespace A115304

/-- `xor(A003188(A332769(n+1)), A164089(n+1))` -/
def P15965060955365019109.Spec : Prop :=
  ∀ n, P15965060955365019109.a n = A115304 (n + 1)

end A115304

/-! ## A115304.P14044977397823010394

`A163241(A163241(n+1)+A258996(n+1)-(n+1))`
-/

namespace A115304.P14044977397823010394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163241 (A163241 (n + 1) + (A258996 (n + 1) - (n + 1 : ℤ))).toNat

end

end A115304.P14044977397823010394

namespace A115304

/-- `A163241(A163241(n+1)+A258996(n+1)-(n+1))` -/
def P14044977397823010394.Spec : Prop :=
  ∀ n, P14044977397823010394.a n = A115304 (n + 1)

end A115304

/-! ## A115304.P11564224426857386162

`xor(A003188(A258996(n+1)), A110655(2*n))`
-/

namespace A115304.P11564224426857386162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A003188 (A258996 (n + 1)).toNat) (A110655 (2 * n))

end

end A115304.P11564224426857386162

namespace A115304

/-- `xor(A003188(A258996(n+1)), A110655(2*n))` -/
def P11564224426857386162.Spec : Prop :=
  ∀ n, P11564224426857386162.a n = A115304 (n + 1)

end A115304

/-! ## A115304.P4289611614257538719

`xor(A153154(A092323(n+1)), A332769(n+1))`
-/

namespace A115304.P4289611614257538719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A153154 (A092323 (n + 1)).toNat) (A332769 (n + 1))

end

end A115304.P4289611614257538719

namespace A115304

/-- `xor(A153154(A092323(n+1)), A332769(n+1))` -/
def P4289611614257538719.Spec : Prop :=
  ∀ n, P4289611614257538719.a n = A115304 (n + 1)

end A115304

/-! ## A115304.P5826700713542083369

`A154436(A258996(A154435(n+1)))`
-/

namespace A115304.P5826700713542083369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154436 (A258996 (A154435 (n + 1)).toNat).toNat

end

end A115304.P5826700713542083369

namespace A115304

/-- `A154436(A258996(A154435(n+1)))` -/
def P5826700713542083369.Spec : Prop :=
  ∀ n, P5826700713542083369.a n = A115304 (n + 1)

end A115304

/-!
# A115305: a(n) = if n<5 then n else 5*a(floor(n/5)) + 4 - n mod 5.

The programs for A115305, the canonical program `A115305.P9164303644045223260` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115305 has offset 1).

The definition of A115305 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(floor((n+1)/5)-1)+4-(n+1)%5` (program `A115305.P9164303644045223260`, by `A115305.P9164303644045223260.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115305.P9164303644045223260

`5*a(floor((n+1)/5)-1)+4-(n+1)%5` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115305

/-- `5*a(floor((n+1)/5)-1)+4-(n+1)%5` -/
def P9164303644045223260.Spec : Prop :=
  ∀ n, P9164303644045223260.a n = A115305 (n + 1)

theorem P9164303644045223260.correct : P9164303644045223260.Spec := by
  intro n
  simp only [A115305, Nat.add_sub_cancel]

end A115305

/-!
# A115306: a(n) = if n<6 then n else 6*a(floor(n/6)) + 5 - n mod 6.

The programs for A115306, the canonical program `A115306.P13810399319094379453` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115306 has offset 1).

The definition of A115306 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(floor((n+1)/6)-1)+5-(n+1)%6` (program `A115306.P13810399319094379453`, by `A115306.P13810399319094379453.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115306.P13810399319094379453

`6*a(floor((n+1)/6)-1)+5-(n+1)%6` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115306

/-- `6*a(floor((n+1)/6)-1)+5-(n+1)%6` -/
def P13810399319094379453.Spec : Prop :=
  ∀ n, P13810399319094379453.a n = A115306 (n + 1)

theorem P13810399319094379453.correct : P13810399319094379453.Spec := by
  intro n
  simp only [A115306, Nat.add_sub_cancel]

end A115306

/-!
# A115307: a(n) = if n<7 then n else 7*a(floor(n/7)) + 6 - n mod 7.

The programs for A115307, the canonical program `A115307.P16001392168425890464` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115307 has offset 1).

The definition of A115307 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7*a(floor((n+1)/7)-1)+6-(n+1)%7` (program `A115307.P16001392168425890464`, by `A115307.P16001392168425890464.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115307.P16001392168425890464

`7*a(floor((n+1)/7)-1)+6-(n+1)%7` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115307

/-- `7*a(floor((n+1)/7)-1)+6-(n+1)%7` -/
def P16001392168425890464.Spec : Prop :=
  ∀ n, P16001392168425890464.a n = A115307 (n + 1)

theorem P16001392168425890464.correct : P16001392168425890464.Spec := by
  intro n
  simp only [A115307, Nat.add_sub_cancel]

end A115307

/-!
# A115308: a(n) = if n<8 then n else 8*a(floor(n/8)) + 7 - n mod 8.

The programs for A115308, the canonical program `A115308.P13661734653221305943` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115308 has offset 1).

The definition of A115308 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*a(floor((n+1)/8)-1)+7-(n+1)%8` (program `A115308.P13661734653221305943`, by `A115308.P13661734653221305943.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115308.P13661734653221305943

`8*a(floor((n+1)/8)-1)+7-(n+1)%8` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6, a(6)=7`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115308

/-- `8*a(floor((n+1)/8)-1)+7-(n+1)%8` -/
def P13661734653221305943.Spec : Prop :=
  ∀ n, P13661734653221305943.a n = A115308 (n + 1)

theorem P13661734653221305943.correct : P13661734653221305943.Spec := by
  intro n
  simp only [A115308, Nat.add_sub_cancel]

end A115308

/-! ## A115308.P16359447293533639902

`xor(n+1, A186684(A175782(3*n)))`
-/

namespace A115308.P16359447293533639902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A186684 (A175782 (3 * n)).toNat)

end

end A115308.P16359447293533639902

namespace A115308

/-- `xor(n+1, A186684(A175782(3*n)))` -/
def P16359447293533639902.Spec : Prop :=
  ∀ n, P16359447293533639902.a n = A115308 (n + 1)

end A115308

/-!
# A115309: a(n) = if n<9 then n else 9*a(floor(n/9)) + 8 - n mod 9.

The programs for A115309, the canonical program `A115309.P11221850018684474856` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115309 has offset 1).

The definition of A115309 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*a(floor((n+1)/9)-1)+8-(n+1)%9` (program `A115309.P11221850018684474856`, by `A115309.P11221850018684474856.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115309.P11221850018684474856

`9*a(floor((n+1)/9)-1)+8-(n+1)%9` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6, a(6)=7, a(7)=8`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115309

/-- `9*a(floor((n+1)/9)-1)+8-(n+1)%9` -/
def P11221850018684474856.Spec : Prop :=
  ∀ n, P11221850018684474856.a n = A115309 (n + 1)

theorem P11221850018684474856.correct : P11221850018684474856.Spec := by
  intro n
  simp only [A115309, Nat.add_sub_cancel]

end A115309

/-!
# A115310: Triangle read by rows, 0<=k<=n: T(n,k) = if n < 2*k then n-k+1 else (k+1)*T(k-1+floor((n-k+1)/(k+1)),k) + k - (n-k+1) mod (k+1).

The programs for A115310, there is no canonical definition to state claims against.
-/

/-! ## A115310.P11330549719299043844

`A119704(A080247(n)+A008683(n+5))`
-/

namespace A115310.P11330549719299043844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119704 (A080247 n + A008683 (n + 5)).toNat

end

end A115310.P11330549719299043844

/-!
# A115311: a(n) = gcd(Lucas(n)-1, Fibonacci(n)-1).

The programs for A115311, the canonical program `A115311.P16057340316265755568` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115311 has offset 1).

The definition of A115311 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(A000032(n+1)-1, A000045(n+1)-1)` (program `A115311.P16057340316265755568`, by `A115311.P16057340316265755568.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115311.P16057340316265755568

`gcd(A000032(n+1)-1, A000045(n+1)-1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A115311

/-- `gcd(A000032(n+1)-1, A000045(n+1)-1)` -/
def P16057340316265755568.Spec : Prop :=
  ∀ n, (P16057340316265755568.a n : ℤ) = A115311 (n + 1)

theorem P16057340316265755568.correct : P16057340316265755568.Spec := by
  intro n
  simp only [A115311, Nat.add_sub_cancel]

end A115311

/-! ## A115311.P116516923806225874

`gcd(A000045(n+2)+A000045(n)-1, A000045(n+1)-1)`
-/

namespace A115311.P116516923806225874
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000045 (n + 2) + A000045 n - 1) (A000045 (n + 1) - 1)

end

end A115311.P116516923806225874

namespace A115311

/-- `gcd(A000045(n+2)+A000045(n)-1, A000045(n+1)-1)` -/
def P116516923806225874.Spec : Prop :=
  ∀ n, (P116516923806225874.a n : ℤ) = A115311 (n + 1)

end A115311

/-! ## A115311.P14085821670066059204

`A131534(n)*A210209(n)`
-/

namespace A115311.P14085821670066059204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131534 n * A210209 n

end

end A115311.P14085821670066059204

namespace A115311

/-- `A131534(n)*A210209(n)` -/
def P14085821670066059204.Spec : Prop :=
  ∀ n, P14085821670066059204.a n = A115311 (n + 1)

end A115311

/-! ## A115311.P1894626767030640530

`lcm(A057079(n), A210209(n))`
-/

namespace A115311.P1894626767030640530
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A057079 n) (A210209 n)

end

end A115311.P1894626767030640530

namespace A115311

/-- `lcm(A057079(n), A210209(n))` -/
def P1894626767030640530.Spec : Prop :=
  ∀ n, (P1894626767030640530.a n : ℤ) = A115311 (n + 1)

end A115311

/-! ## A115311.P9977803240489838878

`A177702(n+1)*A210209(n)`
-/

namespace A115311.P9977803240489838878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177702 (n + 1) * A210209 n

end

end A115311.P9977803240489838878

namespace A115311

/-- `A177702(n+1)*A210209(n)` -/
def P9977803240489838878.Spec : Prop :=
  ∀ n, P9977803240489838878.a n = A115311 (n + 1)

end A115311

/-! ## A115311.P3944248948601535789

`gcd(2-A118658(n), A000071(n+1))`
-/

namespace A115311.P3944248948601535789
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 - A118658 n) (A000071 (n + 1))

end

end A115311.P3944248948601535789

namespace A115311

/-- `gcd(2-A118658(n), A000071(n+1))` -/
def P3944248948601535789.Spec : Prop :=
  ∀ n, (P3944248948601535789.a n : ℤ) = A115311 (n + 1)

end A115311

/-! ## A115311.P315078159127171223

`gcd(A000071(n+1), A140833(n))`
-/

namespace A115311.P315078159127171223
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000071 (n + 1)) (A140833 n)

end

end A115311.P315078159127171223

namespace A115311

/-- `gcd(A000071(n+1), A140833(n))` -/
def P315078159127171223.Spec : Prop :=
  ∀ n, (P315078159127171223.a n : ℤ) = A115311 (n + 1)

end A115311

/-! ## A115311.P7831986327371918478

`A210209(2*n+1)*A210209(n)`
-/

namespace A115311.P7831986327371918478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210209 (2 * n + 1) * A210209 n

end

end A115311.P7831986327371918478

namespace A115311

/-- `A210209(2*n+1)*A210209(n)` -/
def P7831986327371918478.Spec : Prop :=
  ∀ n, P7831986327371918478.a n = A115311 (n + 1)

end A115311

/-! ## A115311.P8714038005741988429

`gcd(2*A181716(n), A187890(n+1))`
-/

namespace A115311.P8714038005741988429
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * A181716 n) (A187890 (n + 1))

end

end A115311.P8714038005741988429

namespace A115311

/-- `gcd(2*A181716(n), A187890(n+1))` -/
def P8714038005741988429.Spec : Prop :=
  ∀ n, (P8714038005741988429.a n : ℤ) = A115311 (n + 1)

end A115311

/-! ## A115311.P10095521560617862845

`gcd(A001610(n), A022087(n))`
-/

namespace A115311.P10095521560617862845
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001610 n) (A022087 n)

end

end A115311.P10095521560617862845

namespace A115311

/-- `gcd(A001610(n), A022087(n))` -/
def P10095521560617862845.Spec : Prop :=
  ∀ n, (P10095521560617862845.a n : ℤ) = A115311 (n + 1)

end A115311

/-! ## A115311.P11862291895467201281

`gcd(A168674(n), A187892(n))`
-/

namespace A115311.P11862291895467201281
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A168674 n) (A187892 n)

end

end A115311.P11862291895467201281

namespace A115311

/-- `gcd(A168674(n), A187892(n))` -/
def P11862291895467201281.Spec : Prop :=
  ∀ n, (P11862291895467201281.a n : ℤ) = A115311 (n + 1)

end A115311

/-! ## A115311.P11671783003846062532

`gcd(A022091(n), A022311(n))`
-/

namespace A115311.P11671783003846062532
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A022091 n) (A022311 n)

end

end A115311.P11671783003846062532

namespace A115311

/-- `gcd(A022091(n), A022311(n))` -/
def P11671783003846062532.Spec : Prop :=
  ∀ n, (P11671783003846062532.a n : ℤ) = A115311 (n + 1)

end A115311

/-! ## A115311.P9456391399058327654

`gcd(A022313(n), A022315(n))`
-/

namespace A115311.P9456391399058327654
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A022313 n) (A022315 n)

end

end A115311.P9456391399058327654

namespace A115311

/-- `gcd(A022313(n), A022315(n))` -/
def P9456391399058327654.Spec : Prop :=
  ∀ n, (P9456391399058327654.a n : ℤ) = A115311 (n + 1)

end A115311

/-! ## A115311.P4425720272705247199

`gcd(2*A022308(n), A022309(n))`
-/

namespace A115311.P4425720272705247199
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * A022308 n) (A022309 n)

end

end A115311.P4425720272705247199

namespace A115311

/-- `gcd(2*A022308(n), A022309(n))` -/
def P4425720272705247199.Spec : Prop :=
  ∀ n, (P4425720272705247199.a n : ℤ) = A115311 (n + 1)

end A115311

/-! ## A115311.P13158298113317737353

`gcd(A022350(n), A187892(n))`
-/

namespace A115311.P13158298113317737353
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A022350 n) (A187892 n)

end

end A115311.P13158298113317737353

namespace A115311

/-- `gcd(A022350(n), A187892(n))` -/
def P13158298113317737353.Spec : Prop :=
  ∀ n, (P13158298113317737353.a n : ℤ) = A115311 (n + 1)

end A115311

/-! ## A115311.P3115059322248587882

`gcd(2*A000045(n), A022317(n))`
-/

namespace A115311.P3115059322248587882
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * A000045 n) (A022317 n)

end

end A115311.P3115059322248587882

namespace A115311

/-- `gcd(2*A000045(n), A022317(n))` -/
def P3115059322248587882.Spec : Prop :=
  ∀ n, (P3115059322248587882.a n : ℤ) = A115311 (n + 1)

end A115311

/-! ## A115311.P1890132669149513346

`gcd(A022356(n), A187890(n+1))`
-/

namespace A115311.P1890132669149513346
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A022356 n) (A187890 (n + 1))

end

end A115311.P1890132669149513346

namespace A115311

/-- `gcd(A022356(n), A187890(n+1))` -/
def P1890132669149513346.Spec : Prop :=
  ∀ n, (P1890132669149513346.a n : ℤ) = A115311 (n + 1)

end A115311

/-! ## A115311.P466728176864223825

`gcd(A006327(n+4), A142245(n))`
-/

namespace A115311.P466728176864223825
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A006327 (n + 4)) (A142245 n)

end

end A115311.P466728176864223825

namespace A115311

/-- `gcd(A006327(n+4), A142245(n))` -/
def P466728176864223825.Spec : Prop :=
  ∀ n, (P466728176864223825.a n : ℤ) = A115311 (n + 1)

end A115311

/-! ## A115311.P17391673725152873885

`gcd(A059929(n), A097040(n+1))`
-/

namespace A115311.P17391673725152873885
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A059929 n) (A097040 (n + 1))

end

end A115311.P17391673725152873885

namespace A115311

/-- `gcd(A059929(n), A097040(n+1))` -/
def P17391673725152873885.Spec : Prop :=
  ∀ n, (P17391673725152873885.a n : ℤ) = A115311 (n + 1)

end A115311

/-! ## A115311.P15683533351402910938

`gcd(A007492(2*(n+1)), A362067(n))`
-/

namespace A115311.P15683533351402910938
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007492 (2 * (n + 1))) (A362067 n)

end

end A115311.P15683533351402910938

namespace A115311

/-- `gcd(A007492(2*(n+1)), A362067(n))` -/
def P15683533351402910938.Spec : Prop :=
  ∀ n, (P15683533351402910938.a n : ℤ) = A115311 (n + 1)

end A115311

/-!
# A115312: a(n) = gcd(Lucas(n)-1, Fibonacci(n)+1).

The programs for A115312, the canonical program `A115312.P5425385254307213951` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115312 has offset 1).

The definition of A115312 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(A000032(n+1)-1, A000045(n+1)+1)` (program `A115312.P5425385254307213951`, by `A115312.P5425385254307213951.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115312.P5425385254307213951

`gcd(A000032(n+1)-1, A000045(n+1)+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A115312

/-- `gcd(A000032(n+1)-1, A000045(n+1)+1)` -/
def P5425385254307213951.Spec : Prop :=
  ∀ n, (P5425385254307213951.a n : ℤ) = A115312 (n + 1)

theorem P5425385254307213951.correct : P5425385254307213951.Spec := by
  intro n
  simp only [A115312, Nat.add_sub_cancel]

end A115312

/-! ## A115312.P1383626851749519216

`gcd(A000045(n+2)+A000045(n)-1, A000045(n+1)+1)`
-/

namespace A115312.P1383626851749519216
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000045 (n + 2) + A000045 n - 1) (A000045 (n + 1) + 1)

end

end A115312.P1383626851749519216

namespace A115312

/-- `gcd(A000045(n+2)+A000045(n)-1, A000045(n+1)+1)` -/
def P1383626851749519216.Spec : Prop :=
  ∀ n, (P1383626851749519216.a n : ℤ) = A115312 (n + 1)

end A115312

/-! ## A115312.P5786232800808461001

`gcd(A001610(n), A001611(n+1))`
-/

namespace A115312.P5786232800808461001
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001610 n) (A001611 (n + 1))

end

end A115312.P5786232800808461001

namespace A115312

/-- `gcd(A001610(n), A001611(n+1))` -/
def P5786232800808461001.Spec : Prop :=
  ∀ n, (P5786232800808461001.a n : ℤ) = A115312 (n + 1)

end A115312

/-! ## A115312.P4958714433601680562

`gcd(record[A118658(n)], A001610(n))`
-/

namespace A115312.P4958714433601680562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A001610 n)

end

end A115312.P4958714433601680562

namespace A115312

/-- `gcd(record[A118658(n)], A001610(n))` -/
def P4958714433601680562.Spec : Prop :=
  ∀ n, (P4958714433601680562.a n : ℤ) = A115312 (n + 1)

end A115312

/-! ## A115312.P13208234453963345432

`gcd(A001611(A000027(n+1)), A001611(n+4))`
-/

namespace A115312.P13208234453963345432
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001611 (A000027 (n + 1)).toNat) (A001611 (n + 4))

end

end A115312.P13208234453963345432

namespace A115312

/-- `gcd(A001611(A000027(n+1)), A001611(n+4))` -/
def P13208234453963345432.Spec : Prop :=
  ∀ n, (P13208234453963345432.a n : ℤ) = A115312 (n + 1)

end A115312

/-! ## A115312.P2194812269684087686

`gcd(2*A048577(n), A020706(n))`
-/

namespace A115312.P2194812269684087686
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * A048577 n) (A020706 n)

end

end A115312.P2194812269684087686

namespace A115312

/-- `gcd(2*A048577(n), A020706(n))` -/
def P2194812269684087686.Spec : Prop :=
  ∀ n, (P2194812269684087686.a n : ℤ) = A115312 (n + 1)

end A115312

/-! ## A115312.P14642034247634236365

`gcd(2*A226271(n+1), A226271(n+2))`
-/

namespace A115312.P14642034247634236365
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * A226271 (n + 1)) (A226271 (n + 2))

end

end A115312.P14642034247634236365

namespace A115312

/-- `gcd(2*A226271(n+1), A226271(n+2))` -/
def P14642034247634236365.Spec : Prop :=
  ∀ n, (P14642034247634236365.a n : ℤ) = A115312 (n + 1)

end A115312

/-! ## A115312.P6532732057123536985

`gcd(A007492(n+1), A362067(n))`
-/

namespace A115312.P6532732057123536985
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007492 (n + 1)) (A362067 n)

end

end A115312.P6532732057123536985

namespace A115312

/-- `gcd(A007492(n+1), A362067(n))` -/
def P6532732057123536985.Spec : Prop :=
  ∀ n, (P6532732057123536985.a n : ℤ) = A115312 (n + 1)

end A115312

/-! ## A115312.P6469812353444438736

`gcd(Δ[A002062(n+2)], A001611(2*(n+1)))`
-/

namespace A115312.P6469812353444438736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002062 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A001611 (2 * (n + 1)))

end

end A115312.P6469812353444438736

namespace A115312

/-- `gcd(Δ[A002062(n+2)], A001611(2*(n+1)))` -/
def P6469812353444438736.Spec : Prop :=
  ∀ n, (P6469812353444438736.a n : ℤ) = A115312 (n + 1)

end A115312

/-!
# A115313: a(n) = gcd(Lucas(n)+1, Fibonacci(n)+1).

The programs for A115313, the canonical program `A115313.P16088312508222695933` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115313 has offset 1).

The definition of A115313 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(A000032(n+1)+1, A000045(n+1)+1)` (program `A115313.P16088312508222695933`, by `A115313.P16088312508222695933.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115313.P16088312508222695933

`gcd(A000032(n+1)+1, A000045(n+1)+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A115313

/-- `gcd(A000032(n+1)+1, A000045(n+1)+1)` -/
def P16088312508222695933.Spec : Prop :=
  ∀ n, (P16088312508222695933.a n : ℤ) = A115313 (n + 1)

theorem P16088312508222695933.correct : P16088312508222695933.Spec := by
  intro n
  simp only [A115313, Nat.add_sub_cancel]

end A115313

/-! ## A115313.P17151833274571893118

`gcd(A000045(n+2)+A000045(n)+1, A000045(n+1)+1)`
-/

namespace A115313.P17151833274571893118
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000045 (n + 2) + A000045 n + 1) (A000045 (n + 1) + 1)

end

end A115313.P17151833274571893118

namespace A115313

/-- `gcd(A000045(n+2)+A000045(n)+1, A000045(n+1)+1)` -/
def P17151833274571893118.Spec : Prop :=
  ∀ n, (P17151833274571893118.a n : ℤ) = A115313 (n + 1)

end A115313

/-! ## A115313.P8262768449345497986

`gcd(A000045(n+1)+1, 2*A000045(n))`
-/

namespace A115313.P8262768449345497986
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000045 (n + 1) + 1) (2 * A000045 n)

end

end A115313.P8262768449345497986

namespace A115313

/-- `gcd(A000045(n+1)+1, 2*A000045(n))` -/
def P8262768449345497986.Spec : Prop :=
  ∀ n, (P8262768449345497986.a n : ℤ) = A115313 (n + 1)

end A115313

/-! ## A115313.P10566003344604443926

`gcd(record[A226649(n)], A001612(n+1))`
-/

namespace A115313.P10566003344604443926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226649 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A001612 (n + 1))

end

end A115313.P10566003344604443926

namespace A115313

/-- `gcd(record[A226649(n)], A001612(n+1))` -/
def P10566003344604443926.Spec : Prop :=
  ∀ n, (P10566003344604443926.a n : ℤ) = A115313 (n + 1)

end A115313

/-! ## A115313.P16226459418612208159

`gcd(A000032(n+1)+1, A006355(n+1))`
-/

namespace A115313.P16226459418612208159
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000032 (n + 1) + 1) (A006355 (n + 1))

end

end A115313.P16226459418612208159

namespace A115313

/-- `gcd(A000032(n+1)+1, A006355(n+1))` -/
def P16226459418612208159.Spec : Prop :=
  ∀ n, (P16226459418612208159.a n : ℤ) = A115313 (n + 1)

end A115313

/-! ## A115313.P2001186500827886616

`gcd(Δ[A001595(n)], A001611(n+1))`
-/

namespace A115313.P2001186500827886616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A001611 (n + 1))

end

end A115313.P2001186500827886616

namespace A115313

/-- `gcd(Δ[A001595(n)], A001611(n+1))` -/
def P2001186500827886616.Spec : Prop :=
  ∀ n, (P2001186500827886616.a n : ℤ) = A115313 (n + 1)

end A115313

/-! ## A115313.P9366510058427930494

`gcd(Δ[A002062(n+2)], A157726(n+4))`
-/

namespace A115313.P9366510058427930494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002062 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A157726 (n + 4))

end

end A115313.P9366510058427930494

namespace A115313

/-- `gcd(Δ[A002062(n+2)], A157726(n+4))` -/
def P9366510058427930494.Spec : Prop :=
  ∀ n, (P9366510058427930494.a n : ℤ) = A115313 (n + 1)

end A115313

/-! ## A115313.P5305103154839060017

`gcd(A022107(n)+1, A022356(n))`
-/

namespace A115313.P5305103154839060017
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A022107 n + 1) (A022356 n)

end

end A115313.P5305103154839060017

namespace A115313

/-- `gcd(A022107(n)+1, A022356(n))` -/
def P5305103154839060017.Spec : Prop :=
  ∀ n, (P5305103154839060017.a n : ℤ) = A115313 (n + 1)

end A115313

/-! ## A115313.P10795328218487304758

`gcd(A000071(n+1)+2, A140833(n)²)`
-/

namespace A115313.P10795328218487304758
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000071 (n + 1) + 2) (A140833 n ^ 2)

end

end A115313.P10795328218487304758

namespace A115313

/-- `gcd(A000071(n+1)+2, A140833(n)²)` -/
def P10795328218487304758.Spec : Prop :=
  ∀ n, (P10795328218487304758.a n : ℤ) = A115313 (n + 1)

end A115313

/-! ## A115313.P354833430767861241

`gcd(A001611(2*n)*A001611(n+1), A000071(2*(n+1)))`
-/

namespace A115313.P354833430767861241
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001611 (2 * n) * A001611 (n + 1)) (A000071 (2 * (n + 1)))

end

end A115313.P354833430767861241

namespace A115313

/-- `gcd(A001611(2*n)*A001611(n+1), A000071(2*(n+1)))` -/
def P354833430767861241.Spec : Prop :=
  ∀ n, (P354833430767861241.a n : ℤ) = A115313 (n + 1)

end A115313

/-!
# A115314: a(n) = gcd(Lucas(n)+1, Fibonacci(n)-1).

The programs for A115314, the canonical program `A115314.P9776669628110428245` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115314 has offset 1).

The definition of A115314 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(A000032(n+1)+1, A000045(n+1)-1)` (program `A115314.P9776669628110428245`, by `A115314.P9776669628110428245.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115314.P9776669628110428245

`gcd(A000032(n+1)+1, A000045(n+1)-1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A115314

/-- `gcd(A000032(n+1)+1, A000045(n+1)-1)` -/
def P9776669628110428245.Spec : Prop :=
  ∀ n, (P9776669628110428245.a n : ℤ) = A115314 (n + 1)

theorem P9776669628110428245.correct : P9776669628110428245.Spec := by
  intro n
  simp only [A115314, Nat.add_sub_cancel]

end A115314

/-! ## A115314.P17336409710576076235

`gcd(A000045(n+2)+A000045(n)+1, A000045(n+1)-1)`
-/

namespace A115314.P17336409710576076235
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000045 (n + 2) + A000045 n + 1) (A000045 (n + 1) - 1)

end

end A115314.P17336409710576076235

namespace A115314

/-- `gcd(A000045(n+2)+A000045(n)+1, A000045(n+1)-1)` -/
def P17336409710576076235.Spec : Prop :=
  ∀ n, (P17336409710576076235.a n : ℤ) = A115314 (n + 1)

end A115314

/-! ## A115314.P6993412872261958679

`gcd(A140833(n)+2, A000071(n+1))`
-/

namespace A115314.P6993412872261958679
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A140833 n + 2) (A000071 (n + 1))

end

end A115314.P6993412872261958679

namespace A115314

/-- `gcd(A140833(n)+2, A000071(n+1))` -/
def P6993412872261958679.Spec : Prop :=
  ∀ n, (P6993412872261958679.a n : ℤ) = A115314 (n + 1)

end A115314

/-! ## A115314.P5917059555187559242

`gcd(A001612(n+1), A226649(2*n))`
-/

namespace A115314.P5917059555187559242
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001612 (n + 1)) (A226649 (2 * n))

end

end A115314.P5917059555187559242

namespace A115314

/-- `gcd(A001612(n+1), A226649(2*n))` -/
def P5917059555187559242.Spec : Prop :=
  ∀ n, (P5917059555187559242.a n : ℤ) = A115314 (n + 1)

end A115314

/-! ## A115314.P10424910521698932209

`gcd(record[A118658(n)], A000071(n+1))`
-/

namespace A115314.P10424910521698932209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A000071 (n + 1))

end

end A115314.P10424910521698932209

namespace A115314

/-- `gcd(record[A118658(n)], A000071(n+1))` -/
def P10424910521698932209.Spec : Prop :=
  ∀ n, (P10424910521698932209.a n : ℤ) = A115314 (n + 1)

end A115314

/-! ## A115314.P15052719749725469697

`gcd(Δ[A065220(n+2)], A000071(n+4))`
-/

namespace A115314.P15052719749725469697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065220 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A000071 (n + 4))

end

end A115314.P15052719749725469697

namespace A115314

/-- `gcd(Δ[A065220(n+2)], A000071(n+4))` -/
def P15052719749725469697.Spec : Prop :=
  ∀ n, (P15052719749725469697.a n : ℤ) = A115314 (n + 1)

end A115314

/-!
# A115315: a(n) = floor(L^3*{phi^(3*n-2), phi^(3*n-1), phi^(3*n-2) + phi^(3*n-1)}) where L = (1 + sqrt(5))/(2*sqrt(5)) and phi = (1 + sqrt(5))/2.

The programs for A115315, the canonical program `A115315.P7389026332501291659` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115315 has offset 0).

The definition of A115315 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 477 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A115315.P6352308088696633737

`ogf((x^2-x^4-x^5+2x^6+x^7-2x^8+x^10)/(1-2x-x^2+3x^3+x^4-2x^5-3x^6+2x^7+4x^8-2x^9-3x^10+3x^12+x^13-3x^14+x^16))`
-/

namespace A115315.P6352308088696633737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 0, -1, -1, 2, 1, -2, 0, 1] [1, -2, -1, 3, 1, -2, -3, 2, 4, -2, -3, 0, 3, 1, -3, 0, 1] n

end

end A115315.P6352308088696633737

namespace A115315

/-- `ogf((x^2-x^4-x^5+2x^6+x^7-2x^8+x^10)/(1-2x-x^2+3x^3+x^4-2x^5-3x^6+2x^7+4x^8-2x^9-3x^10+3x^12+x^13-3x^14+x^16))` -/
def P6352308088696633737.Spec : Prop :=
  ∀ n, P6352308088696633737.a n = A115315 n

end A115315

/-! ## A115315.P7389026332501291659

`floor(A052952(n+2)/5)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A115315

/-- `floor(A052952(n+2)/5)` -/
def P7389026332501291659.Spec : Prop :=
  ∀ n, P7389026332501291659.a n = A115315 n

theorem P7389026332501291659.correct : P7389026332501291659.Spec := by
  intro n
  simp only [A115315]

end A115315

/-! ## A115315.P12477375309622598866

`floor(A062114(n+4)/10)`
-/

namespace A115315.P12477375309622598866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A062114 (n + 4) : ℚ) / 10⌋

end

end A115315.P12477375309622598866

namespace A115315

/-- `floor(A062114(n+4)/10)` -/
def P12477375309622598866.Spec : Prop :=
  ∀ n, P12477375309622598866.a n = A115315 n

end A115315

/-! ## A115315.P11589692571803042215

`floor(A066983(n+6)/10)`
-/

namespace A115315.P11589692571803042215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A066983 (n + 6) : ℚ) / 10⌋

end

end A115315.P11589692571803042215

namespace A115315

/-- `floor(A066983(n+6)/10)` -/
def P11589692571803042215.Spec : Prop :=
  ∀ n, P11589692571803042215.a n = A115315 n

end A115315

/-! ## A115315.P9080705576726826511

`floor(A097133(n+4)/15)`
-/

namespace A115315.P9080705576726826511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A097133 (n + 4) : ℚ) / 15⌋

end

end A115315.P9080705576726826511

namespace A115315

/-- `floor(A097133(n+4)/15)` -/
def P9080705576726826511.Spec : Prop :=
  ∀ n, P9080705576726826511.a n = A115315 n

end A115315

/-! ## A115315.P7736701775598893423

`floor(A001657(n+11)/A001656(n+14))`
-/

namespace A115315.P7736701775598893423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001657 (n + 11) : ℚ) / (A001656 (n + 14) : ℚ)⌋

end

end A115315.P7736701775598893423

namespace A115315

/-- `floor(A001657(n+11)/A001656(n+14))` -/
def P7736701775598893423.Spec : Prop :=
  ∀ n, P7736701775598893423.a n = A115315 n

end A115315

/-!
# A115316: Lexicographically earliest permutation of the natural numbers such that each prime number is followed by exactly two composite numbers.

The programs for A115316, there is no canonical definition to state claims against.
-/

/-! ## A115316.P3807478049059143145

`A073846(A265667(n)+1)`
-/

namespace A115316.P3807478049059143145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (A265667 n + 1).toNat

end

end A115316.P3807478049059143145

/-! ## A115316.P13339255299673212900

`A115317(A115318(n+1))`
-/

namespace A115316.P13339255299673212900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115317 (A115318 (n + 1)).toNat

end

end A115316.P13339255299673212900

/-! ## A115316.P900259436922095205

`fo[A115318(n+1)-1]+1`
-/

namespace A115316.P900259436922095205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115318 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A115316.P900259436922095205

/-! ## A115316.P2580339873704309619

`A115318(A115317(n+1))`
-/

namespace A115316.P2580339873704309619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115318 (A115317 (n + 1)).toNat

end

end A115316.P2580339873704309619

/-!
# A115317: a(n) = A115316(A115316(n)).

The programs for A115317, there is no canonical definition to state claims against.
-/

/-! ## A115317.P13334084253367120205

`A115316(A115316(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A115317.P13334084253367120205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115316 (A115316 (n + 1)).toNat

end

end A115317.P13334084253367120205

/-! ## A115317.P12588504697085567695

`fo[A115319(n+1)-1]+1`
-/

namespace A115317.P12588504697085567695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115319 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A115317.P12588504697085567695

/-!
# A115318: Inverse of A115316.

The programs for A115318, there is no canonical definition to state claims against.
-/

/-! ## A115318.P8094924169080209652

`A115316(A115319(n+1))`
-/

namespace A115318.P8094924169080209652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115316 (A115319 (n + 1)).toNat

end

end A115318.P8094924169080209652

/-! ## A115318.P2286615338920963586

`A115319(A115316(n+1))`
-/

namespace A115318.P2286615338920963586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115319 (A115316 (n + 1)).toNat

end

end A115318.P2286615338920963586

/-! ## A115318.P7009053775539369211

`fo[A115316(n+1)-1]+1`
-/

namespace A115318.P7009053775539369211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115316 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A115318.P7009053775539369211

/-!
# A115319: a(n) = A115318(A115318(n)).

The programs for A115319, there is no canonical definition to state claims against.
-/

/-! ## A115319.P12937976069550123968

`A115318(A115318(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A115319.P12937976069550123968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115318 (A115318 (n + 1)).toNat

end

end A115319.P12937976069550123968

/-! ## A115319.P3437445618461404025

`fo[A115317(n+1)-1]+1`
-/

namespace A115319.P3437445618461404025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115317 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A115319.P3437445618461404025

/-!
# A115320: Triangle read by rows. Let L(m,n) = largest integer such that if each symbol in an m X n array appears at most L(m,n) times, then the array must have a transversal. Values are shown in this order: L(m,n), n>=2, m=n, n-1, n-2, ...,2.

The programs for A115320, there is no canonical definition to state claims against.
-/

/-! ## A115320.P3241793963500127677

`A115321(∑[char[∑[n]]]²+1-n)`
-/

namespace A115320.P3241793963500127677
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115321 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + 1 - n)

end

end A115320.P3241793963500127677

/-!
# A115321: Triangle read by rows. Let L(m,n) = largest integer such that if each symbol in an m X n array appears at most L(m,n) times, then the array must have a transversal. Values are shown in this order: L(m,n), n>=2, m=2, 3, ..., n-1, n.

The programs for A115321, there is no canonical definition to state claims against.
-/

/-! ## A115321.P2049408093873293051

`A115320(∑[char[∑[n]]]²-n+1)`
-/

namespace A115321.P2049408093873293051
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115320 ((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ) + 1).toNat

end

end A115321.P2049408093873293051

/-!
# A115322: Triangle of coefficients of Pell polynomials.

The programs for A115322, the canonical program `A115322.P1474604407657052441` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115322 has offset 1).

The definition of A115322 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A115322.P9012180594881900663

`2*T(n-1,k-1)+T(n-2,k)` with `a(0)=1`
-/

namespace A115322.P9012180594881900663
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n

end

end A115322.P9012180594881900663

namespace A115322

/-- `2*T(n-1,k-1)+T(n-2,k)` -/
def P9012180594881900663.Spec : Prop :=
  ∀ n, (P9012180594881900663.a n : ℤ) = A115322 (n + 1)

end A115322

/-! ## A115322.P439673114129282305

`T(n-1,k-1)+T(n-1,k-1)+T(n-2,k)` with `a(0)=1`
-/

namespace A115322.P439673114129282305
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n

end

end A115322.P439673114129282305

namespace A115322

/-- `T(n-1,k-1)+T(n-1,k-1)+T(n-2,k)` -/
def P439673114129282305.Spec : Prop :=
  ∀ n, (P439673114129282305.a n : ℤ) = A115322 (n + 1)

end A115322

/-! ## A115322.P1072067579600819203

`2*T(n-1,k-1)-(T(n-1,k)-1)*T(n-2,k)` with `a(0)=1`
-/

namespace A115322.P1072067579600819203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUp a n - 1) * SequenceMachineLib.triUp2 a n

end

end A115322.P1072067579600819203

namespace A115322

/-- `2*T(n-1,k-1)-(T(n-1,k)-1)*T(n-2,k)` -/
def P1072067579600819203.Spec : Prop :=
  ∀ n, P1072067579600819203.a n = A115322 (n + 1)

end A115322

/-! ## A115322.P17325226775899821811

`2*T(n-1,k-1)-(T(n,k-1)-1)*T(n-2,k)` with `a(0)=1`
-/

namespace A115322.P17325226775899821811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triLeft a n - 1) * SequenceMachineLib.triUp2 a n

end

end A115322.P17325226775899821811

namespace A115322

/-- `2*T(n-1,k-1)-(T(n,k-1)-1)*T(n-2,k)` -/
def P17325226775899821811.Spec : Prop :=
  ∀ n, P17325226775899821811.a n = A115322 (n + 1)

end A115322

/-! ## A115322.P2313209570853195486

`T(n-2,k)-2*(T(n-1,k-1)-2*T(n-1,k-1))` with `a(0)=1`
-/

namespace A115322.P2313209570853195486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2 a n - 2 * (SequenceMachineLib.triUpLeft a n - 2 * SequenceMachineLib.triUpLeft a n)

end

end A115322.P2313209570853195486

namespace A115322

/-- `T(n-2,k)-2*(T(n-1,k-1)-2*T(n-1,k-1))` -/
def P2313209570853195486.Spec : Prop :=
  ∀ n, P2313209570853195486.a n = A115322 (n + 1)

end A115322

/-! ## A115322.P17835630662745950073

`T(row(n)-2, col(n))+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A115322.P17835630662745950073
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) (SequenceMachineLib.triCol n : ℤ) + 2 * SequenceMachineLib.triUpLeft a n

end

end A115322.P17835630662745950073

namespace A115322

/-- `T(row(n)-2, col(n))+2*T(n-1,k-1)` -/
def P17835630662745950073.Spec : Prop :=
  ∀ n, (P17835630662745950073.a n : ℤ) = A115322 (n + 1)

end A115322

/-! ## A115322.P1474604407657052441

`abs(A053117(n))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A115322

/-- `abs(A053117(n))` -/
def P1474604407657052441.Spec : Prop :=
  ∀ n, P1474604407657052441.a n = A115322 (n + 1)

theorem P1474604407657052441.correct : P1474604407657052441.Spec := by
  intro n
  simp only [A115322, Nat.add_sub_cancel]

end A115322

/-! ## A115322.P4497233748814244350

`A053117(n)*A117568(n)`
-/

namespace A115322.P4497233748814244350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053117 n * A117568 n

end

end A115322.P4497233748814244350

namespace A115322

/-- `A053117(n)*A117568(n)` -/
def P4497233748814244350.Spec : Prop :=
  ∀ n, P4497233748814244350.a n = A115322 (n + 1)

end A115322

/-! ## A115322.P15858418591567512047

`A046854(n)*A130125(n)`
-/

namespace A115322.P15858418591567512047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046854 n * A130125 n

end

end A115322.P15858418591567512047

namespace A115322

/-- `A046854(n)*A130125(n)` -/
def P15858418591567512047.Spec : Prop :=
  ∀ n, P15858418591567512047.a n = A115322 (n + 1)

end A115322

/-! ## A115322.P3743037755215743465

`A059268(n)*A168561(n)`
-/

namespace A115322.P3743037755215743465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A168561 n

end

end A115322.P3743037755215743465

namespace A115322

/-- `A059268(n)*A168561(n)` -/
def P3743037755215743465.Spec : Prop :=
  ∀ n, P3743037755215743465.a n = A115322 (n + 1)

end A115322

/-! ## A115322.P11516902568147865127

`A130125(n)*A134513(n)`
-/

namespace A115322.P11516902568147865127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130125 n * A134513 n

end

end A115322.P11516902568147865127

namespace A115322

/-- `A130125(n)*A134513(n)` -/
def P11516902568147865127.Spec : Prop :=
  ∀ n, P11516902568147865127.a n = A115322 (n + 1)

end A115322

/-! ## A115322.P15838635476283600933

`A130125(n)*A168561(n)`
-/

namespace A115322.P15838635476283600933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130125 n * A168561 n

end

end A115322.P15838635476283600933

namespace A115322

/-- `A130125(n)*A168561(n)` -/
def P15838635476283600933.Spec : Prop :=
  ∀ n, P15838635476283600933.a n = A115322 (n + 1)

end A115322

/-! ## A115322.P7917354778360520114

`A053117(n)*A369736(n)`
-/

namespace A115322.P7917354778360520114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053117 n * A369736 n

end

end A115322.P7917354778360520114

namespace A115322

/-- `A053117(n)*A369736(n)` -/
def P7917354778360520114.Spec : Prop :=
  ∀ n, P7917354778360520114.a n = A115322 (n + 1)

end A115322

/-! ## A115322.P15362969270956550957

`gcd(A000038(n), A053117(n))`
-/

namespace A115322.P15362969270956550957
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A053117 n)

end

end A115322.P15362969270956550957

namespace A115322

/-- `gcd(A000038(n), A053117(n))` -/
def P15362969270956550957.Spec : Prop :=
  ∀ n, (P15362969270956550957.a n : ℤ) = A115322 (n + 1)

end A115322

/-! ## A115322.P230823796953109404

`lcm(A049310(n), A053117(n))`
-/

namespace A115322.P230823796953109404
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A049310 n) (A053117 n)

end

end A115322.P230823796953109404

namespace A115322

/-- `lcm(A049310(n), A053117(n))` -/
def P230823796953109404.Spec : Prop :=
  ∀ n, (P230823796953109404.a n : ℤ) = A115322 (n + 1)

end A115322

/-! ## A115322.P7807343873719631992

`abs(A049310(n)*A059268(n))`
-/

namespace A115322.P7807343873719631992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A049310 n * A059268 n|

end

end A115322.P7807343873719631992

namespace A115322

/-- `abs(A049310(n)*A059268(n))` -/
def P7807343873719631992.Spec : Prop :=
  ∀ n, P7807343873719631992.a n = A115322 (n + 1)

end A115322

/-! ## A115322.P2044510925345071791

`A053117(n)*A130194(n+1)`
-/

namespace A115322.P2044510925345071791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053117 n * A130194 (n + 1)

end

end A115322.P2044510925345071791

namespace A115322

/-- `A053117(n)*A130194(n+1)` -/
def P2044510925345071791.Spec : Prop :=
  ∀ n, P2044510925345071791.a n = A115322 (n + 1)

end A115322

/-! ## A115322.P14733313105984027843

`A130125(n)*A134505(n+1)`
-/

namespace A115322.P14733313105984027843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130125 n * A134505 (n + 1)

end

end A115322.P14733313105984027843

namespace A115322

/-- `A130125(n)*A134505(n+1)` -/
def P14733313105984027843.Spec : Prop :=
  ∀ n, P14733313105984027843.a n = A115322 (n + 1)

end A115322

/-! ## A115322.P15426032573693981229

`abs(A053118(A061579(n)))`
-/

namespace A115322.P15426032573693981229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A053118 (A061579 n).toNat|

end

end A115322.P15426032573693981229

namespace A115322

/-- `abs(A053118(A061579(n)))` -/
def P15426032573693981229.Spec : Prop :=
  ∀ n, P15426032573693981229.a n = A115322 (n + 1)

end A115322

/-! ## A115322.P17411351321641409773

`A053117(n)²^(1/A020639(A000010(n+1)))`
-/

namespace A115322.P17411351321641409773
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053117 n ^ 2 : ℝ) ^ (1 / (A020639 (A000010 (n + 1)).toNat : ℚ) : ℝ)

end

end A115322.P17411351321641409773

namespace A115322

/-- `A053117(n)²^(1/A020639(A000010(n+1)))` -/
def P17411351321641409773.Spec : Prop :=
  ∀ n, P17411351321641409773.a n = (A115322 (n + 1) : ℝ)

end A115322

/-!
# A115324: Central terms of the rows of triangle A115323.

The programs for A115324, there is no canonical definition to state claims against.
-/

/-! ## A115324.P8276403280308942690

`A115323(∑[2*n])`
-/

namespace A115324.P8276403280308942690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115323 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A115324.P8276403280308942690

/-! ## A115324.P5907594533981302150

`A008647(2*A055729(n+1))`
-/

namespace A115324.P5907594533981302150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008647 (2 * A055729 (n + 1)).toNat

end

end A115324.P5907594533981302150

/-! ## A115324.P5986934222510490559

`A256544(A154654(n))`
-/

namespace A115324.P5986934222510490559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256544 (A154654 n).toNat

end

end A115324.P5986934222510490559

/-!
# A115325: Rightmost diagonal of triangle A115323.

The programs for A115325, there is no canonical definition to state claims against.
-/

/-! ## A115325.P3836702054110373379

`A115323(n*(2+n))`
-/

namespace A115325.P3836702054110373379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115323 (n * (2 + n))

end

end A115325.P3836702054110373379

/-! ## A115325.P9144186066516760939

`A226762(A052541(n))`
-/

namespace A115325.P9144186066516760939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226762 (A052541 n).toNat

end

end A115325.P9144186066516760939

/-! ## A115325.P2187111887428149209

`A401118(A008909(n+1))`
-/

namespace A115325.P2187111887428149209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401118 (A008909 (n + 1)).toNat

end

end A115325.P2187111887428149209

/-!
# A115326: E.g.f.: exp(x/(1-2*x))/sqrt(1-4*x^2).

The programs for A115326, there is no canonical definition to state claims against.
-/

/-! ## A115326.P17669838279598785765

`∑{#}[n, C(#, n-#)*n!/#!]²`
-/

namespace A115326.P17669838279598785765
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (Nat.choose k ((n : ℤ) - (k : ℤ)).toNat * Nat.factorial n : ℚ) / (Nat.factorial k : ℚ)) ^ 2

end

end A115326.P17669838279598785765

/-! ## A115326.P3306701197472447187

`∑{#}[n, C(#, n-#)*n!/#!]^2`
-/

namespace A115326.P3306701197472447187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (Nat.choose k ((n : ℤ) - (k : ℤ)).toNat * Nat.factorial n : ℚ) / (Nat.factorial k : ℚ)) ^ 2

end

end A115326.P3306701197472447187

/-! ## A115326.P10234494015636799386

`A047974(n)²`
-/

namespace A115326.P10234494015636799386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047974 n ^ 2

end

end A115326.P10234494015636799386

/-! ## A115326.P15676130156886915406

`A122832(∑[n])²`
-/

namespace A115326.P15676130156886915406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122832 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A115326.P15676130156886915406

/-! ## A115326.P17761991313830316901

`A293669(∑[n+2]-1)²`
-/

namespace A115326.P17761991313830316901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293669 (∑ j ∈ Finset.range (n + 1), f1 j - 1) ^ 2

end

end A115326.P17761991313830316901

/-! ## A115326.P1694457025891266184

`A361277(∑[n+1]+n)²`
-/

namespace A115326.P1694457025891266184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361277 (∑ j ∈ Finset.range (n + 1), f1 j + n) ^ 2

end

end A115326.P1694457025891266184

/-! ## A115326.P2782069528320600059

`(A291632(n+1)/(n+1))²`
-/

namespace A115326.P2782069528320600059
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A291632 (n + 1) : ℚ) / (n + 1 : ℚ)) ^ 2

end

end A115326.P2782069528320600059

/-! ## A115326.P10418747895044836370

`or(1, A261764(A133263(n))²)`
-/

namespace A115326.P10418747895044836370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A261764 (A133263 n).toNat ^ 2)

end

end A115326.P10418747895044836370

/-! ## A115326.P5222368940541023215

`(A018191(n)-A291632(n))²`
-/

namespace A115326.P5222368940541023215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A018191 n - A291632 n) ^ 2

end

end A115326.P5222368940541023215

/-! ## A115326.P8470524954574793100

`A047974(n)^(2%A080036(n))`
-/

namespace A115326.P8470524954574793100
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047974 n : ℚ) ^ (Int.tmod 2 (A080036 n) : ℤ)

end

end A115326.P8470524954574793100

/-!
# A115327: E.g.f.: exp(x + 3/2*x^2).

The programs for A115327, the canonical program `A115327.P4110530999022315963` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115327 has offset 0).

The definition of A115327 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A115327.P4110530999022315963

`a(n-1)+3*(n-1)*a(n-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115327

/-- `a(n-1)+3*(n-1)*a(n-2)` -/
def P4110530999022315963.Spec : Prop :=
  ∀ n, P4110530999022315963.a n = A115327 n

theorem P4110530999022315963.correct : P4110530999022315963.Spec := by
  intro n
  simp only [A115327]

end A115327

/-! ## A115327.P2599192926519230172

`n!*∑{#}[floor(n/2), 3^#/(2^#*#!*(n-2*#)!)]`
-/

namespace A115327.P2599192926519230172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1).toNat, (3 ^ k : ℚ) / (2 ^ k * Nat.factorial k * Nat.factorial ((n : ℤ) - (2 * k : ℤ)).toNat : ℚ))

end

end A115327.P2599192926519230172

namespace A115327

/-- `n!*∑{#}[floor(n/2), 3^#/(2^#*#!*(n-2*#)!)]` -/
def P2599192926519230172.Spec : Prop :=
  ∀ n, P2599192926519230172.a n = (A115327 n : ℚ)

end A115327

/-! ## A115327.P16499447132920641776

`∏[3*(n-1)/a(n-1)+1]` with `a(0)=1, a(1)=1`
-/

namespace A115327.P16499447132920641776
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  3 * (((n : ℤ) - 1 : ℚ) / f1 (n - 1)) + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A115327.P16499447132920641776

namespace A115327

/-- `∏[3*(n-1)/a(n-1)+1]` -/
def P16499447132920641776.Spec : Prop :=
  ∀ n, P16499447132920641776.a n = (A115327 n : ℚ)

end A115327

/-! ## A115327.P13961619092681018016

`3*(n-1)*a(n-2)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A115327.P13961619092681018016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  3 * (((n : ℤ) - 1) * a (n - 2)) + a (n - 1)

end

end A115327.P13961619092681018016

namespace A115327

/-- `3*(n-1)*a(n-2)+a(n-1)` -/
def P13961619092681018016.Spec : Prop :=
  ∀ n, P13961619092681018016.a n = A115327 n

end A115327

/-! ## A115327.P1154478995044714363

`a(n-1)-3*(a(n-2)-n*a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A115327.P1154478995044714363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - 3 * (a (n - 2) - (n : ℤ) * a (n - 2))

end

end A115327.P1154478995044714363

namespace A115327

/-- `a(n-1)-3*(a(n-2)-n*a(n-2))` -/
def P1154478995044714363.Spec : Prop :=
  ∀ n, P1154478995044714363.a n = A115327 n

end A115327

/-! ## A115327.P7141156286464561797

`∑{#}[n, (-1)^(n-#)*C(n, #)*A202830(#)]`
-/

namespace A115327.P7141156286464561797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A202830 k : ℚ)

end

end A115327.P7141156286464561797

namespace A115327

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A202830(#)]` -/
def P7141156286464561797.Spec : Prop :=
  ∀ n, P7141156286464561797.a n = (A115327 n : ℚ)

end A115327

/-! ## A115327.P11461571375515644057

`sqrt(A115328(n))`
-/

namespace A115327.P11461571375515644057
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A115328 n : ℝ)

end

end A115327.P11461571375515644057

namespace A115327

/-- `sqrt(A115328(n))` -/
def P11461571375515644057.Spec : Prop :=
  ∀ n, P11461571375515644057.a n = (A115327 n : ℝ)

end A115327

/-! ## A115327.P14458932016832478310

`root(A115328(n), A036453(n+1))`
-/

namespace A115327.P14458932016832478310
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A115328 n : ℝ) ^ (1 / (A036453 (n + 1) : ℝ))

end

end A115327.P14458932016832478310

namespace A115327

/-- `root(A115328(n), A036453(n+1))` -/
def P14458932016832478310.Spec : Prop :=
  ∀ n, P14458932016832478310.a n = (A115327 n : ℝ)

end A115327

/-!
# A115328: E.g.f: exp(x/(1-3*x))/sqrt(1-9*x^2).

The programs for A115328, there is no canonical definition to state claims against.
-/

/-! ## A115328.P4451188250890568362

`A115327(n)²`
-/

namespace A115328.P4451188250890568362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115327 n ^ 2

end

end A115328.P4451188250890568362

/-! ## A115328.P10016311970667214622

`∑{#}[n, (-1)^(n-#)*C(n, #)*A202830(#)]²`
-/

namespace A115328.P10016311970667214622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A202830 k : ℚ)) ^ 2

end

end A115328.P10016311970667214622

/-! ## A115328.P10071922513157896179

`A115327(n)^A036453(n+1)`
-/

namespace A115328.P10071922513157896179
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115327 n : ℚ) ^ (A036453 (n + 1) : ℤ)

end

end A115328.P10071922513157896179

/-! ## A115328.P10388938552707827195

`A115327(A000007(n)+n)^2`
-/

namespace A115328.P10388938552707827195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115327 (A000007 n + (n : ℤ)).toNat ^ 2

end

end A115328.P10388938552707827195

/-! ## A115328.P7448089249596372644

`A115327(n)^(1-A057428(n))`
-/

namespace A115328.P7448089249596372644
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115327 n : ℚ) ^ (1 - A057428 n : ℤ)

end

end A115328.P7448089249596372644

/-! ## A115328.P9068675282409600529

`A115327(n)^gcd(2, A000085(n))`
-/

namespace A115328.P9068675282409600529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115327 n ^ Int.gcd 2 (A000085 n)

end

end A115328.P9068675282409600529

/-! ## A115328.P2783847238592602652

`A115327(n)*A115327(A028310(n))`
-/

namespace A115328.P2783847238592602652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115327 n * A115327 (A028310 n).toNat

end

end A115328.P2783847238592602652

/-! ## A115328.P15776592948922530265

`A115327(n)^A006530(A001316(n))`
-/

namespace A115328.P15776592948922530265
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115327 n : ℚ) ^ (A006530 (A001316 n).toNat : ℤ)

end

end A115328.P15776592948922530265

/-! ## A115328.P1357422389611760259

`A115327(n)^A020639(A315904(n))`
-/

namespace A115328.P1357422389611760259
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115327 n : ℚ) ^ (A020639 (A315904 n).toNat : ℤ)

end

end A115328.P1357422389611760259

/-!
# A115329: Expansion of e.g.f.: exp(x + 2*x^2).

The programs for A115329, the canonical program `A115329.P12711396081088312167` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115329 has offset 0).

The definition of A115329 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A115329.P12711396081088312167

`a(n-1)+4*(n-1)*a(n-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115329

/-- `a(n-1)+4*(n-1)*a(n-2)` -/
def P12711396081088312167.Spec : Prop :=
  ∀ n, P12711396081088312167.a n = A115329 n

theorem P12711396081088312167.correct : P12711396081088312167.Spec := by
  intro n
  simp only [A115329]

end A115329

/-! ## A115329.P1201364342617291374

`∑{#}[floor(n/2), C(n-#, #)*2^#*n!/(n-#)!]`
-/

namespace A115329.P1201364342617291374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k * 2 ^ k * Nat.factorial n : ℚ) / (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℚ)

end

end A115329.P1201364342617291374

namespace A115329

/-- `∑{#}[floor(n/2), C(n-#, #)*2^#*n!/(n-#)!]` -/
def P1201364342617291374.Spec : Prop :=
  ∀ n, P1201364342617291374.a n = (A115329 n : ℚ)

end A115329

/-! ## A115329.P16815267051129652939

`4*(n-1)*a(n-2)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A115329.P16815267051129652939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  4 * (((n : ℤ) - 1) * a (n - 2)) + a (n - 1)

end

end A115329.P16815267051129652939

namespace A115329

/-- `4*(n-1)*a(n-2)+a(n-1)` -/
def P16815267051129652939.Spec : Prop :=
  ∀ n, P16815267051129652939.a n = A115329 n

end A115329

/-! ## A115329.P3678143819648889691

`a(n-1)-4*(a(n-2)-n*a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A115329.P3678143819648889691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - 4 * (a (n - 2) - (n : ℤ) * a (n - 2))

end

end A115329.P3678143819648889691

namespace A115329

/-- `a(n-1)-4*(a(n-2)-n*a(n-2))` -/
def P3678143819648889691.Spec : Prop :=
  ∀ n, P3678143819648889691.a n = A115329 n

end A115329

/-! ## A115329.P3159872994791557834

`∑{#}[n, (-1)^(n-#)*C(n, #)*A193778(#)]`
-/

namespace A115329.P3159872994791557834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A193778 k : ℚ)

end

end A115329.P3159872994791557834

namespace A115329

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A193778(#)]` -/
def P3159872994791557834.Spec : Prop :=
  ∀ n, P3159872994791557834.a n = (A115329 n : ℚ)

end A115329

/-! ## A115329.P16778965756582452955

`A293718(∑[n+2]-1)`
-/

namespace A115329.P16778965756582452955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293718 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A115329.P16778965756582452955

namespace A115329

/-- `A293718(∑[n+2]-1)` -/
def P16778965756582452955.Spec : Prop :=
  ∀ n, P16778965756582452955.a n = A115329 n

end A115329

/-! ## A115329.P12625546019659156288

`sqrt(A115330(n))`
-/

namespace A115329.P12625546019659156288
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A115330 n : ℝ)

end

end A115329.P12625546019659156288

namespace A115329

/-- `sqrt(A115330(n))` -/
def P12625546019659156288.Spec : Prop :=
  ∀ n, P12625546019659156288.a n = (A115329 n : ℝ)

end A115329

/-!
# A115330: E.g.f: exp(x/(1-4*x))/sqrt(1-16*x^2).

The programs for A115330, there is no canonical definition to state claims against.
-/

/-! ## A115330.P791419848384101443

`A115329(n)²`
-/

namespace A115330.P791419848384101443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115329 n ^ 2

end

end A115330.P791419848384101443

/-! ## A115330.P6135919975534297753

`A293718(∑[2+n]-1)²`
-/

namespace A115330.P6135919975534297753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293718 (∑ j ∈ Finset.range (n + 1), f1 j - 1) ^ 2

end

end A115330.P6135919975534297753

/-! ## A115330.P8737696824002163102

`A115329(n)^sqrt(A123932(n))`
-/

namespace A115330.P8737696824002163102
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A115329 n : ℝ) ^ (Real.sqrt (A123932 n : ℝ))

end

end A115330.P8737696824002163102

/-! ## A115330.P9271819625226890624

`A115329(A023444(n+2))^2`
-/

namespace A115330.P9271819625226890624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115329 (A023444 (n + 2)).toNat ^ 2

end

end A115330.P9271819625226890624

/-! ## A115330.P1340936460198331353

`A115329(n)*A115329(A028310(n))`
-/

namespace A115330.P1340936460198331353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115329 n * A115329 (A028310 n).toNat

end

end A115330.P1340936460198331353

/-! ## A115330.P6185795084665240438

`A115329(A023444(n+2))*A115329(n)`
-/

namespace A115330.P6185795084665240438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115329 (A023444 (n + 2)).toNat * A115329 n

end

end A115330.P6185795084665240438

/-! ## A115330.P17082128107233480860

`A115329(n)^A020639(A001223(n+1))`
-/

namespace A115330.P17082128107233480860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115329 n : ℚ) ^ (A020639 (A001223 (n + 1)).toNat : ℤ)

end

end A115330.P17082128107233480860

/-! ## A115330.P13163554587233197323

`A115329(n)^A020639(A008864(n+1))`
-/

namespace A115330.P13163554587233197323
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115329 n : ℚ) ^ (A020639 (A008864 (n + 1)).toNat : ℤ)

end

end A115330.P13163554587233197323

/-!
# A115331: Expansion of e.g.f. exp(x+5/2*x^2).

The programs for A115331, the canonical program `A115331.P11250424989339857443` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115331 has offset 0).

The definition of A115331 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A115331.P11250424989339857443

`a(n-1)+5*(n-1)*a(n-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115331

/-- `a(n-1)+5*(n-1)*a(n-2)` -/
def P11250424989339857443.Spec : Prop :=
  ∀ n, P11250424989339857443.a n = A115331 n

theorem P11250424989339857443.correct : P11250424989339857443.Spec := by
  intro n
  simp only [A115331]

end A115331

/-! ## A115331.P14774855152018737434

`n!*∑{#}[floor(n/2), 5^#/(2^#*#!*(n-2*#)!)]`
-/

namespace A115331.P14774855152018737434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1).toNat, (5 ^ k : ℚ) / (2 ^ k * Nat.factorial k * Nat.factorial ((n : ℤ) - (2 * k : ℤ)).toNat : ℚ))

end

end A115331.P14774855152018737434

namespace A115331

/-- `n!*∑{#}[floor(n/2), 5^#/(2^#*#!*(n-2*#)!)]` -/
def P14774855152018737434.Spec : Prop :=
  ∀ n, P14774855152018737434.a n = (A115331 n : ℚ)

end A115331

/-! ## A115331.P4226659674952219954

`sqrt(A115332(n))`
-/

namespace A115331.P4226659674952219954
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A115332 n : ℝ)

end

end A115331.P4226659674952219954

namespace A115331

/-- `sqrt(A115332(n))` -/
def P4226659674952219954.Spec : Prop :=
  ∀ n, P4226659674952219954.a n = (A115331 n : ℝ)

end A115331

/-! ## A115331.P3191351854540451646

`root(A115332(n), A036453(n+1))`
-/

namespace A115331.P3191351854540451646
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A115332 n : ℝ) ^ (1 / (A036453 (n + 1) : ℝ))

end

end A115331.P3191351854540451646

namespace A115331

/-- `root(A115332(n), A036453(n+1))` -/
def P3191351854540451646.Spec : Prop :=
  ∀ n, P3191351854540451646.a n = (A115331 n : ℝ)

end A115331

/-! ## A115331.P15786257073444029901

`root(A115332(n), A034444(A034444(n+1)))`
-/

namespace A115331.P15786257073444029901
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A115332 n : ℝ) ^ (1 / (A034444 (A034444 (n + 1)).toNat : ℝ))

end

end A115331.P15786257073444029901

namespace A115331

/-- `root(A115332(n), A034444(A034444(n+1)))` -/
def P15786257073444029901.Spec : Prop :=
  ∀ n, P15786257073444029901.a n = (A115331 n : ℝ)

end A115331

/-!
# A115332: E.g.f: exp(x/(1-5*x))/sqrt(1-25*x^2).

The programs for A115332, there is no canonical definition to state claims against.
-/

/-! ## A115332.P17847562329312894234

`A115331(n)²`
-/

namespace A115332.P17847562329312894234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115331 n ^ 2

end

end A115332.P17847562329312894234

/-! ## A115332.P2726030756667593756

`A115331(n)^(1-A057428(n))`
-/

namespace A115332.P2726030756667593756
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115331 n : ℚ) ^ (1 - A057428 n : ℤ)

end

end A115332.P2726030756667593756

/-! ## A115332.P9658457176867364409

`A115331(n)^gcd(2, A000085(n))`
-/

namespace A115332.P9658457176867364409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115331 n ^ Int.gcd 2 (A000085 n)

end

end A115332.P9658457176867364409

/-! ## A115332.P6859987249048227827

`A115331(n)^gcd(6, A115327(n))`
-/

namespace A115332.P6859987249048227827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115331 n ^ Int.gcd 6 (A115327 n)

end

end A115332.P6859987249048227827

/-! ## A115332.P9626029857192289534

`A115331(n)^(2%A000040(n+1))`
-/

namespace A115332.P9626029857192289534
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115331 n : ℚ) ^ (Int.tmod 2 (A000040 (n + 1)) : ℤ)

end

end A115332.P9626029857192289534

/-! ## A115332.P10115879699747385345

`A115331(n)^A020639(A315904(n))`
-/

namespace A115332.P10115879699747385345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115331 n : ℚ) ^ (A020639 (A315904 n).toNat : ℤ)

end

end A115332.P10115879699747385345

/-! ## A115332.P4478700504415649811

`A115331(n)^A020639(A001043(n+1))`
-/

namespace A115332.P4478700504415649811
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115331 n : ℚ) ^ (A020639 (A001043 (n + 1)).toNat : ℤ)

end

end A115332.P4478700504415649811

/-! ## A115332.P5418642995302585599

`A115331(n)^A034444(A006530(n+1))`
-/

namespace A115332.P5418642995302585599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115331 n : ℚ) ^ (A034444 (A006530 (n + 1)).toNat : ℤ)

end

end A115332.P5418642995302585599

/-!
# A115333: Sum of primes that do not divide n and are less than the largest prime dividing n.

The programs for A115333, there is no canonical definition to state claims against.
-/

/-! ## A115333.P15511913869844028463

`A074036(A103517(n))-∑{p}[n+1, #]`
-/

namespace A115333.P15511913869844028463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074036 (A103517 n).toNat - ((∑ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ)

end

end A115333.P15511913869844028463

/-! ## A115333.P3090302766020552738

`A007504(A061395(n+1))-∑{p}[n+1, #]`
-/

namespace A115333.P3090302766020552738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A061395 (n + 1)).toNat - ((∑ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ)

end

end A115333.P3090302766020552738

/-! ## A115333.P16163171013015715408

`A074036(A103517(n))-A008472(n+1)`
-/

namespace A115333.P16163171013015715408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074036 (A103517 n).toNat - A008472 (n + 1)

end

end A115333.P16163171013015715408

/-! ## A115333.P10624898167645311980

`A034387(A006530(n+1))-A008472(n+1)`
-/

namespace A115333.P10624898167645311980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (A006530 (n + 1)).toNat - A008472 (n + 1)

end

end A115333.P10624898167645311980

/-! ## A115333.P9935850522598613800

`A007504(A061395(n+1))-A008472(n+1)`
-/

namespace A115333.P9935850522598613800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A061395 (n + 1)).toNat - A008472 (n + 1)

end

end A115333.P9935850522598613800

/-! ## A115333.P2758398766985643473

`A074036(A002618(n+1))-A008472(n+1)`
-/

namespace A115333.P2758398766985643473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074036 (A002618 (n + 1)).toNat - A008472 (n + 1)

end

end A115333.P2758398766985643473

/-! ## A115333.P12746188033509751999

`A066911(A117366(n+1))-A008472(n+1)`
-/

namespace A115333.P12746188033509751999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066911 (A117366 (n + 1)).toNat - A008472 (n + 1)

end

end A115333.P12746188033509751999

/-! ## A115333.P6795460941485130997

`A349555(A117366(n+1))-A074372(n+1)`
-/

namespace A115333.P6795460941485130997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349555 (A117366 (n + 1)).toNat - A074372 (n + 1)

end

end A115333.P6795460941485130997

/-! ## A115333.P12426525748885099130

`A007504(A061395(n+1))-A097974((n+1)²)`
-/

namespace A115333.P12426525748885099130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A061395 (n + 1)).toNat - A097974 ((n + 1) ^ 2)

end

end A115333.P12426525748885099130

/-! ## A115333.P11657499590650172970

`A007504(A061395(n+1))-A001414(A007947(n+1))`
-/

namespace A115333.P11657499590650172970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A061395 (n + 1)).toNat - A001414 (A007947 (n + 1)).toNat

end

end A115333.P11657499590650172970

/-!
# A115334: Numbers d > 0 such that 3+2d and 3+4d are primes.

The programs for A115334, the canonical program `A115334.P13327990193341221868` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115334 has offset 1).

The definition of A115334 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A206037, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A115334.P6197028703603090445

`A206037(n+1)/2`
-/

namespace A115334.P6197028703603090445
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A206037 (n + 1) : ℚ) / 2

end

end A115334.P6197028703603090445

namespace A115334

/-- `A206037(n+1)/2` -/
def P6197028703603090445.Spec : Prop :=
  ∀ n, P6197028703603090445.a n = (A115334 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6197028703603090445.correct : P6197028703603090445.Spec := by
  intro n
  simp only [A115334, Nat.add_sub_cancel, A115334.P6197028703603090445.a, A115334.P13327990193341221868.f2, A115334.P13327990193341221868.f1, A115334.P13327990193341221868.a, A004526, A004526.P10084182425416171735.a, A063908, A063908.P13011809969518579761.a, A206037, A206037.P3562682260624956117.a, A241817, A241817.P2330581795217627152.a, A092109, A092109.P990162177376563883.f1, A092109.P990162177376563883.a, A015819, A015819.P11809690103252451028.f1, A015819.P11809690103252451028.f2, A015819.P11809690103252451028.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A115334

/-! ## A115334.P908889789457031282

`(A063908(n+2)-3)/2`
-/

namespace A115334.P908889789457031282
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063908 (n + 2) - 3 : ℚ) / 2

end

end A115334.P908889789457031282

namespace A115334

/-- `(A063908(n+2)-3)/2` -/
def P908889789457031282.Spec : Prop :=
  ∀ n, P908889789457031282.a n = (A115334 (n + 1) : ℚ)

end A115334

/-! ## A115334.P3297784370654301123

`∑[Δ[A063908(1+n)]/2]`
-/

namespace A115334.P3297784370654301123
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063908 (1 + n)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115334.P3297784370654301123

namespace A115334

/-- `∑[Δ[A063908(1+n)]/2]` -/
def P3297784370654301123.Spec : Prop :=
  ∀ n, P3297784370654301123.a n = (A115334 (n + 1) : ℚ)

end A115334

/-! ## A115334.P14223486502913272125

`(A241817(n+2)+2)/4-2`
-/

namespace A115334.P14223486502913272125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A241817 (n + 2) + 2 : ℚ) / 4 - 2

end

end A115334.P14223486502913272125

namespace A115334

/-- `(A241817(n+2)+2)/4-2` -/
def P14223486502913272125.Spec : Prop :=
  ∀ n, P14223486502913272125.a n = (A115334 (n + 1) : ℚ)

end A115334

/-! ## A115334.P13327990193341221868

`∑[A004526(Δ[A063908(n+1)])]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A115334

/-- `∑[A004526(Δ[A063908(n+1)])]` -/
def P13327990193341221868.Spec : Prop :=
  ∀ n, P13327990193341221868.a n = A115334 (n + 1)

theorem P13327990193341221868.correct : P13327990193341221868.Spec := by
  intro n
  simp only [A115334, Nat.add_sub_cancel]

end A115334

/-! ## A115334.P1016612742326540483

`∩[A067076(n+2), A089986(n+2)+1]`
-/

namespace A115334.P1016612742326540483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067076 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089986 (n + 2) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A115334.P1016612742326540483

namespace A115334

/-- `∩[A067076(n+2), A089986(n+2)+1]` -/
def P1016612742326540483.Spec : Prop :=
  ∀ n, (P1016612742326540483.a n : ℤ) = A115334 (n + 1)

end A115334

/-! ## A115334.P617922621798014567

`∩[A067076(n+1), A380550(n+1)]`
-/

namespace A115334.P617922621798014567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380550 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A115334.P617922621798014567

namespace A115334

/-- `∩[A067076(n+1), A380550(n+1)]` -/
def P617922621798014567.Spec : Prop :=
  ∀ n, (P617922621798014567.a n : ℤ) = A115334 (n + 1)

end A115334

/-! ## A115334.P15963266396125111268

`A039732(eq[3, A039739(n+2)])`
-/

namespace A115334.P15963266396125111268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039739 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039732 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A115334.P15963266396125111268

namespace A115334

/-- `A039732(eq[3, A039739(n+2)])` -/
def P15963266396125111268.Spec : Prop :=
  ∀ n, P15963266396125111268.a n = A115334 (n + 1)

end A115334

/-! ## A115334.P10351560393669118738

`eq[A101264(2*n+1)*A101264(n+1), A005171(2*(n+1))]`
-/

namespace A115334.P10351560393669118738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 (2 * n + 1) * A101264 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A115334.P10351560393669118738

namespace A115334

/-- `eq[A101264(2*n+1)*A101264(n+1), A005171(2*(n+1))]` -/
def P10351560393669118738.Spec : Prop :=
  ∀ n, (P10351560393669118738.a n : ℤ) = A115334 (n + 1)

end A115334

/-! ## A115334.P15836498318981785436

`eq[2, A085063(2*n+1)]`
-/

namespace A115334.P15836498318981785436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085063 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A115334.P15836498318981785436

namespace A115334

/-- `eq[2, A085063(2*n+1)]` -/
def P15836498318981785436.Spec : Prop :=
  ∀ n, (P15836498318981785436.a n : ℤ) = A115334 (n + 1)

end A115334

/-! ## A115334.P9542236336783654099

`eq[2, A085063(n+1)]/2`
-/

namespace A115334.P9542236336783654099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085063 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2

end

end A115334.P9542236336783654099

namespace A115334

/-- `eq[2, A085063(n+1)]/2` -/
def P9542236336783654099.Spec : Prop :=
  ∀ n, P9542236336783654099.a n = (A115334 (n + 1) : ℚ)

end A115334

/-! ## A115334.P14237326935678798083

`(lt[A120223(n+3), 3]+2)/2`
-/

namespace A115334.P14237326935678798083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120223 (n + 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2 : ℚ) / 2

end

end A115334.P14237326935678798083

namespace A115334

/-- `(lt[A120223(n+3), 3]+2)/2` -/
def P14237326935678798083.Spec : Prop :=
  ∀ n, P14237326935678798083.a n = (A115334 (n + 1) : ℚ)

end A115334

/-! ## A115334.P10090960048025517824

`A001281(A206037(n+1))`
-/

namespace A115334.P10090960048025517824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A206037 (n + 1)).toNat

end

end A115334.P10090960048025517824

namespace A115334

/-- `A001281(A206037(n+1))` -/
def P10090960048025517824.Spec : Prop :=
  ∀ n, P10090960048025517824.a n = A115334 (n + 1)

end A115334

/-! ## A115334.P10516339779424221460

`A003165(A063908(n+2))`
-/

namespace A115334.P10516339779424221460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003165 (A063908 (n + 2)).toNat

end

end A115334.P10516339779424221460

namespace A115334

/-- `A003165(A063908(n+2))` -/
def P10516339779424221460.Spec : Prop :=
  ∀ n, P10516339779424221460.a n = A115334 (n + 1)

end A115334

/-! ## A115334.P4442270114315318164

`A047949(p?[A090670(n+2)])/2`
-/

namespace A115334.P4442270114315318164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090670 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047949 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat : ℚ) / 2

end

end A115334.P4442270114315318164

namespace A115334

/-- `A047949(p?[A090670(n+2)])/2` -/
def P4442270114315318164.Spec : Prop :=
  ∀ n, P4442270114315318164.a n = (A115334 (n + 1) : ℚ)

end A115334

/-! ## A115334.P7100263283575823136

`eq[A046067(n+1), A053193(n+1)]`
-/

namespace A115334.P7100263283575823136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046067 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053193 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A115334.P7100263283575823136

namespace A115334

/-- `eq[A046067(n+1), A053193(n+1)]` -/
def P7100263283575823136.Spec : Prop :=
  ∀ n, (P7100263283575823136.a n : ℤ) = A115334 (n + 1)

end A115334

/-! ## A115334.P809254204916053953

`eq[2, A067760(n)+A046067(n+1)]`
-/

namespace A115334.P809254204916053953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067760 n + A046067 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A115334.P809254204916053953

namespace A115334

/-- `eq[2, A067760(n)+A046067(n+1)]` -/
def P809254204916053953.Spec : Prop :=
  ∀ n, (P809254204916053953.a n : ℤ) = A115334 (n + 1)

end A115334

/-! ## A115334.P7653271045447275875

`eq[A040000(n), A120223(2*n+1)]`
-/

namespace A115334.P7653271045447275875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120223 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A115334.P7653271045447275875

namespace A115334

/-- `eq[A040000(n), A120223(2*n+1)]` -/
def P7653271045447275875.Spec : Prop :=
  ∀ n, (P7653271045447275875.a n : ℤ) = A115334 (n + 1)

end A115334

/-! ## A115334.P15116002670028426936

`eq[A040252(n), A120223(2*n+1)]`
-/

namespace A115334.P15116002670028426936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040252 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120223 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A115334.P15116002670028426936

namespace A115334

/-- `eq[A040252(n), A120223(2*n+1)]` -/
def P15116002670028426936.Spec : Prop :=
  ∀ n, (P15116002670028426936.a n : ℤ) = A115334 (n + 1)

end A115334

/-! ## A115334.P15090080102862111604

`A002265(A092109(n+2))`
-/

namespace A115334.P15090080102862111604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A092109 (n + 2)).toNat

end

end A115334.P15090080102862111604

namespace A115334

/-- `A002265(A092109(n+2))` -/
def P15090080102862111604.Spec : Prop :=
  ∀ n, P15090080102862111604.a n = A115334 (n + 1)

end A115334

/-!
# A115335: a(0) = 3, a(1) = 5, a(2) = 1, and a(n) = (2^(1 + n) - 11*(-1)^n)/3 for n > 2.

The programs for A115335, the canonical program `A115335.P5437146665019323809` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115335 has offset 0).

The definition of A115335 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A115335.P17107436838232482133

`ogf((3+2x-10x^2-2x^3-4x^4)/(1-x-2x^2))`
-/

namespace A115335.P17107436838232482133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 2, -10, -2, -4] [1, -1, -2] n

end

end A115335.P17107436838232482133

namespace A115335

/-- `ogf((3+2x-10x^2-2x^3-4x^4)/(1-x-2x^2))` -/
def P17107436838232482133.Spec : Prop :=
  ∀ n, P17107436838232482133.a n = A115335 n

/-- Found by the tactic `generating_function`. -/
theorem P17107436838232482133.correct : P17107436838232482133.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A115335, Nat.add_sub_cancel, A115335.P17107436838232482133.a, A115335.P5437146665019323809.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A115335

/-! ## A115335.P5437146665019323809

`a(n-1)+2*a(n-2)` with `a(0)=3, a(1)=5, a(2)=1, a(3)=9, a(4)=7`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115335

/-- `a(n-1)+2*a(n-2)` -/
def P5437146665019323809.Spec : Prop :=
  ∀ n, (P5437146665019323809.a n : ℤ) = A115335 n

theorem P5437146665019323809.correct : P5437146665019323809.Spec := by
  intro n
  simp only [A115335]

end A115335

/-! ## A115335.P11110639582428391240

`abs(∑[(-2)^n]-4)`
-/

namespace A115335.P11110639582428391240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j - 4|

end

end A115335.P11110639582428391240

namespace A115335

/-- `abs(∑[(-2)^n]-4)` -/
def P11110639582428391240.Spec : Prop :=
  ∀ n, P11110639582428391240.a n = A115335 n

end A115335

/-! ## A115335.P3876345675448633880

`2^n-a(n-1)` with `a(0)=3, a(1)=5, a(2)=1, a(3)=9`
-/

namespace A115335.P3876345675448633880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 5, 1, 9] fun n a =>
  (2 ^ n : ℤ) - a (n - 1)

end

end A115335.P3876345675448633880

namespace A115335

/-- `2^n-a(n-1)` -/
def P3876345675448633880.Spec : Prop :=
  ∀ n, P3876345675448633880.a n = A115335 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3876345675448633880.correct : P3876345675448633880.Spec := by
  sequence_tactic Tactics.keepers_merged [A115335] [A115335.P3876345675448633880.a, A115335.P5437146665019323809.a] []

end A115335

/-! ## A115335.P17398269209061501556

`lcm(2, A077925(n+1)+7)/2`
-/

namespace A115335.P17398269209061501556
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A077925 (n + 1) + 7) : ℚ) / 2

end

end A115335.P17398269209061501556

namespace A115335

/-- `lcm(2, A077925(n+1)+7)/2` -/
def P17398269209061501556.Spec : Prop :=
  ∀ n, P17398269209061501556.a n = (A115335 n : ℚ)

end A115335

/-!
# A115336: a(n) is the smallest number representable in exactly n ways as a sum of 2 palindromes (each of them >= 0).

The programs for A115336, there is no canonical definition to state claims against.
-/

/-! ## A115336.P4244251666425496852

`fo[A260254(n)-1]`
-/

namespace A115336.P4244251666425496852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260254 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A115336.P4244251666425496852

/-! ## A115336.P5555787637728464590

`A364836(n)+A010815(A364849(n+1))`
-/

namespace A115336.P5555787637728464590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364836 n + A010815 (A364849 (n + 1)).toNat

end

end A115336.P5555787637728464590

/-!
# A115337: a(n) is the smallest number representable in exactly n ways as a sum of 3 palindromes (each of them >= 0).

The programs for A115337, there is no canonical definition to state claims against.
-/

/-! ## A115337.P36257527200048624

`fo[A261132(n)-1]`
-/

namespace A115337.P36257527200048624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261132 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A115337.P36257527200048624

/-!
# A115338: a(n) = Fibonacci(floor(sqrt(n))).

The programs for A115338, the canonical program `A115338.P14150615070044975770` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115338 has offset 0).

The definition of A115338 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(floor(sqrt(n)))` (program `A115338.P14150615070044975770`, by `A115338.P14150615070044975770.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115338.P14150615070044975770

`A000045(floor(sqrt(n)))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A115338

/-- `A000045(floor(sqrt(n)))` -/
def P14150615070044975770.Spec : Prop :=
  ∀ n, P14150615070044975770.a n = A115338 n

theorem P14150615070044975770.correct : P14150615070044975770.Spec := by
  intro n
  simp only [A115338]

end A115338

/-! ## A115338.P7746382114914752712

`A212804(fp[n²])`
-/

namespace A115338.P7746382114914752712
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (SequenceMachineLib.nth (fun j => n < f1 j) 0)

end

end A115338.P7746382114914752712

namespace A115338

/-- `A212804(fp[n²])` -/
def P7746382114914752712.Spec : Prop :=
  ∀ n, P7746382114914752712.a n = A115338 n

end A115338

/-! ## A115338.P11001636366522388455

`abs(A236191(floor(sqrt(n))))`
-/

namespace A115338.P11001636366522388455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A236191 (Nat.sqrt n)|

end

end A115338.P11001636366522388455

namespace A115338

/-- `abs(A236191(floor(sqrt(n))))` -/
def P11001636366522388455.Spec : Prop :=
  ∀ n, P11001636366522388455.a n = A115338 n

end A115338

/-! ## A115338.P6746897003420433443

`sqrt(A007598(floor(sqrt(n))))`
-/

namespace A115338.P6746897003420433443
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A007598 (Nat.sqrt n) : ℝ)

end

end A115338.P6746897003420433443

namespace A115338

/-- `sqrt(A007598(floor(sqrt(n))))` -/
def P6746897003420433443.Spec : Prop :=
  ∀ n, P6746897003420433443.a n = (A115338 n : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6746897003420433443.correct : P6746897003420433443.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A115338] [A115338.P6746897003420433443.a, A115338.P14150615070044975770.a] [A000045, A000045.P11838749114346432762.a, A007598, A007598.P12226372241189459830.a]

end A115338

/-! ## A115338.P12658541480876904719

`A001611(floor(sqrt(n)))-1`
-/

namespace A115338.P12658541480876904719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (Nat.sqrt n) - 1

end

end A115338.P12658541480876904719

namespace A115338

/-- `A001611(floor(sqrt(n)))-1` -/
def P12658541480876904719.Spec : Prop :=
  ∀ n, P12658541480876904719.a n = A115338 n

/-- Found by the tactic `unfold_references`. -/
theorem P12658541480876904719.correct : P12658541480876904719.Spec := by
  intro n
  simp only [A115338, Nat.add_sub_cancel, A115338.P12658541480876904719.a, A115338.P14150615070044975770.a, A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A115338

/-! ## A115338.P7877210712278309245

`A157725(floor(sqrt(n)))-2`
-/

namespace A115338.P7877210712278309245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157725 (Nat.sqrt n) - 2

end

end A115338.P7877210712278309245

namespace A115338

/-- `A157725(floor(sqrt(n)))-2` -/
def P7877210712278309245.Spec : Prop :=
  ∀ n, P7877210712278309245.a n = A115338 n

/-- Found by the tactic `unfold_references`. -/
theorem P7877210712278309245.correct : P7877210712278309245.Spec := by
  intro n
  simp only [A115338, Nat.add_sub_cancel, A115338.P7877210712278309245.a, A115338.P14150615070044975770.a, A000045, A000045.P11838749114346432762.a, A157725, A157725.P13486500630838488650.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A115338

/-! ## A115338.P8970931611078971326

`A053602(2*floor(sqrt(n)))`
-/

namespace A115338.P8970931611078971326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (2 * Nat.sqrt n)

end

end A115338.P8970931611078971326

namespace A115338

/-- `A053602(2*floor(sqrt(n)))` -/
def P8970931611078971326.Spec : Prop :=
  ∀ n, P8970931611078971326.a n = A115338 n

end A115338

/-! ## A115338.P15448125123338056184

`A103609(floor(2*sqrt(n)))`
-/

namespace A115338.P15448125123338056184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 ⌊2 * Real.sqrt (n : ℝ)⌋.toNat

end

end A115338.P15448125123338056184

namespace A115338

/-- `A103609(floor(2*sqrt(n)))` -/
def P15448125123338056184.Spec : Prop :=
  ∀ n, P15448125123338056184.a n = A115338 n

end A115338

/-! ## A115338.P13901224753389031155

`A302126(2*floor(sqrt(n)))`
-/

namespace A115338.P13901224753389031155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302126 (2 * Nat.sqrt n)

end

end A115338.P13901224753389031155

namespace A115338

/-- `A302126(2*floor(sqrt(n)))` -/
def P13901224753389031155.Spec : Prop :=
  ∀ n, P13901224753389031155.a n = A115338 n

end A115338

/-! ## A115338.P3130916506984437365

`fp[fp[a(n-2)+a(n-1)]²]` with `a(0)=0, a(1)=1`
-/

namespace A115338.P3130916506984437365
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  f2 (n - 2) + f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0 ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A115338.P3130916506984437365

namespace A115338

/-- `fp[fp[a(n-2)+a(n-1)]²]` -/
def P3130916506984437365.Spec : Prop :=
  ∀ n, (P3130916506984437365.a n : ℤ) = A115338 n

end A115338

/-! ## A115338.P4531369821847266535

`fp[A108852(n)²]`
-/

namespace A115338.P4531369821847266535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108852 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A115338.P4531369821847266535

namespace A115338

/-- `fp[A108852(n)²]` -/
def P4531369821847266535.Spec : Prop :=
  ∀ n, (P4531369821847266535.a n : ℤ) = A115338 n

end A115338

/-! ## A115338.P3636720430555715431

`fp[A130234(n+1)²]`
-/

namespace A115338.P3636720430555715431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130234 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A115338.P3636720430555715431

namespace A115338

/-- `fp[A130234(n+1)²]` -/
def P3636720430555715431.Spec : Prop :=
  ∀ n, (P3636720430555715431.a n : ℤ) = A115338 n

end A115338

/-!
# A115339: a(2n-1)=F(n+1), a(2n)=L(n), where F(n) and L(n) are the Fibonacci and the Lucas sequences.

The programs for A115339, the canonical program `A115339.P4563225933081427391` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115339 has offset 1).

The definition of A115339 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A115339.P4563225933081427391

`ogf((1+x+x^2+2x^3)/(1-x^2-x^4))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115339

/-- `ogf((1+x+x^2+2x^3)/(1-x^2-x^4))` -/
def P4563225933081427391.Spec : Prop :=
  ∀ n, P4563225933081427391.a n = A115339 (n + 1)

theorem P4563225933081427391.correct : P4563225933081427391.Spec := by
  intro n
  simp only [A115339, Nat.add_sub_cancel]

end A115339

/-! ## A115339.P14712380598961409083

`a(n-2)+a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3`
-/

namespace A115339.P14712380598961409083
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 3] fun n a =>
  a (n - 2) + a (n - 4)

end

end A115339.P14712380598961409083

namespace A115339

/-- `a(n-2)+a(n-4)` -/
def P14712380598961409083.Spec : Prop :=
  ∀ n, (P14712380598961409083.a n : ℤ) = A115339 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14712380598961409083.correct : P14712380598961409083.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A115339, Nat.add_sub_cancel, A115339.P14712380598961409083.a, A115339.P4563225933081427391.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A115339

/-! ## A115339.P9470916214080658970

`∑[a(n-1)-a(n-2)/(-1)^n]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A115339.P9470916214080658970
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  f1 (n - 1) - f1 (n - 2) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115339.P9470916214080658970

namespace A115339

/-- `∑[a(n-1)-a(n-2)/(-1)^n]` -/
def P9470916214080658970.Spec : Prop :=
  ∀ n, P9470916214080658970.a n = (A115339 (n + 1) : ℚ)

end A115339

/-! ## A115339.P12996702923168420642

`A339572(n)+1`
-/

namespace A115339.P12996702923168420642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339572 n + 1

end

end A115339.P12996702923168420642

namespace A115339

/-- `A339572(n)+1` -/
def P12996702923168420642.Spec : Prop :=
  ∀ n, P12996702923168420642.a n = A115339 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P12996702923168420642.correct : P12996702923168420642.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A115339, Nat.add_sub_cancel, A115339.P12996702923168420642.a, A115339.P4563225933081427391.a, A339572, A339572.P9095743834080249652.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 1, 1, 2] [1, 0, -1, 0, -1] [1, -1, -1, 1, -1, 1] [1, -1, -2, 2, -1, 1, 2, -2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 0, 1, 1, -1] [1, -1, -1, 1, -1, 1] [1, 0, -1, 0, -1] [1, -1, -2, 2, -1, 1, 2, -2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A115339

/-! ## A115339.P9087735836085150060

`abs(Δ[Δ[A053602(n)]])`
-/

namespace A115339.P9087735836085150060
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A115339.P9087735836085150060

namespace A115339

/-- `abs(Δ[Δ[A053602(n)]])` -/
def P9087735836085150060.Spec : Prop :=
  ∀ n, P9087735836085150060.a n = A115339 (n + 1)

end A115339

/-! ## A115339.P10407425956642308123

`∑[abs(A051792(n+2))]`
-/

namespace A115339.P10407425956642308123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A051792 (n + 2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115339.P10407425956642308123

namespace A115339

/-- `∑[abs(A051792(n+2))]` -/
def P10407425956642308123.Spec : Prop :=
  ∀ n, P10407425956642308123.a n = A115339 (n + 1)

end A115339

/-! ## A115339.P9308120786112289077

`A103609(n+3)+A103609(n)`
-/

namespace A115339.P9308120786112289077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (n + 3) + A103609 n

end

end A115339.P9308120786112289077

namespace A115339

/-- `A103609(n+3)+A103609(n)` -/
def P9308120786112289077.Spec : Prop :=
  ∀ n, P9308120786112289077.a n = A115339 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9308120786112289077.correct : P9308120786112289077.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A115339] [A115339.P9308120786112289077.a, A115339.P4563225933081427391.a] [A103609, A103609.P15544429394990847361.a]

end A115339

/-! ## A115339.P2091740809829112435

`∑[A000045(abs(2-A028242(n+1)))]`
-/

namespace A115339.P2091740809829112435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 |2 - A028242 (n + 1)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115339.P2091740809829112435

namespace A115339

/-- `∑[A000045(abs(2-A028242(n+1)))]` -/
def P2091740809829112435.Spec : Prop :=
  ∀ n, P2091740809829112435.a n = A115339 (n + 1)

end A115339

/-! ## A115339.P16393491575996997518

`∑[A000045(abs(1-(n-A028242(n))))]`
-/

namespace A115339.P16393491575996997518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 |1 - ((n : ℤ) - A028242 n)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115339.P16393491575996997518

namespace A115339

/-- `∑[A000045(abs(1-(n-A028242(n))))]` -/
def P16393491575996997518.Spec : Prop :=
  ∀ n, P16393491575996997518.a n = A115339 (n + 1)

end A115339

/-! ## A115339.P2296483484116007808

`A053602(n)+A000045(round(xor(1, n)/2))`
-/

namespace A115339.P2296483484116007808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 n + A000045 (SequenceMachineLib.roundAway ((Nat.xor 1 n : ℚ) / 2)).toNat

end

end A115339.P2296483484116007808

namespace A115339

/-- `A053602(n)+A000045(round(xor(1, n)/2))` -/
def P2296483484116007808.Spec : Prop :=
  ∀ n, P2296483484116007808.a n = A115339 (n + 1)

end A115339

/-! ## A115339.P17208816172601000692

`A272912(n+2)+abs(Δ[A272912(n+2)])`
-/

namespace A115339.P17208816172601000692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272912 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272912 (n + 2) + |f1 (n + 1) - f1 n|

end

end A115339.P17208816172601000692

namespace A115339

/-- `A272912(n+2)+abs(Δ[A272912(n+2)])` -/
def P17208816172601000692.Spec : Prop :=
  ∀ n, P17208816172601000692.a n = A115339 (n + 1)

end A115339

/-! ## A115339.P16313935547187267877

`A053602(n)+A000045(A028242(n))`
-/

namespace A115339.P16313935547187267877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 n + A000045 (A028242 n).toNat

end

end A115339.P16313935547187267877

namespace A115339

/-- `A053602(n)+A000045(A028242(n))` -/
def P16313935547187267877.Spec : Prop :=
  ∀ n, P16313935547187267877.a n = A115339 (n + 1)

end A115339

/-! ## A115339.P3001393851620604637

`A053602(2*A028242(n))+A053602(n)`
-/

namespace A115339.P3001393851620604637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (2 * A028242 n).toNat + A053602 n

end

end A115339.P3001393851620604637

namespace A115339

/-- `A053602(2*A028242(n))+A053602(n)` -/
def P3001393851620604637.Spec : Prop :=
  ∀ n, P3001393851620604637.a n = A115339 (n + 1)

end A115339

/-! ## A115339.P5120590528900537872

`A000045(A110657(2*n+1))+A000045(A110657(2*n))`
-/

namespace A115339.P5120590528900537872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A110657 (2 * n + 1)).toNat + A000045 (A110657 (2 * n)).toNat

end

end A115339.P5120590528900537872

namespace A115339

/-- `A000045(A110657(2*n+1))+A000045(A110657(2*n))` -/
def P5120590528900537872.Spec : Prop :=
  ∀ n, P5120590528900537872.a n = A115339 (n + 1)

end A115339

/-! ## A115339.P16083253231305591046

`A000045(A110659(2*(n+1)))+A000045(A110659(2*n))`
-/

namespace A115339.P16083253231305591046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A110659 (2 * (n + 1))).toNat + A000045 (A110659 (2 * n)).toNat

end

end A115339.P16083253231305591046

namespace A115339

/-- `A000045(A110659(2*(n+1)))+A000045(A110659(2*n))` -/
def P16083253231305591046.Spec : Prop :=
  ∀ n, P16083253231305591046.a n = A115339 (n + 1)

end A115339

/-! ## A115339.P3211790691430238639

`A123231(n+2)+A053602(n)-A053602(n+1)`
-/

namespace A115339.P3211790691430238639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123231 (n + 2) + (A053602 n - A053602 (n + 1))

end

end A115339.P3211790691430238639

namespace A115339

/-- `A123231(n+2)+A053602(n)-A053602(n+1)` -/
def P3211790691430238639.Spec : Prop :=
  ∀ n, P3211790691430238639.a n = A115339 (n + 1)

end A115339

/-! ## A115339.P8626610768312342244

`A096748(n+3)-A096748(n)`
-/

namespace A115339.P8626610768312342244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096748 (n + 3) - A096748 n

end

end A115339.P8626610768312342244

namespace A115339

/-- `A096748(n+3)-A096748(n)` -/
def P8626610768312342244.Spec : Prop :=
  ∀ n, P8626610768312342244.a n = A115339 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8626610768312342244.correct : P8626610768312342244.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A115339, Nat.add_sub_cancel, A115339.P8626610768312342244.a, A115339.P4563225933081427391.a, A096748, A096748.P15167232399693333404.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1, 1, 2] [1, 0, -1, 0, -1] [1] [1, 0, -1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 2, 1] [1, 0, -1, 0, -1] [1] [1, 0, -1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 1] [1, 0, -1, 0, -1] [1] [1, 0, -1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A115339

/-! ## A115339.P8165085763371653611

`A053602(n)+A380696(n+1)/A272912(n+1)`
-/

namespace A115339.P8165085763371653611
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053602 n : ℚ) + (A380696 (n + 1) : ℚ) / (A272912 (n + 1) : ℚ)

end

end A115339.P8165085763371653611

namespace A115339

/-- `A053602(n)+A380696(n+1)/A272912(n+1)` -/
def P8165085763371653611.Spec : Prop :=
  ∀ n, P8165085763371653611.a n = (A115339 (n + 1) : ℚ)

end A115339

/-! ## A115339.P6367645752347332944

`A236144(n+1)/a(n-1)` with `a(0)=1`
-/

namespace A115339.P6367645752347332944
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A236144 (n + 1) : ℚ) / a (n - 1)

end

end A115339.P6367645752347332944

namespace A115339

/-- `A236144(n+1)/a(n-1)` -/
def P6367645752347332944.Spec : Prop :=
  ∀ n, P6367645752347332944.a n = (A115339 (n + 1) : ℚ)

end A115339

/-! ## A115339.P11455984070033614413

`A181974(A134519(n+1))`
-/

namespace A115339.P11455984070033614413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181974 (A134519 (n + 1)).toNat

end

end A115339.P11455984070033614413

namespace A115339

/-- `A181974(A134519(n+1))` -/
def P11455984070033614413.Spec : Prop :=
  ∀ n, P11455984070033614413.a n = A115339 (n + 1)

end A115339

/-!
# A115340: Number of dual Hamiltonian cubic polyhedra or planar 3-connected Yutsis graphs on 2n nodes.

The programs for A115340, there is no canonical definition to state claims against.
-/

/-! ## A115340.P15158955235325149326

`A000109(n+4)-A007030(n+4)`
-/

namespace A115340.P15158955235325149326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000109 (n + 4) - A007030 (n + 4)

end

end A115340.P15158955235325149326

/-! ## A115340.P5915435670336044651

`A000109(n+4)-A185284(A004148(n))`
-/

namespace A115340.P5915435670336044651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000109 (n + 4) - A185284 (A004148 n).toNat

end

end A115340.P5915435670336044651

/-! ## A115340.P3302808553442263308

`A000109(n+4)-A185284(A266074(n))`
-/

namespace A115340.P3302808553442263308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000109 (n + 4) - A185284 (A266074 n).toNat

end

end A115340.P3302808553442263308

/-! ## A115340.P9665521930861243232

`A000109(n+4)-A395229(A395232(n))`
-/

namespace A115340.P9665521930861243232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000109 (n + 4) - A395229 (A395232 n).toNat

end

end A115340.P9665521930861243232

/-!
# A115341: a(n) = abs(A154879(n+1)).

The programs for A115341, the canonical program `A115341.P2434713797659895741` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115341 has offset 0).

The definition of A115341 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A115341.P16494251975251109386

`ogf((2+2x-8x^2)/(1-x-2x^2))`
-/

namespace A115341.P16494251975251109386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2, -8] [1, -1, -2] n

end

end A115341.P16494251975251109386

namespace A115341

/-- `ogf((2+2x-8x^2)/(1-x-2x^2))` -/
def P16494251975251109386.Spec : Prop :=
  ∀ n, P16494251975251109386.a n = A115341 n

end A115341

/-! ## A115341.P2769395813266228153

`a(n-1)+2*a(n-2)` with `a(0)=2, a(1)=4, a(2)=0`
-/

namespace A115341.P2769395813266228153
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4, 0] fun n a =>
  a (n - 1) + 2 * a (n - 2)

end

end A115341.P2769395813266228153

namespace A115341

/-- `a(n-1)+2*a(n-2)` -/
def P2769395813266228153.Spec : Prop :=
  ∀ n, (P2769395813266228153.a n : ℤ) = A115341 n

end A115341

/-! ## A115341.P2434713797659895741

`abs(A154879(n+1))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A115341

/-- `abs(A154879(n+1))` -/
def P2434713797659895741.Spec : Prop :=
  ∀ n, P2434713797659895741.a n = A115341 n

theorem P2434713797659895741.correct : P2434713797659895741.Spec := by
  intro n
  simp only [A115341]

end A115341

/-! ## A115341.P16435510935600461116

`2*abs(A084247(n))`
-/

namespace A115341.P16435510935600461116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * |A084247 n|

end

end A115341.P16435510935600461116

namespace A115341

/-- `2*abs(A084247(n))` -/
def P16435510935600461116.Spec : Prop :=
  ∀ n, P16435510935600461116.a n = A115341 n

end A115341

/-! ## A115341.P14191512804680296483

`abs(∑[(-2)^n]-3)`
-/

namespace A115341.P14191512804680296483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j - 3|

end

end A115341.P14191512804680296483

namespace A115341

/-- `abs(∑[(-2)^n]-3)` -/
def P14191512804680296483.Spec : Prop :=
  ∀ n, P14191512804680296483.a n = A115341 n

end A115341

/-! ## A115341.P8259344371292810471

`2^n-a(n-1)` with `a(0)=2, a(1)=4`
-/

namespace A115341.P8259344371292810471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  (2 ^ n : ℤ) - a (n - 1)

end

end A115341.P8259344371292810471

namespace A115341

/-- `2^n-a(n-1)` -/
def P8259344371292810471.Spec : Prop :=
  ∀ n, P8259344371292810471.a n = A115341 n

end A115341

/-! ## A115341.P9627012431714237125

`a(n-2)+a(n-1)+a(n-2)` with `a(0)=2, a(1)=4, a(2)=0`
-/

namespace A115341.P9627012431714237125
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4, 0] fun n a =>
  a (n - 2) + (a (n - 1) + a (n - 2))

end

end A115341.P9627012431714237125

namespace A115341

/-- `a(n-2)+a(n-1)+a(n-2)` -/
def P9627012431714237125.Spec : Prop :=
  ∀ n, (P9627012431714237125.a n : ℤ) = A115341 n

end A115341

/-! ## A115341.P15649914559191439542

`3*a(n-2)-(a(n-2)-a(n-1))` with `a(0)=2, a(1)=4, a(2)=0`
-/

namespace A115341.P15649914559191439542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 0] fun n a =>
  3 * a (n - 2) - (a (n - 2) - a (n - 1))

end

end A115341.P15649914559191439542

namespace A115341

/-- `3*a(n-2)-(a(n-2)-a(n-1))` -/
def P15649914559191439542.Spec : Prop :=
  ∀ n, P15649914559191439542.a n = A115341 n

end A115341

/-! ## A115341.P6083376770878821658

`lcm(2, A140966(n+1)+1)`
-/

namespace A115341.P6083376770878821658
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A140966 (n + 1) + 1)

end

end A115341.P6083376770878821658

namespace A115341

/-- `lcm(2, A140966(n+1)+1)` -/
def P6083376770878821658.Spec : Prop :=
  ∀ n, (P6083376770878821658.a n : ℤ) = A115341 n

end A115341

/-! ## A115341.P2906641842296336043

`A154570(n)+A084214(n)`
-/

namespace A115341.P2906641842296336043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154570 n + A084214 n

end

end A115341.P2906641842296336043

namespace A115341

/-- `A154570(n)+A084214(n)` -/
def P2906641842296336043.Spec : Prop :=
  ∀ n, P2906641842296336043.a n = A115341 n

end A115341

/-! ## A115341.P804902887481451870

`2*(A165326(n)+A001045(n))`
-/

namespace A115341.P804902887481451870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A165326 n + A001045 n)

end

end A115341.P804902887481451870

namespace A115341

/-- `2*(A165326(n)+A001045(n))` -/
def P804902887481451870.Spec : Prop :=
  ∀ n, P804902887481451870.a n = A115341 n

end A115341

/-! ## A115341.P4523065296975334321

`A033999(n+1)+xor(2, A001045(n+1))`
-/

namespace A115341.P4523065296975334321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (n + 1) + Int.xor 2 (A001045 (n + 1))

end

end A115341.P4523065296975334321

namespace A115341

/-- `A033999(n+1)+xor(2, A001045(n+1))` -/
def P4523065296975334321.Spec : Prop :=
  ∀ n, P4523065296975334321.a n = A115341 n

end A115341

/-! ## A115341.P8258398095140606633

`A001045(n+1)+A115634(n)-A115634(n+1)`
-/

namespace A115341.P8258398095140606633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 1) + (A115634 n - A115634 (n + 1))

end

end A115341.P8258398095140606633

namespace A115341

/-- `A001045(n+1)+A115634(n)-A115634(n+1)` -/
def P8258398095140606633.Spec : Prop :=
  ∀ n, P8258398095140606633.a n = A115341 n

end A115341

/-! ## A115341.P16418983363905630242

`lcm(2, Δ[A097073(n)])`
-/

namespace A115341.P16418983363905630242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097073 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (f1 (n + 1) - f1 n)

end

end A115341.P16418983363905630242

namespace A115341

/-- `lcm(2, Δ[A097073(n)])` -/
def P16418983363905630242.Spec : Prop :=
  ∀ n, (P16418983363905630242.a n : ℤ) = A115341 n

end A115341

/-! ## A115341.P10906210153779757482

`2*(A283642(n)-A166977(n))`
-/

namespace A115341.P10906210153779757482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A283642 n - A166977 n)

end

end A115341.P10906210153779757482

namespace A115341

/-- `2*(A283642(n)-A166977(n))` -/
def P10906210153779757482.Spec : Prop :=
  ∀ n, P10906210153779757482.a n = A115341 n

end A115341

/-! ## A115341.P3343959255990636182

`xor(2, A051049(n+1))-A000975(n+1)`
-/

namespace A115341.P3343959255990636182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A051049 (n + 1)) - A000975 (n + 1)

end

end A115341.P3343959255990636182

namespace A115341

/-- `xor(2, A051049(n+1))-A000975(n+1)` -/
def P3343959255990636182.Spec : Prop :=
  ∀ n, P3343959255990636182.a n = A115341 n

end A115341

/-! ## A115341.P18149982899712292139

`Δ[Δ[abs(2*A167193(n))]]`
-/

namespace A115341.P18149982899712292139
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 * A167193 n|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A115341.P18149982899712292139

namespace A115341

/-- `Δ[Δ[abs(2*A167193(n))]]` -/
def P18149982899712292139.Spec : Prop :=
  ∀ n, P18149982899712292139.a n = A115341 n

end A115341

/-! ## A115341.P4223484323087986916

`A283642(n+1)-xor(2, A062510(n+1))`
-/

namespace A115341.P4223484323087986916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283642 (n + 1) - Int.xor 2 (A062510 (n + 1))

end

end A115341.P4223484323087986916

namespace A115341

/-- `A283642(n+1)-xor(2, A062510(n+1))` -/
def P4223484323087986916.Spec : Prop :=
  ∀ n, P4223484323087986916.a n = A115341 n

end A115341

/-!
# A115342: a(n) = 1 + (n-6)*2^(n-1).

The programs for A115342, the canonical program `A115342.P8427911887060931611` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115342 has offset 6).

The definition of A115342 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1+n*2^(n+5)` (program `A115342.P8427911887060931611`, by `A115342.P8427911887060931611.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115342.P8427911887060931611

`1+n*2^(n+5)`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115342

/-- `1+n*2^(n+5)` -/
def P8427911887060931611.Spec : Prop :=
  ∀ n, (P8427911887060931611.a n : ℤ) = A115342 (n + 6)

theorem P8427911887060931611.correct : P8427911887060931611.Spec := by
  intro n
  simp only [A115342, Nat.add_sub_cancel]

end A115342

/-! ## A115342.P477266118315594038

`or(1, 32*n*2^n)`
-/

namespace A115342.P477266118315594038
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (32 * (n * 2 ^ n))

end

end A115342.P477266118315594038

namespace A115342

/-- `or(1, 32*n*2^n)` -/
def P477266118315594038.Spec : Prop :=
  ∀ n, (P477266118315594038.a n : ℤ) = A115342 (n + 6)

end A115342

/-! ## A115342.P10572257846077863341

`xor(1, 32*2^n*n)`
-/

namespace A115342.P10572257846077863341
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (32 * 2 ^ n * n)

end

end A115342.P10572257846077863341

namespace A115342

/-- `xor(1, 32*2^n*n)` -/
def P10572257846077863341.Spec : Prop :=
  ∀ n, (P10572257846077863341.a n : ℤ) = A115342 (n + 6)

end A115342

/-! ## A115342.P7376010674672962201

`∑[(2/n+2)*a(n-1)]` with `a(0)=1, a(1)=64`
-/

namespace A115342.P7376010674672962201
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 64] fun n f1 =>
  (2 / (n : ℚ) + 2) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115342.P7376010674672962201

namespace A115342

/-- `∑[(2/n+2)*a(n-1)]` -/
def P7376010674672962201.Spec : Prop :=
  ∀ n, P7376010674672962201.a n = (A115342 (n + 6) : ℚ)

end A115342

/-! ## A115342.P11345571595494529655

`record[abs(floor((n-1)*2^(n-2)))-floor(∑[3*2^(n-2)])]`
-/

namespace A115342.P11345571595494529655
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊((n : ℤ) - 1 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)⌋| - ⌊∑ j ∈ Finset.range (n + 1), f2 j⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A115342.P11345571595494529655

namespace A115342

/-- `record[abs(floor((n-1)*2^(n-2)))-floor(∑[3*2^(n-2)])]` -/
def P11345571595494529655.Spec : Prop :=
  ∀ n, P11345571595494529655.a n = A115342 (n + 6)

end A115342

/-! ## A115342.P9880479621704845069

`A376102(A090288(n+1))`
-/

namespace A115342.P9880479621704845069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376102 (A090288 (n + 1)).toNat

end

end A115342.P9880479621704845069

namespace A115342

/-- `A376102(A090288(n+1))` -/
def P9880479621704845069.Spec : Prop :=
  ∀ n, P9880479621704845069.a n = A115342 (n + 6)

end A115342

/-!
# A115343: Products of 9 distinct primes.

The programs for A115343, there is no canonical definition to state claims against.
-/

/-! ## A115343.P9088987045596517431

`10*A112644(A187829(n+1))`
-/

namespace A115343.P9088987045596517431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A112644 (A187829 (n + 1)).toNat

end

end A115343.P9088987045596517431

/-! ## A115343.P9052706528184163997

`A040383(A062341(n+1))*A112644(n+1)`
-/

namespace A115343.P9052706528184163997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040383 (A062341 (n + 1)).toNat * A112644 (n + 1)

end

end A115343.P9052706528184163997

/-! ## A115343.P12423798662977220264

`A348073(A062399(n+1))`
-/

namespace A115343.P12423798662977220264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348073 (A062399 (n + 1)).toNat

end

end A115343.P12423798662977220264

/-! ## A115343.P18357149962299767525

`A348073(A032555(n+1))`
-/

namespace A115343.P18357149962299767525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348073 (A032555 (n + 1)).toNat

end

end A115343.P18357149962299767525

/-!
# A115346: Triangle read by rows: T(n,k) = Fibonacci(k+2) - 1.

The programs for A115346, the canonical program `A115346.P4033639936258235458` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115346 has offset 0).

The definition of A115346 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(col(n)+2)-1` (program `A115346.P4033639936258235458`, by `A115346.P4033639936258235458.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115346.P4033639936258235458

`A000045(col(n)+2)-1`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A115346

/-- `A000045(col(n)+2)-1` -/
def P4033639936258235458.Spec : Prop :=
  ∀ n, P4033639936258235458.a n = A115346 n

theorem P4033639936258235458.correct : P4033639936258235458.Spec := by
  intro n
  simp only [A115346]

end A115346

/-! ## A115346.P17009063856604930021

`A193588(n)-1`
-/

namespace A115346.P17009063856604930021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193588 n - 1

end

end A115346.P17009063856604930021

namespace A115346

/-- `A193588(n)-1` -/
def P17009063856604930021.Spec : Prop :=
  ∀ n, P17009063856604930021.a n = A115346 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17009063856604930021.correct : P17009063856604930021.Spec := by
  sequence_tactic Tactics.offset_window_closers [A115346] [A115346.P17009063856604930021.a, A115346.P4033639936258235458.a] []

end A115346

/-! ## A115346.P8823339892630566759

`A000071(2+col(n))`
-/

namespace A115346.P8823339892630566759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (2 + SequenceMachineLib.triCol n)

end

end A115346.P8823339892630566759

namespace A115346

/-- `A000071(2+col(n))` -/
def P8823339892630566759.Spec : Prop :=
  ∀ n, P8823339892630566759.a n = A115346 n

end A115346

/-! ## A115346.P3368747038108471404

`A339572(2*col(n))`
-/

namespace A115346.P3368747038108471404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339572 (2 * SequenceMachineLib.triCol n)

end

end A115346.P3368747038108471404

namespace A115346

/-- `A339572(2*col(n))` -/
def P3368747038108471404.Spec : Prop :=
  ∀ n, P3368747038108471404.a n = A115346 n

end A115346

/-! ## A115346.P7733340748506880467

`A141169(n)+T(n-1,k-1)` with `a(0)=0`
-/

namespace A115346.P7733340748506880467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A141169 n + SequenceMachineLib.triUpLeft a n

end

end A115346.P7733340748506880467

namespace A115346

/-- `A141169(n)+T(n-1,k-1)` -/
def P7733340748506880467.Spec : Prop :=
  ∀ n, P7733340748506880467.a n = A115346 n

end A115346

/-! ## A115346.P12419776468280889917

`∑{#}[col(n), A000045(#)]`
-/

namespace A115346.P12419776468280889917
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000045 k

end

end A115346.P12419776468280889917

namespace A115346

/-- `∑{#}[col(n), A000045(#)]` -/
def P12419776468280889917.Spec : Prop :=
  ∀ n, P12419776468280889917.a n = A115346 n

end A115346

/-! ## A115346.P12278457006106478300

`A000045(n-C(round(sqrt(2*(n+1))), 2)+2)-1`
-/

namespace A115346.P12278457006106478300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 ((n : ℤ) - (Nat.choose (SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ))).toNat 2 : ℤ) + 2).toNat - 1

end

end A115346.P12278457006106478300

namespace A115346

/-- `A000045(n-C(round(sqrt(2*(n+1))), 2)+2)-1` -/
def P12278457006106478300.Spec : Prop :=
  ∀ n, P12278457006106478300.a n = A115346 n

end A115346

/-! ## A115346.P4280214961805178402

`A131524(A131225(n+1))`
-/

namespace A115346.P4280214961805178402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131524 (A131225 (n + 1)).toNat

end

end A115346.P4280214961805178402

namespace A115346

/-- `A131524(A131225(n+1))` -/
def P4280214961805178402.Spec : Prop :=
  ∀ n, P4280214961805178402.a n = A115346 n

end A115346

/-! ## A115346.P15386025675688116803

`A035506(A112367(n))-1`
-/

namespace A115346.P15386025675688116803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035506 (A112367 n).toNat - 1

end

end A115346.P15386025675688116803

namespace A115346

/-- `A035506(A112367(n))-1` -/
def P15386025675688116803.Spec : Prop :=
  ∀ n, P15386025675688116803.a n = A115346 n

end A115346

/-! ## A115346.P4771686944451201825

`A097575(A174028(n))-1`
-/

namespace A115346.P4771686944451201825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097575 (A174028 n).toNat - 1

end

end A115346.P4771686944451201825

namespace A115346

/-- `A097575(A174028(n))-1` -/
def P4771686944451201825.Spec : Prop :=
  ∀ n, P4771686944451201825.a n = A115346 n

end A115346

/-! ## A115346.P13854008195404206053

`A120250(A037126(n+1))-1`
-/

namespace A115346.P13854008195404206053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120250 (A037126 (n + 1)).toNat - 1

end

end A115346.P13854008195404206053

namespace A115346

/-- `A120250(A037126(n+1))-1` -/
def P13854008195404206053.Spec : Prop :=
  ∀ n, P13854008195404206053.a n = A115346 n

end A115346

/-! ## A115346.P9416937366579664576

`A094437(n)/A007318(n)-1`
-/

namespace A115346.P9416937366579664576
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094437 n : ℚ) / (A007318 n : ℚ) - 1

end

end A115346.P9416937366579664576

namespace A115346

/-- `A094437(n)/A007318(n)-1` -/
def P9416937366579664576.Spec : Prop :=
  ∀ n, P9416937366579664576.a n = (A115346 n : ℚ)

end A115346

/-! ## A115346.P15207492296617219467

`A104763(n+1)+A141169(n)-1`
-/

namespace A115346.P15207492296617219467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104763 (n + 1) + (A141169 n - 1)

end

end A115346.P15207492296617219467

namespace A115346

/-- `A104763(n+1)+A141169(n)-1` -/
def P15207492296617219467.Spec : Prop :=
  ∀ n, P15207492296617219467.a n = A115346 n

end A115346

/-! ## A115346.P4419599201932738013

`A104765(n+1)-(A141169(n)+1)`
-/

namespace A115346.P4419599201932738013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104765 (n + 1) - (A141169 n + 1)

end

end A115346.P4419599201932738013

namespace A115346

/-- `A104765(n+1)-(A141169(n)+1)` -/
def P4419599201932738013.Spec : Prop :=
  ∀ n, P4419599201932738013.a n = A115346 n

end A115346

/-! ## A115346.P5860973471972786587

`(A189675(n+1)-A171567(n))/A171567(n)`
-/

namespace A115346.P5860973471972786587
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A189675 (n + 1) - A171567 n : ℚ) / (A171567 n : ℚ)

end

end A115346.P5860973471972786587

namespace A115346

/-- `(A189675(n+1)-A171567(n))/A171567(n)` -/
def P5860973471972786587.Spec : Prop :=
  ∀ n, P5860973471972786587.a n = (A115346 n : ℚ)

end A115346

/-! ## A115346.P2117402553927561460

`A023443(A193588(n))`
-/

namespace A115346.P2117402553927561460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A193588 n).toNat

end

end A115346.P2117402553927561460

namespace A115346

/-- `A023443(A193588(n))` -/
def P2117402553927561460.Spec : Prop :=
  ∀ n, P2117402553927561460.a n = A115346 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2117402553927561460.correct : P2117402553927561460.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A115346] [A115346.P2117402553927561460.a, A115346.P4033639936258235458.a] [A000045, A000045.P11838749114346432762.a, A023443, A023443.P2966051066474347068.a, A193588, A193588.P16499876712851784761.a]

end A115346

/-! ## A115346.P15168090755763804799

`filter[A066628(n+2), A192687(#)]`
-/

namespace A115346.P15168090755763804799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066628 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A192687 (f1 j).toNat = 1) n)

end

end A115346.P15168090755763804799

namespace A115346

/-- `filter[A066628(n+2), A192687(#)]` -/
def P15168090755763804799.Spec : Prop :=
  ∀ n, P15168090755763804799.a n = A115346 n

end A115346

/-!
# A115347: Fibonacci primes that are also primes when their digits are reversed.

The programs for A115347, there is no canonical definition to state claims against.
-/

/-! ## A115347.P5650905857832998952

`record[A256222(T(n-1,k-1))]` with `a(0)=2`
-/

namespace A115347.P5650905857832998952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  A256222 (SequenceMachineLib.triUpLeft f1 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A115347.P5650905857832998952

/-!
# A115351: Sum of interior Multinomial Coefficient components.

The programs for A115351, there is no canonical definition to state claims against.
-/

/-! ## A115351.P223979756902868460

`A005651(n)-A000142(n)-A000085(n)-A000041(n)+3`
-/

namespace A115351.P223979756902868460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005651 n - A000142 n - A000085 n - A000041 n + 3

end

end A115351.P223979756902868460

/-! ## A115351.P5634492796374752583

`A326349(A182659(n))+A078672(n+7)`
-/

namespace A115351.P5634492796374752583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326349 (A182659 n).toNat + A078672 (n + 7)

end

end A115351.P5634492796374752583

/-!
# A115352: Concatenation of finite strings S_0, S_1, S_2, ..., where S_0 = {0} and for k >= 1, S_k is obtained from S_{k-1} by inserting the numbers 2^(k-1) through 2^k-1 after the initial 0.

The programs for A115352, the canonical program `A115352.P3098449421283651552` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115352 has offset 0).

The definition of A115352 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1023 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A115352.P10029179990923137399

`A233279(A038554(n))`
-/

namespace A115352.P10029179990923137399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233279 (A038554 n).toNat

end

end A115352.P10029179990923137399

namespace A115352

/-- `A233279(A038554(n))` -/
def P10029179990923137399.Spec : Prop :=
  ∀ n, P10029179990923137399.a n = A115352 n

end A115352

/-! ## A115352.P860895856081331032

`A030109(A145342(1+n))`
-/

namespace A115352.P860895856081331032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030109 (A145342 (1 + n)).toNat

end

end A115352.P860895856081331032

namespace A115352

/-- `A030109(A145342(1+n))` -/
def P860895856081331032.Spec : Prop :=
  ∀ n, P860895856081331032.a n = A115352 n

end A115352

/-! ## A115352.P11635674174791402330

`A153142(n)-A053644(n)`
-/

namespace A115352.P11635674174791402330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153142 n - A053644 n

end

end A115352.P11635674174791402330

namespace A115352

/-- `A153142(n)-A053644(n)` -/
def P11635674174791402330.Spec : Prop :=
  ∀ n, P11635674174791402330.a n = A115352 n

end A115352

/-! ## A115352.P8525196327535152688

`A003817(n)-A381852(n)`
-/

namespace A115352.P8525196327535152688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003817 n - A381852 n

end

end A115352.P8525196327535152688

namespace A115352

/-- `A003817(n)-A381852(n)` -/
def P8525196327535152688.Spec : Prop :=
  ∀ n, P8525196327535152688.a n = A115352 n

end A115352

/-! ## A115352.P4328506768641906995

`and(A153142(n), A266341(n))`
-/

namespace A115352.P4328506768641906995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A153142 n) (A266341 n)

end

end A115352.P4328506768641906995

namespace A115352

/-- `and(A153142(n), A266341(n))` -/
def P4328506768641906995.Spec : Prop :=
  ∀ n, P4328506768641906995.a n = A115352 n

end A115352

/-! ## A115352.P8219887681258361078

`A153142(n)-A072376(2*n)`
-/

namespace A115352.P8219887681258361078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153142 n - A072376 (2 * n)

end

end A115352.P8219887681258361078

namespace A115352

/-- `A153142(n)-A072376(2*n)` -/
def P8219887681258361078.Spec : Prop :=
  ∀ n, P8219887681258361078.a n = A115352 n

end A115352

/-! ## A115352.P2655924599812809658

`A153142(n)%A072376(2*n+1)`
-/

namespace A115352.P2655924599812809658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A153142 n) (A072376 (2 * n + 1))

end

end A115352.P2655924599812809658

namespace A115352

/-- `A153142(n)%A072376(2*n+1)` -/
def P2655924599812809658.Spec : Prop :=
  ∀ n, P2655924599812809658.a n = A115352 n

end A115352

/-! ## A115352.P14420210169079276017

`A053645(A153142(A153151(n+1)))`
-/

namespace A115352.P14420210169079276017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053645 (A153142 (A153151 (n + 1)).toNat).toNat

end

end A115352.P14420210169079276017

namespace A115352

/-- `A053645(A153142(A153151(n+1)))` -/
def P14420210169079276017.Spec : Prop :=
  ∀ n, P14420210169079276017.a n = A115352 n

end A115352

/-! ## A115352.P12092875526438647743

`A036044(A036044(n)+A003817(n))/2`
-/

namespace A115352.P12092875526438647743
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036044 (A036044 n + A003817 n).toNat : ℚ) / 2

end

end A115352.P12092875526438647743

namespace A115352

/-- `A036044(A036044(n)+A003817(n))/2` -/
def P12092875526438647743.Spec : Prop :=
  ∀ n, P12092875526438647743.a n = (A115352 n : ℚ)

end A115352

/-! ## A115352.P8913868378528019515

`A154446(A154439(n))-A072376(2*n)`
-/

namespace A115352.P8913868378528019515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154446 (A154439 n).toNat - A072376 (2 * n)

end

end A115352.P8913868378528019515

namespace A115352

/-- `A154446(A154439(n))-A072376(2*n)` -/
def P8913868378528019515.Spec : Prop :=
  ∀ n, P8913868378528019515.a n = A115352 n

end A115352

/-! ## A115352.P16669445577741490950

`A154444(A154441(n))-A072376(2*n)`
-/

namespace A115352.P16669445577741490950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154444 (A154441 n).toNat - A072376 (2 * n)

end

end A115352.P16669445577741490950

namespace A115352

/-- `A154444(A154441(n))-A072376(2*n)` -/
def P16669445577741490950.Spec : Prop :=
  ∀ n, P16669445577741490950.a n = A115352 n

end A115352

/-! ## A115352.P3098449421283651552

`A087734(n)+A038554(n-A087734(n))`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A115352

/-- `A087734(n)+A038554(n-A087734(n))` -/
def P3098449421283651552.Spec : Prop :=
  ∀ n, P3098449421283651552.a n = A115352 n

theorem P3098449421283651552.correct : P3098449421283651552.Spec := by
  intro n
  simp only [A115352]

end A115352

/-! ## A115352.P13160040180476911893

`A266341(A153142(n)+A266341(n)-n)`
-/

namespace A115352.P13160040180476911893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266341 (A153142 n + (A266341 n - (n : ℤ))).toNat

end

end A115352.P13160040180476911893

namespace A115352

/-- `A266341(A153142(n)+A266341(n)-n)` -/
def P13160040180476911893.Spec : Prop :=
  ∀ n, P13160040180476911893.a n = A115352 n

end A115352

/-! ## A115352.P14806594710487449238

`A053645(n+1)+A153142(n)-A153152(n)`
-/

namespace A115352.P14806594710487449238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053645 (n + 1) + (A153142 n - A153152 n)

end

end A115352.P14806594710487449238

namespace A115352

/-- `A053645(n+1)+A153142(n)-A153152(n)` -/
def P14806594710487449238.Spec : Prop :=
  ∀ n, P14806594710487449238.a n = A115352 n

end A115352

/-!
# A115353: The mode of the digits of n (using smallest mode if multimodal).

The programs for A115353, there is no canonical definition to state claims against.
-/

/-! ## A115353.P17949628241765038623

`A376556(A378682(1+n))+A054054(n)`
-/

namespace A115353.P17949628241765038623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376556 (A378682 (1 + n)).toNat + A054054 n

end

end A115353.P17949628241765038623

/-! ## A115353.P924345437248341478

`A010879(A193581(n)+A082216(n))`
-/

namespace A115353.P924345437248341478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (A193581 n + A082216 n).toNat

end

end A115353.P924345437248341478

/-! ## A115353.P11108173528820337278

`A219905(A264668(n))+A054054(n)`
-/

namespace A115353.P11108173528820337278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219905 (A264668 n).toNat + A054054 n

end

end A115353.P11108173528820337278

/-! ## A115353.P11296444032358980382

`A088133(n)-A010879(A047842(n))`
-/

namespace A115353.P11296444032358980382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088133 n - A010879 (A047842 n).toNat

end

end A115353.P11296444032358980382

/-! ## A115353.P8905389667827080090

`A088133(n)-A054055(A082216(n))`
-/

namespace A115353.P8905389667827080090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088133 n - A054055 (A082216 n).toNat

end

end A115353.P8905389667827080090

/-!
# A115356: Matrix (1,x)+(x,x^2) in Riordan array notation.

The programs for A115356, the canonical program `A115356.P7662483456483370118` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115356 has offset 0).

The definition of A115356 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A115356.P7477647342170560588

`abs(T(n-2,k-1)-Δ[T(n-1,k-1)²])` with `a(0)=1`
-/

namespace A115356.P7477647342170560588
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |SequenceMachineLib.triUp2Left a n - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))|

end

end A115356.P7477647342170560588

namespace A115356

/-- `abs(T(n-2,k-1)-Δ[T(n-1,k-1)²])` -/
def P7477647342170560588.Spec : Prop :=
  ∀ n, P7477647342170560588.a n = A115356 n

end A115356

/-! ## A115356.P4632551914097015123

`1-Δ[1+T(n-2,k-1)]²` with `a(0)=1`
-/

namespace A115356.P4632551914097015123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  1 + SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A115356.P4632551914097015123

namespace A115356

/-- `1-Δ[1+T(n-2,k-1)]²` -/
def P4632551914097015123.Spec : Prop :=
  ∀ n, P4632551914097015123.a n = A115356 n

end A115356

/-! ## A115356.P10955760020410336625

`col(2+Δ[1+T(n-2,k-1)])` with `a(0)=1`
-/

namespace A115356.P10955760020410336625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  1 + SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (2 + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A115356.P10955760020410336625

namespace A115356

/-- `col(2+Δ[1+T(n-2,k-1)])` -/
def P10955760020410336625.Spec : Prop :=
  ∀ n, (P10955760020410336625.a n : ℤ) = A115356 n

end A115356

/-! ## A115356.P2045905268149158842

`∑{e}[gcd(T(n-1,k-1), T(n-2,k-1)), #]` with `a(0)=2, a(1)=5, a(2)=2`
-/

namespace A115356.P2045905268149158842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 5, 2] fun n f1 =>
  Nat.gcd (SequenceMachineLib.triUpLeft f1 n) (SequenceMachineLib.triUp2Left f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A115356.P2045905268149158842

namespace A115356

/-- `∑{e}[gcd(T(n-1,k-1), T(n-2,k-1)), #]` -/
def P2045905268149158842.Spec : Prop :=
  ∀ n, (P2045905268149158842.a n : ℤ) = A115356 n

end A115356

/-! ## A115356.P18088185039821837020

`char[eq[1, T(n-1,k-1)+T(n-2,k-1)]]` with `a(0)=1, a(1)=1`
-/

namespace A115356.P18088185039821837020
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f3 =>
  SequenceMachineLib.triUpLeft f3 n + SequenceMachineLib.triUp2Left f3 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A115356.P18088185039821837020

namespace A115356

/-- `char[eq[1, T(n-1,k-1)+T(n-2,k-1)]]` -/
def P18088185039821837020.Spec : Prop :=
  ∀ n, (P18088185039821837020.a n : ℤ) = A115356 n

end A115356

/-! ## A115356.P3558361450213695574

`(T(n-2,k-1)-Δ[T(n-1,k-1)²])^2` with `a(0)=1`
-/

namespace A115356.P3558361450213695574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUp2Left a n - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))) ^ 2

end

end A115356.P3558361450213695574

namespace A115356

/-- `(T(n-2,k-1)-Δ[T(n-1,k-1)²])^2` -/
def P3558361450213695574.Spec : Prop :=
  ∀ n, P3558361450213695574.a n = A115356 n

end A115356

/-! ## A115356.P15418629634165558161

`C(2, Δ[T(n-1,k)+T(n-1,k-1)]²)` with `a(0)=-3`
-/

namespace A115356.P15418629634165558161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-3] fun n f1 =>
  SequenceMachineLib.triUp f1 n + SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A115356.P15418629634165558161

namespace A115356

/-- `C(2, Δ[T(n-1,k)+T(n-1,k-1)]²)` -/
def P15418629634165558161.Spec : Prop :=
  ∀ n, (P15418629634165558161.a n : ℤ) = A115356 n

end A115356

/-! ## A115356.P13646251354525114644

`(1+Δ[1+T(n-2,k-1)])%2` with `a(0)=1`
-/

namespace A115356.P13646251354525114644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  1 + SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (1 + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))) 2

end

end A115356.P13646251354525114644

namespace A115356

/-- `(1+Δ[1+T(n-2,k-1)])%2` -/
def P13646251354525114644.Spec : Prop :=
  ∀ n, P13646251354525114644.a n = A115356 n

end A115356

/-! ## A115356.P15984456688713327629

`and(1, Δ[1+T(n-2,k-1)]+1)` with `a(0)=1`
-/

namespace A115356.P15984456688713327629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  1 + SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1)

end

end A115356.P15984456688713327629

namespace A115356

/-- `and(1, Δ[1+T(n-2,k-1)]+1)` -/
def P15984456688713327629.Spec : Prop :=
  ∀ n, P15984456688713327629.a n = A115356 n

end A115356

/-! ## A115356.P3634271591738784825

`T(n-2,k-1)+Δ[row(T(n-1,k))+1]` with `a(0)=1, a(1)=1`
-/

namespace A115356.P3634271591738784825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  SequenceMachineLib.triRow (SequenceMachineLib.triUp f1 n) + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUp2Left a n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A115356.P3634271591738784825

namespace A115356

/-- `T(n-2,k-1)+Δ[row(T(n-1,k))+1]` -/
def P3634271591738784825.Spec : Prop :=
  ∀ n, P3634271591738784825.a n = A115356 n

end A115356

/-! ## A115356.P7307609025972178199

`char[∪[2*n², ∑[n]]-1]`
-/

namespace A115356.P7307609025972178199
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = x) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A115356.P7307609025972178199

namespace A115356

/-- `char[∪[2*n², ∑[n]]-1]` -/
def P7307609025972178199.Spec : Prop :=
  ∀ n, (P7307609025972178199.a n : ℤ) = A115356 n

end A115356

/-! ## A115356.P17375061216359584015

`C(col(n+1+col(n)), row(n))`
-/

namespace A115356.P17375061216359584015
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triCol (n + 1 + SequenceMachineLib.triCol n)) (SequenceMachineLib.triRow n)

end

end A115356.P17375061216359584015

namespace A115356

/-- `C(col(n+1+col(n)), row(n))` -/
def P17375061216359584015.Spec : Prop :=
  ∀ n, (P17375061216359584015.a n : ℤ) = A115356 n

end A115356

/-! ## A115356.P12463794217254377770

`char[2*n²-1]+char[∑[n-1]]`
-/

namespace A115356.P12463794217254377770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n ^ 2 : ℤ) - 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

end

end A115356.P12463794217254377770

namespace A115356

/-- `char[2*n²-1]+char[∑[n-1]]` -/
def P12463794217254377770.Spec : Prop :=
  ∀ n, (P12463794217254377770.a n : ℤ) = A115356 n

end A115356

/-! ## A115356.P16001391507410023639

`char[round((and(1, ∑[n])-n)²/8)-1]`
-/

namespace A115356.P16001391507410023639
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((Nat.land 1 (∑ j ∈ Finset.range (n + 1), f2 j) : ℤ) - (n : ℤ)) ^ 2 : ℚ) / 8) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A115356.P16001391507410023639

namespace A115356

/-- `char[round((and(1, ∑[n])-n)²/8)-1]` -/
def P16001391507410023639.Spec : Prop :=
  ∀ n, (P16001391507410023639.a n : ℤ) = A115356 n

end A115356

/-! ## A115356.P14393162386922907726

`or(char[2*n²-1], char[∑[n-1]])`
-/

namespace A115356.P14393162386922907726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n ^ 2 : ℤ) - 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (if ∃ j, f1 j = (n : ℤ) then 1 else 0) (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

end

end A115356.P14393162386922907726

namespace A115356

/-- `or(char[2*n²-1], char[∑[n-1]])` -/
def P14393162386922907726.Spec : Prop :=
  ∀ n, (P14393162386922907726.a n : ℤ) = A115356 n

end A115356

/-! ## A115356.P17658899006467350045

`char[∑[round(lcm(n, n²%8)/4)]-1]`
-/

namespace A115356.P17658899006467350045
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.lcm n (n ^ 2 % 8) : ℚ) / 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A115356.P17658899006467350045

namespace A115356

/-- `char[∑[round(lcm(n, n²%8)/4)]-1]` -/
def P17658899006467350045.Spec : Prop :=
  ∀ n, (P17658899006467350045.a n : ℤ) = A115356 n

end A115356

/-! ## A115356.P9842618510423019706

`xor(char[2*n²-1], char[∑[n-1]])`
-/

namespace A115356.P9842618510423019706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n ^ 2 : ℤ) - 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (if ∃ j, f1 j = (n : ℤ) then 1 else 0) (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

end

end A115356.P9842618510423019706

namespace A115356

/-- `xor(char[2*n²-1], char[∑[n-1]])` -/
def P9842618510423019706.Spec : Prop :=
  ∀ n, (P9842618510423019706.a n : ℤ) = A115356 n

end A115356

/-! ## A115356.P35944535805616981

`abs(A115359(n))`
-/

namespace A115356.P35944535805616981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A115359 n|

end

end A115356.P35944535805616981

namespace A115356

/-- `abs(A115359(n))` -/
def P35944535805616981.Spec : Prop :=
  ∀ n, P35944535805616981.a n = A115356 n

end A115356

/-! ## A115356.P7662483456483370118

`A114114(n)%2`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A115356

/-- `A114114(n)%2` -/
def P7662483456483370118.Spec : Prop :=
  ∀ n, P7662483456483370118.a n = A115356 n

theorem P7662483456483370118.correct : P7662483456483370118.Spec := by
  intro n
  simp only [A115356]

end A115356

/-!
# A115357: Period 6: repeat [1, 1, 1, 0, 2, 0].

The programs for A115357, the canonical program `A115357.P8992012094467676835` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115357 has offset 0).

The definition of A115357 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A115357.anchor (n : ℕ) : A115357 n = [1, 1, 1, 0, 2, 0].getD (n % 6) 0` in `Proof.A115.A115357`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115357.P8992012094467676835

`ogf((1+2x+2x^2)/(1+x-x^3-x^4))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115357

/-- `ogf((1+2x+2x^2)/(1+x-x^3-x^4))` -/
def P8992012094467676835.Spec : Prop :=
  ∀ n, P8992012094467676835.a n = A115357 n

theorem P8992012094467676835.correct : P8992012094467676835.Spec := by
  intro n
  simp only [A115357]

end A115357

/-!
# A115358: Inverse of matrix (1,x)+(x,x^2) (expressed in Riordan array notation).

The programs for A115358, the canonical program `A115358.P2052472132167437003` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115358 has offset 0).

The definition of A115358 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A115358.P17417577585788331908

`A154269(A051537(1+n))`
-/

namespace A115358.P17417577585788331908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154269 (A051537 (1 + n)).toNat

end

end A115358.P17417577585788331908

namespace A115358

/-- `A154269(A051537(1+n))` -/
def P17417577585788331908.Spec : Prop :=
  ∀ n, P17417577585788331908.a n = A115358 n

end A115358

/-! ## A115358.P2663356129702094862

`A115361(n)*A117200(n)`
-/

namespace A115358.P2663356129702094862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115361 n * A117200 n

end

end A115358.P2663356129702094862

namespace A115358

/-- `A115361(n)*A117200(n)` -/
def P2663356129702094862.Spec : Prop :=
  ∀ n, P2663356129702094862.a n = A115358 n

end A115358

/-! ## A115358.P9750392390871782760

`A304438(3*A051537(n+1))`
-/

namespace A115358.P9750392390871782760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304438 (3 * A051537 (n + 1)).toNat

end

end A115358.P9750392390871782760

namespace A115358

/-- `A304438(3*A051537(n+1))` -/
def P9750392390871782760.Spec : Prop :=
  ∀ n, P9750392390871782760.a n = A115358 n

end A115358

/-! ## A115358.P2052472132167437003

`A051731(n+1)*A154269(A010766(n+1))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A115358

/-- `A051731(n+1)*A154269(A010766(n+1))` -/
def P2052472132167437003.Spec : Prop :=
  ∀ n, P2052472132167437003.a n = A115358 n

theorem P2052472132167437003.correct : P2052472132167437003.Spec := by
  intro n
  simp only [A115358]

end A115358

/-! ## A115358.P6272001908861013801

`A103994(n+1)*A154269(A010766(n+1))`
-/

namespace A115358.P6272001908861013801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103994 (n + 1) * A154269 (A010766 (n + 1)).toNat

end

end A115358.P6272001908861013801

namespace A115358

/-- `A103994(n+1)*A154269(A010766(n+1))` -/
def P6272001908861013801.Spec : Prop :=
  ∀ n, P6272001908861013801.a n = A115358 n

end A115358

/-! ## A115358.P14015034860948462013

`A129353(n+1)-xor(A115361(n), A129353(n+1))`
-/

namespace A115358.P14015034860948462013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129353 (n + 1) - Int.xor (A115361 n) (A129353 (n + 1))

end

end A115358.P14015034860948462013

namespace A115358

/-- `A129353(n+1)-xor(A115361(n), A129353(n+1))` -/
def P14015034860948462013.Spec : Prop :=
  ∀ n, P14015034860948462013.a n = A115358 n

end A115358

/-! ## A115358.P11342034397678178775

`A129501(n+1)-xor(A115361(n), A129501(n+1))`
-/

namespace A115358.P11342034397678178775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129501 (n + 1) - Int.xor (A115361 n) (A129501 (n + 1))

end

end A115358.P11342034397678178775

namespace A115358

/-- `A129501(n+1)-xor(A115361(n), A129501(n+1))` -/
def P11342034397678178775.Spec : Prop :=
  ∀ n, P11342034397678178775.a n = A115358 n

end A115358

/-! ## A115358.P6434412174215637978

`A131851(A048298(A126988(n+1))²)`
-/

namespace A115358.P6434412174215637978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131851 (A048298 (A126988 (n + 1)).toNat ^ 2).toNat

end

end A115358.P6434412174215637978

namespace A115358

/-- `A131851(A048298(A126988(n+1))²)` -/
def P6434412174215637978.Spec : Prop :=
  ∀ n, P6434412174215637978.a n = A115358 n

end A115358

/-! ## A115358.P16908562336229429188

`A154282(A085383(n+1))`
-/

namespace A115358.P16908562336229429188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154282 (A085383 (n + 1)).toNat

end

end A115358.P16908562336229429188

namespace A115358

/-- `A154282(A085383(n+1))` -/
def P16908562336229429188.Spec : Prop :=
  ∀ n, P16908562336229429188.a n = A115358 n

end A115358

/-! ## A115358.P16252448289149046814

`A030201(A048298(A126988(n+1)²))`
-/

namespace A115358.P16252448289149046814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030201 (A048298 (A126988 (n + 1) ^ 2).toNat).toNat

end

end A115358.P16252448289149046814

namespace A115358

/-- `A030201(A048298(A126988(n+1)²))` -/
def P16252448289149046814.Spec : Prop :=
  ∀ n, P16252448289149046814.a n = A115358 n

end A115358

/-! ## A115358.P5130602366919880106

`A129265(n+1)-xor(A115361(n), A129265(n+1))`
-/

namespace A115358.P5130602366919880106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129265 (n + 1) - Int.xor (A115361 n) (A129265 (n + 1))

end

end A115358.P5130602366919880106

namespace A115358

/-- `A129265(n+1)-xor(A115361(n), A129265(n+1))` -/
def P5130602366919880106.Spec : Prop :=
  ∀ n, P5130602366919880106.a n = A115358 n

end A115358

/-! ## A115358.P5672434976769110878

`Δ[A129265(n+1)]^A152487(n)`
-/

namespace A115358.P5672434976769110878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129265 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (A152487 n : ℤ)

end

end A115358.P5672434976769110878

namespace A115358

/-- `Δ[A129265(n+1)]^A152487(n)` -/
def P5672434976769110878.Spec : Prop :=
  ∀ n, P5672434976769110878.a n = (A115358 n : ℚ)

end A115358

/-!
# A115359: Matrix (1,x)-(x,x^2) in Riordan array notation.

The programs for A115359, the canonical program `A115359.P16582716396112812378` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115359 has offset 0).

The definition of A115359 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A115359.P15070746147401236327

`T(n-2,k-1)-Δ[T(n-1,k-1)²]` with `a(0)=1`
-/

namespace A115359.P15070746147401236327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2Left a n - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A115359.P15070746147401236327

namespace A115359

/-- `T(n-2,k-1)-Δ[T(n-1,k-1)²]` -/
def P15070746147401236327.Spec : Prop :=
  ∀ n, P15070746147401236327.a n = A115359 n

end A115359

/-! ## A115359.P6835769604208677420

`T(n-2,k-1)+Δ[row(T(n-1,k))+1]` with `a(0)=1`
-/

namespace A115359.P6835769604208677420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triRow (SequenceMachineLib.triUp f1 n) + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2Left a n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A115359.P6835769604208677420

namespace A115359

/-- `T(n-2,k-1)+Δ[row(T(n-1,k))+1]` -/
def P6835769604208677420.Spec : Prop :=
  ∀ n, P6835769604208677420.a n = A115359 n

end A115359

/-! ## A115359.P9774555003059386757

`T(n-2,k-1)-Δ[char[∑[n+2]]]` with `a(0)=1`
-/

namespace A115359.P9774555003059386757
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2Left a n - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A115359.P9774555003059386757

namespace A115359

/-- `T(n-2,k-1)-Δ[char[∑[n+2]]]` -/
def P9774555003059386757.Spec : Prop :=
  ∀ n, P9774555003059386757.a n = A115359 n

end A115359

/-! ## A115359.P2290675753209904983

`(1+Δ[1+T(n-2,k-1)])%2` with `a(0)=1, a(1)=3`
-/

namespace A115359.P2290675753209904983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  1 + SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (1 + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))) 2

end

end A115359.P2290675753209904983

namespace A115359

/-- `(1+Δ[1+T(n-2,k-1)])%2` -/
def P2290675753209904983.Spec : Prop :=
  ∀ n, P2290675753209904983.a n = A115359 n

end A115359

/-! ## A115359.P17340806665332199618

`char[∑[n-1]]-Δ[floor(sqrt(n/2))]`
-/

namespace A115359.P17340806665332199618
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt ((n : ℚ) / 2 : ℝ)⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - (f3 (n + 1) - f3 n)

end

end A115359.P17340806665332199618

namespace A115359

/-- `char[∑[n-1]]-Δ[floor(sqrt(n/2))]` -/
def P17340806665332199618.Spec : Prop :=
  ∀ n, P17340806665332199618.a n = A115359 n

end A115359

/-! ## A115359.P1008120338838056109

`Δ[floor(row(n)-2-sqrt((n+1)/2))]`
-/

namespace A115359.P1008120338838056109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((SequenceMachineLib.triRow n : ℤ) - 2 : ℝ) - Real.sqrt ((n + 1 : ℚ) / 2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A115359.P1008120338838056109

namespace A115359

/-- `Δ[floor(row(n)-2-sqrt((n+1)/2))]` -/
def P1008120338838056109.Spec : Prop :=
  ∀ n, P1008120338838056109.a n = A115359 n

end A115359

/-! ## A115359.P1926135995357559067

`ceil(1/(2-A286158(1+n)))`
-/

namespace A115359.P1926135995357559067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈1 / (2 - A286158 (1 + n) : ℚ)⌉

end

end A115359.P1926135995357559067

namespace A115359

/-- `ceil(1/(2-A286158(1+n)))` -/
def P1926135995357559067.Spec : Prop :=
  ∀ n, P1926135995357559067.a n = A115359 n

end A115359

/-! ## A115359.P17927760131533675918

`Δ[A008624(ceil(sqrt(8*(n+1))))]`
-/

namespace A115359.P17927760131533675918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 ⌈Real.sqrt (8 * (n + 1) : ℝ)⌉.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A115359.P17927760131533675918

namespace A115359

/-- `Δ[A008624(ceil(sqrt(8*(n+1))))]` -/
def P17927760131533675918.Spec : Prop :=
  ∀ n, P17927760131533675918.a n = A115359 n

end A115359

/-! ## A115359.P7651224607328034303

`A003816(A143316(n+1))`
-/

namespace A115359.P7651224607328034303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003816 (A143316 (n + 1)).toNat

end

end A115359.P7651224607328034303

namespace A115359

/-- `A003816(A143316(n+1))` -/
def P7651224607328034303.Spec : Prop :=
  ∀ n, P7651224607328034303.a n = A115359 n

end A115359

/-! ## A115359.P369948342308767616

`A154955(A049834(n+1))`
-/

namespace A115359.P369948342308767616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154955 (A049834 (n + 1)).toNat

end

end A115359.P369948342308767616

namespace A115359

/-- `A154955(A049834(n+1))` -/
def P369948342308767616.Spec : Prop :=
  ∀ n, P369948342308767616.a n = A115359 n

end A115359

/-! ## A115359.P2093216127428342845

`A185906(A286159(n+2))`
-/

namespace A115359.P2093216127428342845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185906 (A286159 (n + 2)).toNat

end

end A115359.P2093216127428342845

namespace A115359

/-- `A185906(A286159(n+2))` -/
def P2093216127428342845.Spec : Prop :=
  ∀ n, P2093216127428342845.a n = A115359 n

end A115359

/-! ## A115359.P16582716396112812378

`A098157(n)*A115358(n)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A115359

/-- `A098157(n)*A115358(n)` -/
def P16582716396112812378.Spec : Prop :=
  ∀ n, P16582716396112812378.a n = A115359 n

theorem P16582716396112812378.correct : P16582716396112812378.Spec := by
  intro n
  simp only [A115359]

end A115359

/-! ## A115359.P4234067566557637472

`A098157(n)*A117200(n)`
-/

namespace A115359.P4234067566557637472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098157 n * A117200 n

end

end A115359.P4234067566557637472

namespace A115359

/-- `A098157(n)*A117200(n)` -/
def P4234067566557637472.Spec : Prop :=
  ∀ n, P4234067566557637472.a n = A115359 n

end A115359

/-! ## A115359.P13416146344125263975

`A114114(n)*A115358(n)`
-/

namespace A115359.P13416146344125263975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114114 n * A115358 n

end

end A115359.P13416146344125263975

namespace A115359

/-- `A114114(n)*A115358(n)` -/
def P13416146344125263975.Spec : Prop :=
  ∀ n, P13416146344125263975.a n = A115359 n

end A115359

/-! ## A115359.P5012513518057703156

`A115356(n)*A115358(n)`
-/

namespace A115359.P5012513518057703156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115356 n * A115358 n

end

end A115359.P5012513518057703156

namespace A115359

/-- `A115356(n)*A115358(n)` -/
def P5012513518057703156.Spec : Prop :=
  ∀ n, P5012513518057703156.a n = A115359 n

end A115359

/-! ## A115359.P9512138268865971094

`A114114(n)*A117200(n)`
-/

namespace A115359.P9512138268865971094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114114 n * A117200 n

end

end A115359.P9512138268865971094

namespace A115359

/-- `A114114(n)*A117200(n)` -/
def P9512138268865971094.Spec : Prop :=
  ∀ n, P9512138268865971094.a n = A115359 n

end A115359

/-! ## A115359.P11814556419229811255

`A115356(n)*A117200(n)`
-/

namespace A115359.P11814556419229811255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115356 n * A117200 n

end

end A115359.P11814556419229811255

namespace A115359

/-- `A115356(n)*A117200(n)` -/
def P11814556419229811255.Spec : Prop :=
  ∀ n, P11814556419229811255.a n = A115359 n

end A115359

/-! ## A115359.P13342441771231694629

`A115358(n)*A117198(n)`
-/

namespace A115359.P13342441771231694629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115358 n * A117198 n

end

end A115359.P13342441771231694629

namespace A115359

/-- `A115358(n)*A117198(n)` -/
def P13342441771231694629.Spec : Prop :=
  ∀ n, P13342441771231694629.a n = A115359 n

end A115359

/-! ## A115359.P744519985984425754

`A115358(n)*A199881(n)`
-/

namespace A115359.P744519985984425754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115358 n * A199881 n

end

end A115359.P744519985984425754

namespace A115359

/-- `A115358(n)*A199881(n)` -/
def P744519985984425754.Spec : Prop :=
  ∀ n, P744519985984425754.a n = A115359 n

end A115359

/-! ## A115359.P265479811444132264

`A117200(n)*A199881(n)`
-/

namespace A115359.P265479811444132264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117200 n * A199881 n

end

end A115359.P265479811444132264

namespace A115359

/-- `A117200(n)*A199881(n)` -/
def P265479811444132264.Spec : Prop :=
  ∀ n, P265479811444132264.a n = A115359 n

end A115359

/-!
# A115360: Period 6: repeat [1,-1,1,0,0,0].

The programs for A115360, the canonical program `A115360.P12689632081260922629` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115360 has offset 0).

The definition of A115360 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A115360.anchor (n : ℕ) : A115360 n = [1, -1, 1, 0, 0, 0].getD (n % 6) 0` in `Proof.A115.A115360`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115360.P9200867854651808376

`ogf(1/(1+x-x^3-x^4))`
-/

namespace A115360.P9200867854651808376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 1, 0, -1, -1] n

end

end A115360.P9200867854651808376

namespace A115360

/-- `ogf(1/(1+x-x^3-x^4))` -/
def P9200867854651808376.Spec : Prop :=
  ∀ n, P9200867854651808376.a n = A115360 n

end A115360

/-! ## A115360.P12689632081260922629

`(floor(n/6)-floor((n-3)/6))*(-1)^n`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115360

/-- `(floor(n/6)-floor((n-3)/6))*(-1)^n` -/
def P12689632081260922629.Spec : Prop :=
  ∀ n, P12689632081260922629.a n = A115360 n

theorem P12689632081260922629.correct : P12689632081260922629.Spec := by
  intro n
  simp only [A115360]

end A115360

/-!
# A115361: Inverse of matrix (1,x)-(x,x^2) (expressed in Riordan array notation).

The programs for A115361, the canonical program `A115361.P11540176887858945007` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115361 has offset 0).

The definition of A115361 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A115361.P11540176887858945007

`abs(A115358(n))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A115361

/-- `abs(A115358(n))` -/
def P11540176887858945007.Spec : Prop :=
  ∀ n, P11540176887858945007.a n = A115361 n

theorem P11540176887858945007.correct : P11540176887858945007.Spec := by
  intro n
  simp only [A115361]

end A115361

/-! ## A115361.P17932357345846948953

`and(1, A114115(n))`
-/

namespace A115361.P17932357345846948953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A114115 n)

end

end A115361.P17932357345846948953

namespace A115361

/-- `and(1, A114115(n))` -/
def P17932357345846948953.Spec : Prop :=
  ∀ n, P17932357345846948953.a n = A115361 n

end A115361

/-! ## A115361.P7146811308733356571

`and(1, A129691(1+n))`
-/

namespace A115361.P7146811308733356571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A129691 (1 + n))

end

end A115361.P7146811308733356571

namespace A115361

/-- `and(1, A129691(1+n))` -/
def P7146811308733356571.Spec : Prop :=
  ∀ n, P7146811308733356571.a n = A115361 n

end A115361

/-! ## A115361.P3069234402660633214

`A115358(char[1]+n)²`
-/

namespace A115361.P3069234402660633214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115358 ((if ∃ j, f1 j = n then 1 else 0) + n) ^ 2

end

end A115361.P3069234402660633214

namespace A115361

/-- `A115358(char[1]+n)²` -/
def P3069234402660633214.Spec : Prop :=
  ∀ n, P3069234402660633214.a n = A115361 n

end A115361

/-! ## A115361.P10743316489293880160

`dr(A115358(n-char[1]))`
-/

namespace A115361.P10743316489293880160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A115358 (n - (if ∃ j, f1 j = n then 1 else 0)))

end

end A115361.P10743316489293880160

namespace A115361

/-- `dr(A115358(n-char[1]))` -/
def P10743316489293880160.Spec : Prop :=
  ∀ n, (P10743316489293880160.a n : ℤ) = A115361 n

end A115361

/-! ## A115361.P10716693095453896200

`A209229(A126988(n+1))`
-/

namespace A115361.P10716693095453896200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (A126988 (n + 1)).toNat

end

end A115361.P10716693095453896200

namespace A115361

/-- `A209229(A126988(n+1))` -/
def P10716693095453896200.Spec : Prop :=
  ∀ n, P10716693095453896200.a n = A115361 n

end A115361

/-! ## A115361.P12513727568184445230

`gcd(A000038(n), A115358(n))`
-/

namespace A115361.P12513727568184445230
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A115358 n)

end

end A115361.P12513727568184445230

namespace A115361

/-- `gcd(A000038(n), A115358(n))` -/
def P12513727568184445230.Spec : Prop :=
  ∀ n, (P12513727568184445230.a n : ℤ) = A115361 n

end A115361

/-! ## A115361.P16595178430568057852

`and(A101443(n), A115358(n))`
-/

namespace A115361.P16595178430568057852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A101443 n) (A115358 n)

end

end A115361.P16595178430568057852

namespace A115361

/-- `and(A101443(n), A115358(n))` -/
def P16595178430568057852.Spec : Prop :=
  ∀ n, P16595178430568057852.a n = A115361 n

end A115361

/-! ## A115361.P9097153640419687077

`A063524(A129691(n+1)²)`
-/

namespace A115361.P9097153640419687077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A129691 (n + 1) ^ 2).toNat

end

end A115361.P9097153640419687077

namespace A115361

/-- `A063524(A129691(n+1)²)` -/
def P9097153640419687077.Spec : Prop :=
  ∀ n, P9097153640419687077.a n = A115361 n

end A115361

/-! ## A115361.P11783819403234717245

`A154269(A051537(n+1))²`
-/

namespace A115361.P11783819403234717245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154269 (A051537 (n + 1)).toNat ^ 2

end

end A115361.P11783819403234717245

namespace A115361

/-- `A154269(A051537(n+1))²` -/
def P11783819403234717245.Spec : Prop :=
  ∀ n, P11783819403234717245.a n = A115361 n

end A115361

/-! ## A115361.P15581137865300563229

`and(1, A049586(n)*A115358(n))`
-/

namespace A115361.P15581137865300563229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A049586 n * A115358 n)

end

end A115361.P15581137865300563229

namespace A115361

/-- `and(1, A049586(n)*A115358(n))` -/
def P15581137865300563229.Spec : Prop :=
  ∀ n, P15581137865300563229.a n = A115361 n

end A115361

/-! ## A115361.P8395533576996463319

`A188023(n+1)/A002260(n+1)`
-/

namespace A115361.P8395533576996463319
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188023 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A115361.P8395533576996463319

namespace A115361

/-- `A188023(n+1)/A002260(n+1)` -/
def P8395533576996463319.Spec : Prop :=
  ∀ n, P8395533576996463319.a n = (A115361 n : ℚ)

end A115361

/-! ## A115361.P4054116630128834216

`A188023(n+1)/A050873(n+1)`
-/

namespace A115361.P4054116630128834216
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188023 (n + 1) : ℚ) / (A050873 (n + 1) : ℚ)

end

end A115361.P4054116630128834216

namespace A115361

/-- `A188023(n+1)/A050873(n+1)` -/
def P4054116630128834216.Spec : Prop :=
  ∀ n, P4054116630128834216.a n = (A115361 n : ℚ)

end A115361

/-! ## A115361.P4246070110594991646

`A188023(n+1)/A123275(n+1)`
-/

namespace A115361.P4246070110594991646
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188023 (n + 1) : ℚ) / (A123275 (n + 1) : ℚ)

end

end A115361.P4246070110594991646

namespace A115361

/-- `A188023(n+1)/A123275(n+1)` -/
def P4246070110594991646.Spec : Prop :=
  ∀ n, P4246070110594991646.a n = (A115361 n : ℚ)

end A115361

/-! ## A115361.P16694291626634112779

`lcm(A002260(n+1), A115358(n))/A002260(n+1)`
-/

namespace A115361.P16694291626634112779
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A002260 (n + 1)) (A115358 n) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A115361.P16694291626634112779

namespace A115361

/-- `lcm(A002260(n+1), A115358(n))/A002260(n+1)` -/
def P16694291626634112779.Spec : Prop :=
  ∀ n, P16694291626634112779.a n = (A115361 n : ℚ)

end A115361

/-! ## A115361.P5449994752108832437

`gcd(A155103(n+1), A188023(n+1))`
-/

namespace A115361.P5449994752108832437
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A155103 (n + 1)) (A188023 (n + 1))

end

end A115361.P5449994752108832437

namespace A115361

/-- `gcd(A155103(n+1), A188023(n+1))` -/
def P5449994752108832437.Spec : Prop :=
  ∀ n, (P5449994752108832437.a n : ℤ) = A115361 n

end A115361

/-! ## A115361.P3523485593375997488

`log2(gcd(2, A054372(n+1)))`
-/

namespace A115361.P3523485593375997488
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 (A054372 (n + 1)) : ℝ)

end

end A115361.P3523485593375997488

namespace A115361

/-- `log2(gcd(2, A054372(n+1)))` -/
def P3523485593375997488.Spec : Prop :=
  ∀ n, P3523485593375997488.a n = (A115361 n : ℝ)

end A115361

/-! ## A115361.P1155240988990801101

`A188023(n+1)/A112544(n+1)`
-/

namespace A115361.P1155240988990801101
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188023 (n + 1) : ℚ) / (A112544 (n + 1) : ℚ)

end

end A115361.P1155240988990801101

namespace A115361

/-- `A188023(n+1)/A112544(n+1)` -/
def P1155240988990801101.Spec : Prop :=
  ∀ n, P1155240988990801101.a n = (A115361 n : ℚ)

end A115361

/-! ## A115361.P2482497561163109957

`A036988(A054372(n+1))`
-/

namespace A115361.P2482497561163109957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036988 (A054372 (n + 1)).toNat

end

end A115361.P2482497561163109957

namespace A115361

/-- `A036988(A054372(n+1))` -/
def P2482497561163109957.Spec : Prop :=
  ∀ n, P2482497561163109957.a n = A115361 n

end A115361

/-! ## A115361.P15029419262007056283

`A167392(A130540(n+1))`
-/

namespace A115361.P15029419262007056283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167392 (A130540 (n + 1)).toNat

end

end A115361.P15029419262007056283

namespace A115361

/-- `A167392(A130540(n+1))` -/
def P15029419262007056283.Spec : Prop :=
  ∀ n, P15029419262007056283.a n = A115361 n

end A115361

/-!
# A115362: Row sums of ((1,x) + (x,x^2))^(-1)*((1,x)-(x,x^2))^(-1) (using Riordan array notation).

The programs for A115362, the canonical program `A115362.P12022203208950917127` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115362 has offset 0).

The definition of A115362 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A115362.P1221422053957562215

`1+val(n+1, 4)`
-/

namespace A115362.P1221422053957562215
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.valuation (n + 1) 4

end

end A115362.P1221422053957562215

namespace A115362

/-- `1+val(n+1, 4)` -/
def P1221422053957562215.Spec : Prop :=
  ∀ n, (P1221422053957562215.a n : ℤ) = A115362 n

end A115362

/-! ## A115362.P11949416553913065608

`1+A235127(1+n)`
-/

namespace A115362.P11949416553913065608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A235127 (1 + n)

end

end A115362.P11949416553913065608

namespace A115362

/-- `1+A235127(1+n)` -/
def P11949416553913065608.Spec : Prop :=
  ∀ n, P11949416553913065608.a n = A115362 n

end A115362

/-! ## A115362.P12022203208950917127

`1/3*(4+A053737(n)-A053737(n+1))`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A115362

/-- `1/3*(4+A053737(n)-A053737(n+1))` -/
def P12022203208950917127.Spec : Prop :=
  ∀ n, P12022203208950917127.a n = (A115362 n : ℚ)

end A115362

/-! ## A115362.P15633481582640900593

`val(Δ[4*∑[n]], 4)`
-/

namespace A115362.P15633481582640900593
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat 4

end

end A115362.P15633481582640900593

namespace A115362

/-- `val(Δ[4*∑[n]], 4)` -/
def P15633481582640900593.Spec : Prop :=
  ∀ n, (P15633481582640900593.a n : ℤ) = A115362 n

end A115362

/-! ## A115362.P10279025100698132062

`Δ[a(floor(n/4))+n]` with `a(0)=0`
-/

namespace A115362.P10279025100698132062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊(n : ℚ) / 4⌋.toNat + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A115362.P10279025100698132062

namespace A115362

/-- `Δ[a(floor(n/4))+n]` -/
def P10279025100698132062.Spec : Prop :=
  ∀ n, P10279025100698132062.a n = A115362 n

end A115362

/-! ## A115362.P17294795831153678816

`floor(log2(xor(n, n+1))/2)+1`
-/

namespace A115362.P17294795831153678816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 (Nat.xor n (n + 1) : ℝ) / 2⌋ + 1

end

end A115362.P17294795831153678816

namespace A115362

/-- `floor(log2(xor(n, n+1))/2)+1` -/
def P17294795831153678816.Spec : Prop :=
  ∀ n, P17294795831153678816.a n = A115362 n

end A115362

/-! ## A115362.P3320061046796948259

`ceil(log2(xor(n, n+1)+1)/2)`
-/

namespace A115362.P3320061046796948259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (Nat.xor n (n + 1) + 1 : ℝ) / 2⌉

end

end A115362.P3320061046796948259

namespace A115362

/-- `ceil(log2(xor(n, n+1)+1)/2)` -/
def P3320061046796948259.Spec : Prop :=
  ∀ n, P3320061046796948259.a n = A115362 n

end A115362

/-! ## A115362.P17139858447416375236

`dr(val(4*(2*n-(n-1)), 4))`
-/

namespace A115362.P17139858447416375236
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (SequenceMachineLib.valuation (4 * ((2 * n : ℤ) - ((n : ℤ) - 1))).toNat 4 : ℤ)

end

end A115362.P17139858447416375236

namespace A115362

/-- `dr(val(4*(2*n-(n-1)), 4))` -/
def P17139858447416375236.Spec : Prop :=
  ∀ n, (P17139858447416375236.a n : ℤ) = A115362 n

end A115362

/-! ## A115362.P12973068022296661147

`ceil(val(3*n-(n-2), 2)/2)`
-/

namespace A115362.P12973068022296661147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.valuation ((3 * n : ℤ) - ((n : ℤ) - 2)).toNat 2 : ℚ) / 2⌉

end

end A115362.P12973068022296661147

namespace A115362

/-- `ceil(val(3*n-(n-2), 2)/2)` -/
def P12973068022296661147.Spec : Prop :=
  ∀ n, P12973068022296661147.a n = A115362 n

end A115362

/-! ## A115362.P16298826825014683515

`ceil(∑{e}[xor(n, n+1)+1, #]/2)`
-/

namespace A115362.P16298826825014683515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℚ) / 2⌉

end

end A115362.P16298826825014683515

namespace A115362

/-- `ceil(∑{e}[xor(n, n+1)+1, #]/2)` -/
def P16298826825014683515.Spec : Prop :=
  ∀ n, P16298826825014683515.a n = A115362 n

end A115362

/-! ## A115362.P11209785829898698263

`Δ[A087069(n)]`
-/

namespace A115362.P11209785829898698263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087069 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A115362.P11209785829898698263

namespace A115362

/-- `Δ[A087069(n)]` -/
def P11209785829898698263.Spec : Prop :=
  ∀ n, P11209785829898698263.a n = A115362 n

end A115362

/-! ## A115362.P8154942735955718671

`ceil(ratio[A277872(n)])`
-/

namespace A115362.P8154942735955718671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277872 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌉

end

end A115362.P8154942735955718671

namespace A115362

/-- `ceil(ratio[A277872(n)])` -/
def P8154942735955718671.Spec : Prop :=
  ∀ n, P8154942735955718671.a n = A115362 n

end A115362

/-! ## A115362.P8756000754666060819

`ceil(ratio[A303827(n)])`
-/

namespace A115362.P8756000754666060819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303827 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌉

end

end A115362.P8756000754666060819

namespace A115362

/-- `ceil(ratio[A303827(n)])` -/
def P8756000754666060819.Spec : Prop :=
  ∀ n, P8756000754666060819.a n = A115362 n

end A115362

/-! ## A115362.P7071082835114509941

`Δ[A054893(n)]+1`
-/

namespace A115362.P7071082835114509941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054893 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A115362.P7071082835114509941

namespace A115362

/-- `Δ[A054893(n)]+1` -/
def P7071082835114509941.Spec : Prop :=
  ∀ n, P7071082835114509941.a n = A115362 n

end A115362

/-! ## A115362.P2368771427325112728

`A244415(2*(n+1))`
-/

namespace A115362.P2368771427325112728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244415 (2 * (n + 1))

end

end A115362.P2368771427325112728

namespace A115362

/-- `A244415(2*(n+1))` -/
def P2368771427325112728.Spec : Prop :=
  ∀ n, P2368771427325112728.a n = A115362 n

end A115362

/-! ## A115362.P11472499544982919438

`A008619(val(n+1, 2))`
-/

namespace A115362.P11472499544982919438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (SequenceMachineLib.valuation (n + 1) 2)

end

end A115362.P11472499544982919438

namespace A115362

/-- `A008619(val(n+1, 2))` -/
def P11472499544982919438.Spec : Prop :=
  ∀ n, P11472499544982919438.a n = A115362 n

end A115362

/-! ## A115362.P8988842957683904587

`ceil(A001511(n+1)/2)`
-/

namespace A115362.P8988842957683904587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A001511 (n + 1) : ℚ) / 2⌉

end

end A115362.P8988842957683904587

namespace A115362

/-- `ceil(A001511(n+1)/2)` -/
def P8988842957683904587.Spec : Prop :=
  ∀ n, P8988842957683904587.a n = A115362 n

end A115362

/-! ## A115362.P8920387830191669706

`log2(sqrt(A234957(n+1)))+1`
-/

namespace A115362.P8920387830191669706
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Real.sqrt (A234957 (n + 1) : ℝ)) + 1

end

end A115362.P8920387830191669706

namespace A115362

/-- `log2(sqrt(A234957(n+1)))+1` -/
def P8920387830191669706.Spec : Prop :=
  ∀ n, P8920387830191669706.a n = (A115362 n : ℝ)

end A115362

/-! ## A115362.P13065712773255792763

`A046951(A006519(n+1))`
-/

namespace A115362.P13065712773255792763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (A006519 (n + 1)).toNat

end

end A115362.P13065712773255792763

namespace A115362

/-- `A046951(A006519(n+1))` -/
def P13065712773255792763.Spec : Prop :=
  ∀ n, P13065712773255792763.a n = A115362 n

end A115362

/-! ## A115362.P3949272783849109122

`A008621(A053381(n)-1)`
-/

namespace A115362.P3949272783849109122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A053381 n - 1).toNat

end

end A115362.P3949272783849109122

namespace A115362

/-- `A008621(A053381(n)-1)` -/
def P3949272783849109122.Spec : Prop :=
  ∀ n, P3949272783849109122.a n = A115362 n

end A115362

/-!
# A115363: ((1,x)-(x,x^2))^(-2) (using Riordan array notation).

The programs for A115363, the canonical program `A115363.P10062065464569452837` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115363 has offset 0).

The definition of A115363 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A115363.P1083130460691271102

`log2(ceil(2^A129501(1+n)))`
-/

namespace A115363.P1083130460691271102
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (⌈(2 : ℚ) ^ (A129501 (1 + n) : ℤ)⌉ : ℝ)

end

end A115363.P1083130460691271102

namespace A115363

/-- `log2(ceil(2^A129501(1+n)))` -/
def P1083130460691271102.Spec : Prop :=
  ∀ n, P1083130460691271102.a n = (A115363 n : ℝ)

end A115363

/-! ## A115363.P18254517469383130460

`A104117(A051537(1+n))`
-/

namespace A115363.P18254517469383130460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104117 (A051537 (1 + n)).toNat

end

end A115363.P18254517469383130460

namespace A115363

/-- `A104117(A051537(1+n))` -/
def P18254517469383130460.Spec : Prop :=
  ∀ n, P18254517469383130460.a n = A115363 n

end A115363

/-! ## A115363.P13046370479726494042

`A065334(A130540(n+1)+1)`
-/

namespace A115363.P13046370479726494042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065334 (A130540 (n + 1) + 1).toNat

end

end A115363.P13046370479726494042

namespace A115363

/-- `A065334(A130540(n+1)+1)` -/
def P13046370479726494042.Spec : Prop :=
  ∀ n, P13046370479726494042.a n = A115363 n

end A115363

/-! ## A115363.P12035009182893058105

`A100995(A143315(n+1)+1)`
-/

namespace A115363.P12035009182893058105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100995 (A143315 (n + 1) + 1).toNat

end

end A115363.P12035009182893058105

namespace A115363

/-- `A100995(A143315(n+1)+1)` -/
def P12035009182893058105.Spec : Prop :=
  ∀ n, P12035009182893058105.a n = A115363 n

end A115363

/-! ## A115363.P12529143389230263464

`A182660(4*A051537(n+1))`
-/

namespace A115363.P12529143389230263464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182660 (4 * A051537 (n + 1)).toNat

end

end A115363.P12529143389230263464

namespace A115363

/-- `A182660(4*A051537(n+1))` -/
def P12529143389230263464.Spec : Prop :=
  ∀ n, P12529143389230263464.a n = A115363 n

end A115363

/-! ## A115363.P4156406554893141170

`A037849(A129501(n+1)+9)`
-/

namespace A115363.P4156406554893141170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037849 (A129501 (n + 1) + 9).toNat

end

end A115363.P4156406554893141170

namespace A115363

/-- `A037849(A129501(n+1)+9)` -/
def P4156406554893141170.Spec : Prop :=
  ∀ n, P4156406554893141170.a n = A115363 n

end A115363

/-! ## A115363.P2745443407129973394

`A053392(A129501(n+1)+9)`
-/

namespace A115363.P2745443407129973394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053392 (A129501 (n + 1) + 9).toNat

end

end A115363.P2745443407129973394

namespace A115363

/-- `A053392(A129501(n+1)+9)` -/
def P2745443407129973394.Spec : Prop :=
  ∀ n, P2745443407129973394.a n = A115363 n

end A115363

/-! ## A115363.P14917926665255114250

`A340676(2^A126988(n+1))`
-/

namespace A115363.P14917926665255114250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340676 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A126988 (n + 1) : ℤ))).toNat

end

end A115363.P14917926665255114250

namespace A115363

/-- `A340676(2^A126988(n+1))` -/
def P14917926665255114250.Spec : Prop :=
  ∀ n, P14917926665255114250.a n = A115363 n

end A115363

/-! ## A115363.P3520292581750787608

`A037850(A129501(n+1)+30)`
-/

namespace A115363.P3520292581750787608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037850 (A129501 (n + 1) + 30).toNat

end

end A115363.P3520292581750787608

namespace A115363

/-- `A037850(A129501(n+1)+30)` -/
def P3520292581750787608.Spec : Prop :=
  ∀ n, P3520292581750787608.a n = A115363 n

end A115363

/-! ## A115363.P6154500020283781080

`A048158(66-A129501(n+1))`
-/

namespace A115363.P6154500020283781080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048158 (66 - A129501 (n + 1)).toNat

end

end A115363.P6154500020283781080

namespace A115363

/-- `A048158(66-A129501(n+1))` -/
def P6154500020283781080.Spec : Prop :=
  ∀ n, P6154500020283781080.a n = A115363 n

end A115363

/-! ## A115363.P2632684029733657713

`A115361(n)*A127170(n+1)`
-/

namespace A115363.P2632684029733657713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115361 n * A127170 (n + 1)

end

end A115363.P2632684029733657713

namespace A115363

/-- `A115361(n)*A127170(n+1)` -/
def P2632684029733657713.Spec : Prop :=
  ∀ n, P2632684029733657713.a n = A115363 n

end A115363

/-! ## A115363.P10062065464569452837

`A115361(n)*A129264(n+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A115363

/-- `A115361(n)*A129264(n+1)` -/
def P10062065464569452837.Spec : Prop :=
  ∀ n, P10062065464569452837.a n = A115363 n

theorem P10062065464569452837.correct : P10062065464569452837.Spec := by
  intro n
  simp only [A115363]

end A115363

/-! ## A115363.P12589885868423192579

`A115361(n)*A129265(n+1)`
-/

namespace A115363.P12589885868423192579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115361 n * A129265 (n + 1)

end

end A115363.P12589885868423192579

namespace A115363

/-- `A115361(n)*A129265(n+1)` -/
def P12589885868423192579.Spec : Prop :=
  ∀ n, P12589885868423192579.a n = A115363 n

end A115363

/-! ## A115363.P13408527150319731750

`A115361(n)*A129353(n+1)`
-/

namespace A115363.P13408527150319731750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115361 n * A129353 (n + 1)

end

end A115363.P13408527150319731750

namespace A115363

/-- `A115361(n)*A129353(n+1)` -/
def P13408527150319731750.Spec : Prop :=
  ∀ n, P13408527150319731750.a n = A115363 n

end A115363

/-! ## A115363.P8982535634512044898

`A115361(n)*A129501(n+1)`
-/

namespace A115363.P8982535634512044898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115361 n * A129501 (n + 1)

end

end A115363.P8982535634512044898

namespace A115363

/-- `A115361(n)*A129501(n+1)` -/
def P8982535634512044898.Spec : Prop :=
  ∀ n, P8982535634512044898.a n = A115363 n

end A115363

/-! ## A115363.P6452774164507871452

`lcm(A115358(n), A127170(n+1))`
-/

namespace A115363.P6452774164507871452
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A115358 n) (A127170 (n + 1))

end

end A115363.P6452774164507871452

namespace A115363

/-- `lcm(A115358(n), A127170(n+1))` -/
def P6452774164507871452.Spec : Prop :=
  ∀ n, (P6452774164507871452.a n : ℤ) = A115363 n

end A115363

/-! ## A115363.P11720706153794867922

`A001222(ceil(2^A129501(n+1)))`
-/

namespace A115363.P11720706153794867922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ⌈(2 : ℚ) ^ (A129501 (n + 1) : ℤ)⌉.toNat

end

end A115363.P11720706153794867922

namespace A115363

/-- `A001222(ceil(2^A129501(n+1)))` -/
def P11720706153794867922.Spec : Prop :=
  ∀ n, P11720706153794867922.a n = A115363 n

end A115363

/-!
# A115364: a(n) = A000217(A001511(n)), where A001511 is one more than the 2-adic valuation of n, and A000217(n) is the n-th triangular number, binomial(n+1, 2).

The programs for A115364, the canonical program `A115364.P11989985913028206529` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115364 has offset 1).

The definition of A115364 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000217(A001511(n+1))` (program `A115364.P11989985913028206529`, by `A115364.P11989985913028206529.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A115364.P18024479749261570361

`C(val(n+1, 2)+2, 2)`
-/

namespace A115364.P18024479749261570361
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.valuation (n + 1) 2 + 2) 2

end

end A115364.P18024479749261570361

namespace A115364

/-- `C(val(n+1, 2)+2, 2)` -/
def P18024479749261570361.Spec : Prop :=
  ∀ n, (P18024479749261570361.a n : ℤ) = A115364 (n + 1)

end A115364

/-! ## A115364.P7655832784862358185

`C(A001511(n+1)+1, 2)`
-/

namespace A115364.P7655832784862358185
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A001511 (n + 1) + 1).toNat 2

end

end A115364.P7655832784862358185

namespace A115364

/-- `C(A001511(n+1)+1, 2)` -/
def P7655832784862358185.Spec : Prop :=
  ∀ n, (P7655832784862358185.a n : ℤ) = A115364 (n + 1)

end A115364

/-! ## A115364.P10249448894190538582

`C(A007814(n+1)+2, 2)`
-/

namespace A115364.P10249448894190538582
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A007814 (n + 1) + 2).toNat 2

end

end A115364.P10249448894190538582

namespace A115364

/-- `C(A007814(n+1)+2, 2)` -/
def P10249448894190538582.Spec : Prop :=
  ∀ n, (P10249448894190538582.a n : ℤ) = A115364 (n + 1)

end A115364

/-! ## A115364.P11989985913028206529

`A000217(A001511(n+1))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A115364

/-- `A000217(A001511(n+1))` -/
def P11989985913028206529.Spec : Prop :=
  ∀ n, P11989985913028206529.a n = A115364 (n + 1)

theorem P11989985913028206529.correct : P11989985913028206529.Spec := by
  intro n
  simp only [A115364, Nat.add_sub_cancel]

end A115364

/-! ## A115364.P16903034114615851087

`1/2+1/2*∑{d}[n+1, A069517(#)*A000005(#)]`
-/

namespace A115364.P16903034114615851087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 + (1 : ℚ) / 2 * ((∑ d ∈ Nat.divisors (f1 n), A069517 d * A000005 d : ℤ) : ℚ)

end

end A115364.P16903034114615851087

namespace A115364

/-- `1/2+1/2*∑{d}[n+1, A069517(#)*A000005(#)]` -/
def P16903034114615851087.Spec : Prop :=
  ∀ n, P16903034114615851087.a n = (A115364 (n + 1) : ℚ)

end A115364

/-! ## A115364.P13594117223920986018

`val(n+1, 2)+1-(n%2-(a(floor(n/2))+1)*n%2)` with `a(0)=1`
-/

namespace A115364.P13594117223920986018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.valuation (n + 1) 2 + 1 : ℤ) - (((n % 2 : ℕ) : ℤ) - (a ⌊(n : ℚ) / 2⌋.toNat + 1) * ((n % 2 : ℕ) : ℤ))

end

end A115364.P13594117223920986018

namespace A115364

/-- `val(n+1, 2)+1-(n%2-(a(floor(n/2))+1)*n%2)` -/
def P13594117223920986018.Spec : Prop :=
  ∀ n, P13594117223920986018.a n = A115364 (n + 1)

end A115364

/-! ## A115364.P12572354791946439242

`C(A085058(n), 2)`
-/

namespace A115364.P12572354791946439242
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A085058 n).toNat 2

end

end A115364.P12572354791946439242

namespace A115364

/-- `C(A085058(n), 2)` -/
def P12572354791946439242.Spec : Prop :=
  ∀ n, (P12572354791946439242.a n : ℤ) = A115364 (n + 1)

end A115364

/-! ## A115364.P5942234304325264681

`A025731(val(n+1, 2))`
-/

namespace A115364.P5942234304325264681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025731 (SequenceMachineLib.valuation (n + 1) 2)

end

end A115364.P5942234304325264681

namespace A115364

/-- `A025731(val(n+1, 2))` -/
def P5942234304325264681.Spec : Prop :=
  ∀ n, P5942234304325264681.a n = A115364 (n + 1)

end A115364

/-! ## A115364.P265169735321032157

`A025738(val(n+1, 2))`
-/

namespace A115364.P265169735321032157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025738 (SequenceMachineLib.valuation (n + 1) 2)

end

end A115364.P265169735321032157

namespace A115364

/-- `A025738(val(n+1, 2))` -/
def P265169735321032157.Spec : Prop :=
  ∀ n, P265169735321032157.a n = A115364 (n + 1)

end A115364

/-! ## A115364.P6451678846843467968

`A025747(val(n+1, 2))`
-/

namespace A115364.P6451678846843467968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025747 (SequenceMachineLib.valuation (n + 1) 2)

end

end A115364.P6451678846843467968

namespace A115364

/-- `A025747(val(n+1, 2))` -/
def P6451678846843467968.Spec : Prop :=
  ∀ n, P6451678846843467968.a n = A115364 (n + 1)

end A115364

/-! ## A115364.P9349932271037919848

`C(A089080(n+2), 2)`
-/

namespace A115364.P9349932271037919848
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A089080 (n + 2)).toNat 2

end

end A115364.P9349932271037919848

namespace A115364

/-- `C(A089080(n+2), 2)` -/
def P9349932271037919848.Spec : Prop :=
  ∀ n, (P9349932271037919848.a n : ℤ) = A115364 (n + 1)

end A115364

/-! ## A115364.P16304292724086971173

`A344985(xor(n, n+1))`
-/

namespace A115364.P16304292724086971173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344985 (Nat.xor n (n + 1))

end

end A115364.P16304292724086971173

namespace A115364

/-- `A344985(xor(n, n+1))` -/
def P16304292724086971173.Spec : Prop :=
  ∀ n, P16304292724086971173.a n = A115364 (n + 1)

end A115364

/-! ## A115364.P3167539062736137970

`∑{d}[n+1, A104117(#)]`
-/

namespace A115364.P3167539062736137970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A104117 d

end

end A115364.P3167539062736137970

namespace A115364

/-- `∑{d}[n+1, A104117(#)]` -/
def P3167539062736137970.Spec : Prop :=
  ∀ n, P3167539062736137970.a n = A115364 (n + 1)

end A115364

/-! ## A115364.P8639069587160850918

`A000217(val(n+1, 2)+1)`
-/

namespace A115364.P8639069587160850918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (SequenceMachineLib.valuation (n + 1) 2 + 1)

end

end A115364.P8639069587160850918

namespace A115364

/-- `A000217(val(n+1, 2)+1)` -/
def P8639069587160850918.Spec : Prop :=
  ∀ n, P8639069587160850918.a n = A115364 (n + 1)

end A115364

/-! ## A115364.P10397156106863967368

`sqrt(A000537(val(2*(n+1), 2)))`
-/

namespace A115364.P10397156106863967368
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A000537 (SequenceMachineLib.valuation (2 * (n + 1)) 2) : ℝ)

end

end A115364.P10397156106863967368

namespace A115364

/-- `sqrt(A000537(val(2*(n+1), 2)))` -/
def P10397156106863967368.Spec : Prop :=
  ∀ n, P10397156106863967368.a n = (A115364 (n + 1) : ℝ)

end A115364

/-! ## A115364.P5572512200912926381

`A007425(and(n, -or(1, n+1))+1)`
-/

namespace A115364.P5572512200912926381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007425 (Int.land (n : ℤ) (-(Nat.lor 1 (n + 1) : ℤ)) + 1).toNat

end

end A115364.P5572512200912926381

namespace A115364

/-- `A007425(and(n, -or(1, n+1))+1)` -/
def P5572512200912926381.Spec : Prop :=
  ∀ n, P5572512200912926381.a n = A115364 (n + 1)

end A115364

/-! ## A115364.P3519031969904056627

`A025796(A059132(n))`
-/

namespace A115364.P3519031969904056627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025796 (A059132 n).toNat

end

end A115364.P3519031969904056627

namespace A115364

/-- `A025796(A059132(n))` -/
def P3519031969904056627.Spec : Prop :=
  ∀ n, P3519031969904056627.a n = A115364 (n + 1)

end A115364

/-! ## A115364.P2598354537083660654

`A071018(A135481(n))`
-/

namespace A115364.P2598354537083660654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071018 (A135481 n).toNat

end

end A115364.P2598354537083660654

namespace A115364

/-- `A071018(A135481(n))` -/
def P2598354537083660654.Spec : Prop :=
  ∀ n, P2598354537083660654.a n = A115364 (n + 1)

end A115364

/-! ## A115364.P7952707036939272797

`A008805(A037227(n+1))`
-/

namespace A115364.P7952707036939272797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008805 (A037227 (n + 1)).toNat

end

end A115364.P7952707036939272797

namespace A115364

/-- `A008805(A037227(n+1))` -/
def P7952707036939272797.Spec : Prop :=
  ∀ n, P7952707036939272797.a n = A115364 (n + 1)

end A115364

/-! ## A115364.P9883421660562348388

`A066446(A171977(n+1))`
-/

namespace A115364.P9883421660562348388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066446 (A171977 (n + 1)).toNat

end

end A115364.P9883421660562348388

namespace A115364

/-- `A066446(A171977(n+1))` -/
def P9883421660562348388.Spec : Prop :=
  ∀ n, P9883421660562348388.a n = A115364 (n + 1)

end A115364

/-!
# A115366: a(n) = the number of values of k <= 10^n such that sqrt(k*(k+1)*(k+2)*(k+3)+1) is prime.

The programs for A115366, there is no canonical definition to state claims against.
-/

/-! ## A115366.P10006942755302753657

`Δ[record[A061395(A116952(n))]]`
-/

namespace A115366.P10006942755302753657
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A116952 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A115366.P10006942755302753657

/-!
# A115367: Row sums of correlation triangle for Fredholm-Rueppel sequence A036987.

The programs for A115367, the canonical program `A115367.P360809415840426719` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115367 has offset 0).

The definition of A115367 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4038 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A115367.P360809415840426719

`A159981(n+1)+a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A115367

/-- `A159981(n+1)+a(n-2)` -/
def P360809415840426719.Spec : Prop :=
  ∀ n, P360809415840426719.a n = A115367 n

theorem P360809415840426719.correct : P360809415840426719.Spec := by
  intro n
  simp only [A115367]

end A115367

/-! ## A115367.P12428188466244674118

`A073267(n+2)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A115367.P12428188466244674118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A073267 (n + 2) + a (n - 2)

end

end A115367.P12428188466244674118

namespace A115367

/-- `A073267(n+2)+a(n-2)` -/
def P12428188466244674118.Spec : Prop :=
  ∀ n, P12428188466244674118.a n = A115367 n

end A115367

/-! ## A115367.P5808156745844772085

`a(n-2)+record[A097331(n)]%4` with `a(0)=1, a(1)=2`
-/

namespace A115367.P5808156745844772085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097331 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 4

end

end A115367.P5808156745844772085

namespace A115367

/-- `a(n-2)+record[A097331(n)]%4` -/
def P5808156745844772085.Spec : Prop :=
  ∀ n, P5808156745844772085.a n = A115367 n

end A115367

/-! ## A115367.P2575216198092510785

`a(n-2)+and(3, record[A126120(n)])` with `a(0)=1, a(1)=2`
-/

namespace A115367.P2575216198092510785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126120 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + Int.land 3 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A115367.P2575216198092510785

namespace A115367

/-- `a(n-2)+and(3, record[A126120(n)])` -/
def P2575216198092510785.Spec : Prop :=
  ∀ n, P2575216198092510785.a n = A115367 n

end A115367

/-! ## A115367.P11117622600868897260

`a(n-2)+and(3, A000108(n+1))` with `a(0)=1, a(1)=2`
-/

namespace A115367.P11117622600868897260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + Int.land 3 (A000108 (n + 1))

end

end A115367.P11117622600868897260

namespace A115367

/-- `a(n-2)+and(3, A000108(n+1))` -/
def P11117622600868897260.Spec : Prop :=
  ∀ n, P11117622600868897260.a n = A115367 n

end A115367

/-!
# A115375: <h[d,d],s[d,d]*s[d,d]*s[d,d]> where h[d,d] is a homogeneous symmetric function, s[d,d] is a Schur function indexed by two parts, * represents the Kronecker product and <, > is the standard scalar product on symmetric functions.

The programs for A115375, the canonical program `A115375.P1075104176695142810` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115375 has offset 0).

The definition of A115375 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A115375.P1075104176695142810

`ogf((1-x^2+x^4)/(1-x-4x^2+3x^3+7x^4-2x^5-8x^6-2x^7+7x^8+3x^9-4x^10-x^11+x^12))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115375

/-- `ogf((1-x^2+x^4)/(1-x-4x^2+3x^3+7x^4-2x^5-8x^6-2x^7+7x^8+3x^9-4x^10-x^11+x^12))` -/
def P1075104176695142810.Spec : Prop :=
  ∀ n, P1075104176695142810.a n = A115375 n

theorem P1075104176695142810.correct : P1075104176695142810.Spec := by
  intro n
  simp only [A115375]

end A115375

/-! ## A115375.P13888734486623221529

`A162344(A238549(n+1)-n)`
-/

namespace A115375.P13888734486623221529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162344 (A238549 (n + 1) - (n : ℤ)).toNat

end

end A115375.P13888734486623221529

namespace A115375

/-- `A162344(A238549(n+1)-n)` -/
def P13888734486623221529.Spec : Prop :=
  ∀ n, P13888734486623221529.a n = A115375 n

end A115375

/-!
# A115376: <h[d+1,d-1],s[d,d]*s[d,d]*s[d,d]> where h[d+1,d-1] is a homogeneous symmetric function, s[d,d] is a Schur function indexed by two parts, * represents the Kronecker product and <, > is the standard scalar product on symmetric functions.

The programs for A115376, the canonical program `A115376.P5529254177132081957` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115376 has offset 2).

The definition of A115376 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A115376.P5529254177132081957

`ogf(1/(1-x-4x^2+3x^3+7x^4-2x^5-8x^6-2x^7+7x^8+3x^9-4x^10-x^11+x^12))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115376

/-- `ogf(1/(1-x-4x^2+3x^3+7x^4-2x^5-8x^6-2x^7+7x^8+3x^9-4x^10-x^11+x^12))` -/
def P5529254177132081957.Spec : Prop :=
  ∀ n, P5529254177132081957.a n = A115376 (n + 2)

theorem P5529254177132081957.correct : P5529254177132081957.Spec := by
  intro n
  simp only [A115376, Nat.add_sub_cancel]

end A115376

/-! ## A115376.P8028506468420862594

`∑[∑[A165188(n+1)-a(n-1)]]` with `a(0)=1`
-/

namespace A115376.P8028506468420862594
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A165188 (n + 1) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115376.P8028506468420862594

namespace A115376

/-- `∑[∑[A165188(n+1)-a(n-1)]]` -/
def P8028506468420862594.Spec : Prop :=
  ∀ n, P8028506468420862594.a n = A115376 (n + 2)

end A115376

/-! ## A115376.P11618370717279130709

`∑[A216172(A052938(n+1))]`
-/

namespace A115376.P11618370717279130709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216172 (A052938 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115376.P11618370717279130709

namespace A115376

/-- `∑[A216172(A052938(n+1))]` -/
def P11618370717279130709.Spec : Prop :=
  ∀ n, P11618370717279130709.a n = A115376 (n + 2)

end A115376

/-! ## A115376.P10984138708749241010

`∑[A216172(A028242(n)+2)]`
-/

namespace A115376.P10984138708749241010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216172 (A028242 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115376.P10984138708749241010

namespace A115376

/-- `∑[A216172(A028242(n)+2)]` -/
def P10984138708749241010.Spec : Prop :=
  ∀ n, P10984138708749241010.a n = A115376 (n + 2)

end A115376

/-! ## A115376.P15621921497637441268

`∑[A216172(A020705(n)-A052938(n))]`
-/

namespace A115376.P15621921497637441268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216172 (A020705 n - A052938 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115376.P15621921497637441268

namespace A115376

/-- `∑[A216172(A020705(n)-A052938(n))]` -/
def P15621921497637441268.Spec : Prop :=
  ∀ n, P15621921497637441268.a n = A115376 (n + 2)

end A115376

/-! ## A115376.P3562874983331916911

`A115375(n+2)-A266769(n+2)`
-/

namespace A115376.P3562874983331916911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115375 (n + 2) - A266769 (n + 2)

end

end A115376.P3562874983331916911

namespace A115376

/-- `A115375(n+2)-A266769(n+2)` -/
def P3562874983331916911.Spec : Prop :=
  ∀ n, P3562874983331916911.a n = A115376 (n + 2)

/-- Found by the tactic `common_recurrence`. -/
theorem P3562874983331916911.correct : P3562874983331916911.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A115376, Nat.add_sub_cancel, A115376.P3562874983331916911.a, A115376.P5529254177132081957.a, A115375, A115375.P1075104176695142810.a, A266769, A266769.P10332270993305587785.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -1, -4, 3, 7, -2, -8, -2, 7, 3, -4, -1, 1] [1] [1, -1, -4, 3, 7, -2, -8, -2, 7, 3, -4, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [1] [1, -1, -2, 1, 2, 1, -2, -1, 1] [1, 0, -2, 0, 1] [1, -1, -4, 3, 7, -2, -8, -2, 7, 3, -4, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [1, 0, -1, 0, 1] [1, -1, -4, 3, 7, -2, -8, -2, 7, 3, -4, -1, 1] [1] [1, -1, -4, 3, 7, -2, -8, -2, 7, 3, -4, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A115376

/-! ## A115376.P6660989863626239799

`∑[A216172(A028242(A020705(n)))]`
-/

namespace A115376.P6660989863626239799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216172 (A028242 (A020705 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115376.P6660989863626239799

namespace A115376

/-- `∑[A216172(A028242(A020705(n)))]` -/
def P6660989863626239799.Spec : Prop :=
  ∀ n, P6660989863626239799.a n = A115376 (n + 2)

end A115376

/-!
# A115378: a(n) = number of positive integers k < n such that n XOR k = (n+k).

The programs for A115378, the canonical program `A115378.P14874640245619376635` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115378 has offset 1).

The definition of A115378 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A115378.P11564637818395250528

`2^A080791(n+1)-1`
-/

namespace A115378.P11564637818395250528
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A080791 (n + 1) : ℤ) - 1

end

end A115378.P11564637818395250528

namespace A115378

/-- `2^A080791(n+1)-1` -/
def P11564637818395250528.Spec : Prop :=
  ∀ n, P11564637818395250528.a n = (A115378 (n + 1) : ℚ)

end A115378

/-! ## A115378.P14874640245619376635

`A080100(n+1)-1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A115378

/-- `A080100(n+1)-1` -/
def P14874640245619376635.Spec : Prop :=
  ∀ n, P14874640245619376635.a n = A115378 (n + 1)

theorem P14874640245619376635.correct : P14874640245619376635.Spec := by
  intro n
  simp only [A115378, Nat.add_sub_cancel]

end A115378

/-! ## A115378.P13993089779629277740

`∏[a(floor((n-1)/2))/a(n-1)]-1` with `a(0)=1, a(1)=2`
-/

namespace A115378.P13993089779629277740
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - 1

end

end A115378.P13993089779629277740

namespace A115378

/-- `∏[a(floor((n-1)/2))/a(n-1)]-1` -/
def P13993089779629277740.Spec : Prop :=
  ∀ n, P13993089779629277740.a n = (A115378 (n + 1) : ℚ)

end A115378

/-! ## A115378.P9012594537596547572

`Δ[A325103(n)]`
-/

namespace A115378.P9012594537596547572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325103 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A115378.P9012594537596547572

namespace A115378

/-- `Δ[A325103(n)]` -/
def P9012594537596547572.Spec : Prop :=
  ∀ n, P9012594537596547572.a n = A115378 (n + 1)

end A115378

/-! ## A115378.P16480404002373178232

`floor(A135540(n+1)/2)`
-/

namespace A115378.P16480404002373178232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A135540 (n + 1) : ℚ) / 2⌋

end

end A115378.P16480404002373178232

namespace A115378

/-- `floor(A135540(n+1)/2)` -/
def P16480404002373178232.Spec : Prop :=
  ∀ n, P16480404002373178232.a n = A115378 (n + 1)

end A115378

/-! ## A115378.P6936605801881741612

`A267584(n+1)/2-1`
-/

namespace A115378.P6936605801881741612
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267584 (n + 1) : ℚ) / 2 - 1

end

end A115378.P6936605801881741612

namespace A115378

/-- `A267584(n+1)/2-1` -/
def P6936605801881741612.Spec : Prop :=
  ∀ n, P6936605801881741612.a n = (A115378 (n + 1) : ℚ)

end A115378

/-! ## A115378.P6072579141531261692

`2^A023416(n+1)-1`
-/

namespace A115378.P6072579141531261692
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A023416 (n + 1) : ℤ) - 1

end

end A115378.P6072579141531261692

namespace A115378

/-- `2^A023416(n+1)-1` -/
def P6072579141531261692.Spec : Prop :=
  ∀ n, P6072579141531261692.a n = (A115378 (n + 1) : ℚ)

end A115378

/-! ## A115378.P6217712458104958849

`A000225(A023416(n+1))`
-/

namespace A115378.P6217712458104958849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (A023416 (n + 1)).toNat

end

end A115378.P6217712458104958849

namespace A115378

/-- `A000225(A023416(n+1))` -/
def P6217712458104958849.Spec : Prop :=
  ∀ n, P6217712458104958849.a n = A115378 (n + 1)

end A115378

/-! ## A115378.P12776432293261539155

`A038573(A035327(n+1))`
-/

namespace A115378.P12776432293261539155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038573 (A035327 (n + 1)).toNat

end

end A115378.P12776432293261539155

namespace A115378

/-- `A038573(A035327(n+1))` -/
def P12776432293261539155.Spec : Prop :=
  ∀ n, P12776432293261539155.a n = A115378 (n + 1)

end A115378

/-! ## A115378.P10822933493837571050

`A003817(A175946(n+1))`
-/

namespace A115378.P10822933493837571050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003817 (A175946 (n + 1)).toNat

end

end A115378.P10822933493837571050

namespace A115378

/-- `A003817(A175946(n+1))` -/
def P10822933493837571050.Spec : Prop :=
  ∀ n, P10822933493837571050.a n = A115378 (n + 1)

end A115378

/-! ## A115378.P6515599950453555962

`A175946(A073137(n+1))`
-/

namespace A115378.P6515599950453555962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175946 (A073137 (n + 1)).toNat

end

end A115378.P6515599950453555962

namespace A115378

/-- `A175946(A073137(n+1))` -/
def P6515599950453555962.Spec : Prop :=
  ∀ n, P6515599950453555962.a n = A115378 (n + 1)

end A115378

/-! ## A115378.P5305394393350996139

`A000079(A080791(n+1))-1`
-/

namespace A115378.P5305394393350996139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A080791 (n + 1)).toNat - 1

end

end A115378.P5305394393350996139

namespace A115378

/-- `A000079(A080791(n+1))-1` -/
def P5305394393350996139.Spec : Prop :=
  ∀ n, P5305394393350996139.a n = A115378 (n + 1)

end A115378

/-! ## A115378.P16839706309122084036

`A011782(A290251(n+1))-1`
-/

namespace A115378.P16839706309122084036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A290251 (n + 1)).toNat - 1

end

end A115378.P16839706309122084036

namespace A115378

/-- `A011782(A290251(n+1))-1` -/
def P16839706309122084036.Spec : Prop :=
  ∀ n, P16839706309122084036.a n = A115378 (n + 1)

end A115378

/-! ## A115378.P15435180612339802776

`A325103(n+1)-A325103(n)`
-/

namespace A115378.P15435180612339802776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325103 (n + 1) - A325103 n

end

end A115378.P15435180612339802776

namespace A115378

/-- `A325103(n+1)-A325103(n)` -/
def P15435180612339802776.Spec : Prop :=
  ∀ n, P15435180612339802776.a n = A115378 (n + 1)

end A115378

/-! ## A115378.P12267510035644760785

`A135542(n+1)-A087808(n+1)`
-/

namespace A115378.P12267510035644760785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135542 (n + 1) - A087808 (n + 1)

end

end A115378.P12267510035644760785

namespace A115378

/-- `A135542(n+1)-A087808(n+1)` -/
def P12267510035644760785.Spec : Prop :=
  ∀ n, P12267510035644760785.a n = A115378 (n + 1)

end A115378

/-! ## A115378.P18290599948572357621

`A006257(A073137(n+1-A006257(n+1)))`
-/

namespace A115378.P18290599948572357621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 (A073137 ((n + 1 : ℤ) - A006257 (n + 1)).toNat).toNat

end

end A115378.P18290599948572357621

namespace A115378

/-- `A006257(A073137(n+1-A006257(n+1)))` -/
def P18290599948572357621.Spec : Prop :=
  ∀ n, P18290599948572357621.a n = A115378 (n + 1)

end A115378

/-! ## A115378.P17249038795134702308

`Δ[A268514(n)]-1`
-/

namespace A115378.P17249038795134702308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268514 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A115378.P17249038795134702308

namespace A115378

/-- `Δ[A268514(n)]-1` -/
def P17249038795134702308.Spec : Prop :=
  ∀ n, P17249038795134702308.a n = A115378 (n + 1)

end A115378

/-! ## A115378.P15930797201353873407

`Δ[A325102(n)]/2`
-/

namespace A115378.P15930797201353873407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325102 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 2

end

end A115378.P15930797201353873407

namespace A115378

/-- `Δ[A325102(n)]/2` -/
def P15930797201353873407.Spec : Prop :=
  ∀ n, P15930797201353873407.a n = (A115378 (n + 1) : ℚ)

end A115378

/-! ## A115378.P6881454854047109677

`n-Δ[A325104(n)]`
-/

namespace A115378.P6881454854047109677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325104 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (f1 (n + 1) - f1 n)

end

end A115378.P6881454854047109677

namespace A115378

/-- `n-Δ[A325104(n)]` -/
def P6881454854047109677.Spec : Prop :=
  ∀ n, P6881454854047109677.a n = A115378 (n + 1)

end A115378

/-! ## A115378.P5058401224021973217

`sqrt(A309074(n+1))-1`
-/

namespace A115378.P5058401224021973217
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A309074 (n + 1) : ℝ) - 1

end

end A115378.P5058401224021973217

namespace A115378

/-- `sqrt(A309074(n+1))-1` -/
def P5058401224021973217.Spec : Prop :=
  ∀ n, P5058401224021973217.a n = (A115378 (n + 1) : ℝ)

end A115378

/-!
# A115379: Number of positive integers k < n such that n XOR k < n and gcd(n,k) is odd.

The programs for A115379, the canonical program `A115379.P13594765390789857135` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115379 has offset 0).

The definition of A115379 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A115379.P13594765390789857135

`n-A053644(lcm(2, n))%(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A115379

/-- `n-A053644(lcm(2, n))%(n+1)` -/
def P13594765390789857135.Spec : Prop :=
  ∀ n, P13594765390789857135.a n = A115379 n

theorem P13594765390789857135.correct : P13594765390789857135.Spec := by
  intro n
  simp only [A115379]

end A115379

/-! ## A115379.P16826403048507160531

`A164089((2*n+1)*gcd(2, n+1))`
-/

namespace A115379.P16826403048507160531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164089 ((2 * n + 1) * Nat.gcd 2 (n + 1))

end

end A115379.P16826403048507160531

namespace A115379

/-- `A164089((2*n+1)*gcd(2, n+1))` -/
def P16826403048507160531.Spec : Prop :=
  ∀ n, P16826403048507160531.a n = A115379 n

end A115379

/-! ## A115379.P4629503974627261631

`floor(A006257(n)*(col(1+n%2)+1)/2)`
-/

namespace A115379.P4629503974627261631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006257 n * (SequenceMachineLib.triCol (1 + n % 2) + 1 : ℤ) : ℚ) / 2⌋

end

end A115379.P4629503974627261631

namespace A115379

/-- `floor(A006257(n)*(col(1+n%2)+1)/2)` -/
def P4629503974627261631.Spec : Prop :=
  ∀ n, P4629503974627261631.a n = A115379 n

end A115379

/-! ## A115379.P9658411958745586751

`floor(A006257(n)/A040001(n))`
-/

namespace A115379.P9658411958745586751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006257 n : ℚ) / (A040001 n : ℚ)⌋

end

end A115379.P9658411958745586751

namespace A115379

/-- `floor(A006257(n)/A040001(n))` -/
def P9658411958745586751.Spec : Prop :=
  ∀ n, P9658411958745586751.a n = A115379 n

end A115379

/-! ## A115379.P15664072055217736599

`floor(A006257(n)/A000034(n+1))`
-/

namespace A115379.P15664072055217736599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006257 n : ℚ) / (A000034 (n + 1) : ℚ)⌋

end

end A115379.P15664072055217736599

namespace A115379

/-- `floor(A006257(n)/A000034(n+1))` -/
def P15664072055217736599.Spec : Prop :=
  ∀ n, P15664072055217736599.a n = A115379 n

end A115379

/-! ## A115379.P15923760032467926021

`floor(A000034(n)/2*A006257(n))`
-/

namespace A115379.P15923760032467926021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000034 n : ℚ) / 2 * (A006257 n : ℚ)⌋

end

end A115379.P15923760032467926021

namespace A115379

/-- `floor(A000034(n)/2*A006257(n))` -/
def P15923760032467926021.Spec : Prop :=
  ∀ n, P15923760032467926021.a n = A115379 n

end A115379

/-! ## A115379.P5122931212439544218

`A391588(n+1)%A114752(n+1)`
-/

namespace A115379.P5122931212439544218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A391588 (n + 1)) (A114752 (n + 1))

end

end A115379.P5122931212439544218

namespace A115379

/-- `A391588(n+1)%A114752(n+1)` -/
def P5122931212439544218.Spec : Prop :=
  ∀ n, P5122931212439544218.a n = A115379 n

end A115379

/-! ## A115379.P2878375578332894540

`A053645((2*n)%A195161(n+1)+1)`
-/

namespace A115379.P2878375578332894540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053645 (Int.tmod (2 * n : ℤ) (A195161 (n + 1)) + 1).toNat

end

end A115379.P2878375578332894540

namespace A115379

/-- `A053645((2*n)%A195161(n+1)+1)` -/
def P2878375578332894540.Spec : Prop :=
  ∀ n, P2878375578332894540.a n = A115379 n

end A115379

/-! ## A115379.P12047626611188999372

`A006257(n)-A006257(A142150(n))`
-/

namespace A115379.P12047626611188999372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 n - A006257 (A142150 n).toNat

end

end A115379.P12047626611188999372

namespace A115379

/-- `A006257(n)-A006257(A142150(n))` -/
def P12047626611188999372.Spec : Prop :=
  ∀ n, P12047626611188999372.a n = A115379 n

end A115379

/-! ## A115379.P4989645297166953338

`A004526(lcm(A006257(n), A280193(n+1)))`
-/

namespace A115379.P4989645297166953338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (Int.lcm (A006257 n) (A280193 (n + 1)))

end

end A115379.P4989645297166953338

namespace A115379

/-- `A004526(lcm(A006257(n), A280193(n+1)))` -/
def P4989645297166953338.Spec : Prop :=
  ∀ n, P4989645297166953338.a n = A115379 n

end A115379

/-! ## A115379.P18185505373171577358

`A006257(n)-A006257(n-A026741(n))`
-/

namespace A115379.P18185505373171577358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 n - A006257 ((n : ℤ) - A026741 n).toNat

end

end A115379.P18185505373171577358

namespace A115379

/-- `A006257(n)-A006257(n-A026741(n))` -/
def P18185505373171577358.Spec : Prop :=
  ∀ n, P18185505373171577358.a n = A115379 n

end A115379

/-! ## A115379.P17452146833471562155

`A053645(2*n+1)-A053645(A093178(n+1))`
-/

namespace A115379.P17452146833471562155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053645 (2 * n + 1) - A053645 (A093178 (n + 1)).toNat

end

end A115379.P17452146833471562155

namespace A115379

/-- `A053645(2*n+1)-A053645(A093178(n+1))` -/
def P17452146833471562155.Spec : Prop :=
  ∀ n, P17452146833471562155.a n = A115379 n

end A115379

/-! ## A115379.P9793314560689897303

`A002265(A006257(2*n+1)*A176895(2*n))`
-/

namespace A115379.P9793314560689897303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A006257 (2 * n + 1) * A176895 (2 * n)).toNat

end

end A115379.P9793314560689897303

namespace A115379

/-- `A002265(A006257(2*n+1)*A176895(2*n))` -/
def P9793314560689897303.Spec : Prop :=
  ∀ n, P9793314560689897303.a n = A115379 n

end A115379

/-! ## A115379.P3510096035238319475

`A006257(n)-A000035(n+1)*A053645(n+1)`
-/

namespace A115379.P3510096035238319475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 n - A000035 (n + 1) * A053645 (n + 1)

end

end A115379.P3510096035238319475

namespace A115379

/-- `A006257(n)-A000035(n+1)*A053645(n+1)` -/
def P3510096035238319475.Spec : Prop :=
  ∀ n, P3510096035238319475.a n = A115379 n

end A115379

/-!
# A115381: Correlation triangle for Fredholm-Rueppel sequence A036987.

The programs for A115381, there is no canonical definition to state claims against.
-/

/-! ## A115381.P10730140530783454221

`A115382(n)-A086016(A098361(n)*A115382(n))`
-/

namespace A115381.P10730140530783454221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115382 n - A086016 (A098361 n * A115382 n).toNat

end

end A115381.P10730140530783454221

/-! ## A115381.P12559688272601537398

`A115382(n)-A086016(A098361(n))`
-/

namespace A115381.P12559688272601537398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115382 n - A086016 (A098361 n).toNat

end

end A115381.P12559688272601537398

/-! ## A115381.P15192377083711054976

`A115382(n)%A107822(A068609(n))`
-/

namespace A115381.P15192377083711054976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A115382 n) (A107822 (A068609 n).toNat)

end

end A115381.P15192377083711054976

/-! ## A115381.P4488466796422184766

`C(A115382(n), A337135(A194436(3*(n+1))))`
-/

namespace A115381.P4488466796422184766
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A115382 n).toNat (A337135 (A194436 (3 * (n + 1))).toNat).toNat

end

end A115381.P4488466796422184766

/-! ## A115381.P14854606809847571589

`A115382(n)-A135133(A359902(3*n+5))`
-/

namespace A115381.P14854606809847571589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115382 n - A135133 (A359902 (3 * n + 5)).toNat

end

end A115381.P14854606809847571589

/-!
# A115382: Correlation triangle for Thue-Morse sequence A010060(n+1).

The programs for A115382, there is no canonical definition to state claims against.
-/

/-! ## A115382.P17152709674684844564

`A115381(n)+A086016(A098361(n))`
-/

namespace A115382.P17152709674684844564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115381 n + A086016 (A098361 n).toNat

end

end A115382.P17152709674684844564

/-! ## A115382.P5950171752992540448

`gcd(A086016(A109297(n+1)), A115381(n))`
-/

namespace A115382.P5950171752992540448
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A086016 (A109297 (n + 1)).toNat) (A115381 n)

end

end A115382.P5950171752992540448

/-! ## A115382.P1666873542550910846

`A115381(n)^A115381(A181735(n+3))`
-/

namespace A115382.P1666873542550910846
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115381 n : ℚ) ^ (A115381 (A181735 (n + 3)).toNat : ℤ)

end

end A115382.P1666873542550910846

/-! ## A115382.P4913362961222932884

`C(A115381(n), A115381(A181735(n+1)²))`
-/

namespace A115382.P4913362961222932884
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A115381 n).toNat (A115381 (A181735 (n + 1) ^ 2).toNat).toNat

end

end A115382.P4913362961222932884

/-! ## A115382.P17670787524220688302

`A115381(n)^A115381(A098361(2*n+1))`
-/

namespace A115382.P17670787524220688302
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115381 n : ℚ) ^ (A115381 (A098361 (2 * n + 1)).toNat : ℤ)

end

end A115382.P17670787524220688302

/-!
# A115383: Row sums of Thue-Morse correlation triangle A115382.

The programs for A115383, the canonical program `A115383.P1316295009492459439` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115383 has offset 0).

The definition of A115383 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4308 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A115383.P1316295009492459439

`A108804(n+2)+a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A115383

/-- `A108804(n+2)+a(n-2)` -/
def P1316295009492459439.Spec : Prop :=
  ∀ n, P1316295009492459439.a n = A115383 n

theorem P1316295009492459439.correct : P1316295009492459439.Spec := by
  intro n
  simp only [A115383]

end A115383

/-!
# A115384: Partial sums of Thue-Morse numbers A010060.

The programs for A115384, the canonical program `A115384.P10033913726558094609` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115384 has offset 0).

The definition of A115384 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A115384.P11107582128979516106

`n+1-A159481(n)`
-/

namespace A115384.P11107582128979516106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A159481 n

end

end A115384.P11107582128979516106

namespace A115384

/-- `n+1-A159481(n)` -/
def P11107582128979516106.Spec : Prop :=
  ∀ n, P11107582128979516106.a n = A115384 n

end A115384

/-! ## A115384.P3242892249032571683

`A026430(n+1)-n-1`
-/

namespace A115384.P3242892249032571683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026430 (n + 1) - (n : ℤ) - 1

end

end A115384.P3242892249032571683

namespace A115384

/-- `A026430(n+1)-n-1` -/
def P3242892249032571683.Spec : Prop :=
  ∀ n, P3242892249032571683.a n = A115384 n

end A115384

/-! ## A115384.P10033913726558094609

`floor((n+1)/2)+(1+(-1)^n)*(1-(-1)^A000120(n))/4`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A115384

/-- `floor((n+1)/2)+(1+(-1)^n)*(1-(-1)^A000120(n))/4` -/
def P10033913726558094609.Spec : Prop :=
  ∀ n, P10033913726558094609.a n = (A115384 n : ℚ)

end A115384

/-! ## A115384.P3190871906170110217

`fp[comp[xor(n, 2*n)]]`
-/

namespace A115384.P3190871906170110217
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A115384.P3190871906170110217

namespace A115384

/-- `fp[comp[xor(n, 2*n)]]` -/
def P3190871906170110217.Spec : Prop :=
  ∀ n, (P3190871906170110217.a n : ℤ) = A115384 n

end A115384

/-! ## A115384.P11312563986502060778

`∑[char[comp[xor(2*n, n)]]]`
-/

namespace A115384.P11312563986502060778
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115384.P11312563986502060778

namespace A115384

/-- `∑[char[comp[xor(2*n, n)]]]` -/
def P11312563986502060778.Spec : Prop :=
  ∀ n, (P11312563986502060778.a n : ℤ) = A115384 n

end A115384

/-! ## A115384.P15230236439593958643

`∑[char[xor(n, 2*n+1)]]`
-/

namespace A115384.P15230236439593958643
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115384.P15230236439593958643

namespace A115384

/-- `∑[char[xor(n, 2*n+1)]]` -/
def P15230236439593958643.Spec : Prop :=
  ∀ n, (P15230236439593958643.a n : ℤ) = A115384 n

end A115384

/-! ## A115384.P2138740452411681848

`∑[1-char[xor(n, 2*n)]]`
-/

namespace A115384.P2138740452411681848
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115384.P2138740452411681848

namespace A115384

/-- `∑[1-char[xor(n, 2*n)]]` -/
def P2138740452411681848.Spec : Prop :=
  ∀ n, P2138740452411681848.a n = A115384 n

end A115384

/-! ## A115384.P3693570244688637119

`∑[xor(1, char[xor(n, 2*n)])]`
-/

namespace A115384.P3693570244688637119
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115384.P3693570244688637119

namespace A115384

/-- `∑[xor(1, char[xor(n, 2*n)])]` -/
def P3693570244688637119.Spec : Prop :=
  ∀ n, (P3693570244688637119.a n : ℤ) = A115384 n

end A115384

/-! ## A115384.P13458081233570463961

`∑[1-a(and(n, n-1))]` with `a(0)=0`
-/

namespace A115384.P13458081233570463961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  1 - f1 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115384.P13458081233570463961

namespace A115384

/-- `∑[1-a(and(n, n-1))]` -/
def P13458081233570463961.Spec : Prop :=
  ∀ n, P13458081233570463961.a n = A115384 n

end A115384

/-! ## A115384.P14305645319692864385

`∑[abs(n%2-a(floor(n/2)))]` with `a(0)=0`
-/

namespace A115384.P14305645319692864385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  |((n % 2 : ℕ) : ℤ) - f1 ⌊(n : ℚ) / 2⌋.toNat|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115384.P14305645319692864385

namespace A115384

/-- `∑[abs(n%2-a(floor(n/2)))]` -/
def P14305645319692864385.Spec : Prop :=
  ∀ n, P14305645319692864385.a n = A115384 n

end A115384

/-! ## A115384.P8599342192076225953

`∑[A010060(n)]`
-/

namespace A115384.P8599342192076225953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115384.P8599342192076225953

namespace A115384

/-- `∑[A010060(n)]` -/
def P8599342192076225953.Spec : Prop :=
  ∀ n, P8599342192076225953.a n = A115384 n

end A115384

/-! ## A115384.P11644881187462158156

`n-A245710(n)`
-/

namespace A115384.P11644881187462158156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A245710 n

end

end A115384.P11644881187462158156

namespace A115384

/-- `n-A245710(n)` -/
def P11644881187462158156.Spec : Prop :=
  ∀ n, P11644881187462158156.a n = A115384 n

end A115384

/-! ## A115384.P17882315922178433480

`∑[log2(A001285(n))]`
-/

namespace A115384.P17882315922178433480
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A001285 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115384.P17882315922178433480

namespace A115384

/-- `∑[log2(A001285(n))]` -/
def P17882315922178433480.Spec : Prop :=
  ∀ n, P17882315922178433480.a n = (A115384 n : ℝ)

end A115384

/-! ## A115384.P1653521699371510169

`fp[fp[A102390(n)]]`
-/

namespace A115384.P1653521699371510169
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102390 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A115384.P1653521699371510169

namespace A115384

/-- `fp[fp[A102390(n)]]` -/
def P1653521699371510169.Spec : Prop :=
  ∀ n, (P1653521699371510169.a n : ℤ) = A115384 n

end A115384

/-! ## A115384.P4868634286938010594

`∑[1-A010059(n)]`
-/

namespace A115384.P4868634286938010594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A010059 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115384.P4868634286938010594

namespace A115384

/-- `∑[1-A010059(n)]` -/
def P4868634286938010594.Spec : Prop :=
  ∀ n, P4868634286938010594.a n = A115384 n

end A115384

/-! ## A115384.P10903216430950075365

`∑[A254379(2*n)]`
-/

namespace A115384.P10903216430950075365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254379 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115384.P10903216430950075365

namespace A115384

/-- `∑[A254379(2*n)]` -/
def P10903216430950075365.Spec : Prop :=
  ∀ n, P10903216430950075365.a n = A115384 n

end A115384

/-! ## A115384.P9034039462125464335

`∑[A316828(2*n)]`
-/

namespace A115384.P9034039462125464335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316828 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115384.P9034039462125464335

namespace A115384

/-- `∑[A316828(2*n)]` -/
def P9034039462125464335.Spec : Prop :=
  ∀ n, P9034039462125464335.a n = A115384 n

end A115384

/-! ## A115384.P16602454289783771986

`∑[A000120(n)%2]`
-/

namespace A115384.P16602454289783771986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000120 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115384.P16602454289783771986

namespace A115384

/-- `∑[A000120(n)%2]` -/
def P16602454289783771986.Spec : Prop :=
  ∀ n, P16602454289783771986.a n = A115384 n

end A115384

/-! ## A115384.P11138520103400185123

`∑[and(1, A004718(n))]`
-/

namespace A115384.P11138520103400185123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A004718 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115384.P11138520103400185123

namespace A115384

/-- `∑[and(1, A004718(n))]` -/
def P11138520103400185123.Spec : Prop :=
  ∀ n, P11138520103400185123.a n = A115384 n

end A115384

/-!
# A115386: a(1) = 1. For n >= 2, a(n) = sum of the two (not necessarily distinct) earlier terms, a(j) and a(k), which maximizes d(a(j)+a(k)), where d(m) is the number of positive divisors of m. a(n) = the maximum (a(j)+a(k)) if more than one such sum has the maximum number of divisors.

The programs for A115386, there is no canonical definition to state claims against.
-/

/-! ## A115386.P9223753636983790714

`A009223(A000043(n+1))*A115387(A028310(n))`
-/

namespace A115386.P9223753636983790714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009223 (A000043 (n + 1)).toNat * A115387 (A028310 n).toNat

end

end A115386.P9223753636983790714

/-! ## A115386.P2409255169906826944

`A020639(A115387(n+1))*A115387(A028310(n))`
-/

namespace A115386.P2409255169906826944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A115387 (n + 1)).toNat * A115387 (A028310 n).toNat

end

end A115386.P2409255169906826944

/-! ## A115386.P5839573366989156224

`2*A115387(A076640(a(n-1)))` with `a(0)=1`
-/

namespace A115386.P5839573366989156224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A115387 (A076640 (a (n - 1)).toNat).toNat

end

end A115386.P5839573366989156224

/-! ## A115386.P699118089264292059

`A020639(A000079(n))*A115387(A028310(n))`
-/

namespace A115386.P699118089264292059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000079 n).toNat * A115387 (A028310 n).toNat

end

end A115386.P699118089264292059

/-! ## A115386.P11470175962725820063

`A014963(A056503(2*n+1))*A115387(A028310(n))`
-/

namespace A115386.P11470175962725820063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A056503 (2 * n + 1)).toNat * A115387 (A028310 n).toNat

end

end A115386.P11470175962725820063

/-!
# A115387: a(1) = 1. For n >= 2, a(n) = sum of the two (not necessarily distinct) earlier terms, a(j) and a(k), which maximizes d(a(j)+a(k)), where d(m) is the number of positive divisors of m. a(n) = the minimum (a(j)+a(k)) if more than one such sum has the maximum number of divisors.

The programs for A115387, there is no canonical definition to state claims against.
-/

/-! ## A115387.P13873818356198688305

`∑[A273943(Δ[A115386(n+1)])]`
-/

namespace A115387.P13873818356198688305
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115386 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115387.P13873818356198688305

/-! ## A115387.P14331815413787694028

`A014682(A115386(n+2))`
-/

namespace A115387.P14331815413787694028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A115386 (n + 2)).toNat

end

end A115387.P14331815413787694028

/-! ## A115387.P7877918323925577867

`A001281(A115386(n+2))`
-/

namespace A115387.P7877918323925577867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A115386 (n + 2)).toNat

end

end A115387.P7877918323925577867

/-!
# A115389: Denominator of rational part of raw moment n of the line point picking problem.

The programs for A115389, there is no canonical definition to state claims against.
-/

/-! ## A115389.P14585502995327768658

`lcm(2, A334721(n+1))/2`
-/

namespace A115389.P14585502995327768658
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A334721 (n + 1)) : ℚ) / 2

end

end A115389.P14585502995327768658

/-! ## A115389.P11200435593953832159

`1/2*A058312(n)/gcd(n+1, a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A115389.P11200435593953832159
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (1 : ℚ) / 2 * ((A058312 n : ℚ) / (Int.gcd (n + 1 : ℤ) (SequenceMachineLib.roundAway (a (n - 1))) : ℚ))

end

end A115389.P11200435593953832159

/-! ## A115389.P6752795851397154644

`A334721(n+1)/A043529(n)`
-/

namespace A115389.P6752795851397154644
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A334721 (n + 1) : ℚ) / (A043529 n : ℚ)

end

end A115389.P6752795851397154644

/-! ## A115389.P18013105885947903930

`A334721(n+1)/gcd(2, A001700(n))`
-/

namespace A115389.P18013105885947903930
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A334721 (n + 1) : ℚ) / (Int.gcd 2 (A001700 n) : ℚ)

end

end A115389.P18013105885947903930

/-! ## A115389.P14008127681803547115

`A334721(n+1)/A020639(∏{p}[n+1, #-1])`
-/

namespace A115389.P14008127681803547115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A334721 (n + 1) : ℚ) / (A020639 (∏ p ∈ Nat.primeFactors (f1 n), ((p : ℤ) - 1)).toNat : ℚ)

end

end A115389.P14008127681803547115

/-!
# A115390: Binomial transform of tribonacci sequence A000073.

The programs for A115390, the canonical program `A115390.P12342190980019003233` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115390 has offset 0).

The definition of A115390 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A115390.P12342190980019003233

`ogf(x^2/(1-4x+4x^2-2x^3))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115390

/-- `ogf(x^2/(1-4x+4x^2-2x^3))` -/
def P12342190980019003233.Spec : Prop :=
  ∀ n, P12342190980019003233.a n = A115390 n

theorem P12342190980019003233.correct : P12342190980019003233.Spec := by
  intro n
  simp only [A115390]

end A115390

/-! ## A115390.P6744498845981559625

`∑{#}[n, C(n, #)*A000073(#)]`
-/

namespace A115390.P6744498845981559625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A000073 k

end

end A115390.P6744498845981559625

namespace A115390

/-- `∑{#}[n, C(n, #)*A000073(#)]` -/
def P6744498845981559625.Spec : Prop :=
  ∀ n, P6744498845981559625.a n = A115390 n

end A115390

/-! ## A115390.P18092253920872602523

`∑[A073357(abs(1-n))]-1`
-/

namespace A115390.P18092253920872602523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073357 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A115390.P18092253920872602523

namespace A115390

/-- `∑[A073357(abs(1-n))]-1` -/
def P18092253920872602523.Spec : Prop :=
  ∀ n, P18092253920872602523.a n = A115390 n

end A115390

/-! ## A115390.P7867984055914443458

`A073357(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A115390.P7867984055914443458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A073357 (n - 1) + a (n - 1)

end

end A115390.P7867984055914443458

namespace A115390

/-- `A073357(n-1)+a(n-1)` -/
def P7867984055914443458.Spec : Prop :=
  ∀ n, P7867984055914443458.a n = A115390 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7867984055914443458.correct : P7867984055914443458.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A115390] [A115390.P7867984055914443458.a, A115390.P12342190980019003233.a] [A073357, A073357.P4875726012356651748.a]

end A115390

/-! ## A115390.P5722550267029112098

`∑[A073357(A028310(n)-1)]`
-/

namespace A115390.P5722550267029112098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073357 (A028310 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115390.P5722550267029112098

namespace A115390

/-- `∑[A073357(A028310(n)-1)]` -/
def P5722550267029112098.Spec : Prop :=
  ∀ n, P5722550267029112098.a n = A115390 n

end A115390

/-! ## A115390.P10861504259774396779

`4*a(n-1)-4*a(n-2)+2*a(n-3)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A115390.P10861504259774396779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  4 * a (n - 1) - 4 * a (n - 2) + 2 * a (n - 3)

end

end A115390.P10861504259774396779

namespace A115390

/-- `4*a(n-1)-4*a(n-2)+2*a(n-3)` -/
def P10861504259774396779.Spec : Prop :=
  ∀ n, P10861504259774396779.a n = A115390 n

/-- Found by the tactic `generating_function`. -/
theorem P10861504259774396779.correct : P10861504259774396779.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A115390, Nat.add_sub_cancel, A115390.P10861504259774396779.a, A115390.P12342190980019003233.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A115390

/-! ## A115390.P16338550485889758134

`Δ[A103685(abs(1-n))]`
-/

namespace A115390.P16338550485889758134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103685 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A115390.P16338550485889758134

namespace A115390

/-- `Δ[A103685(abs(1-n))]` -/
def P16338550485889758134.Spec : Prop :=
  ∀ n, P16338550485889758134.a n = A115390 n

end A115390

/-! ## A115390.P4641260784277978804

`A117189(n)-A099216(n)`
-/

namespace A115390.P4641260784277978804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117189 n - A099216 n

end

end A115390.P4641260784277978804

namespace A115390

/-- `A117189(n)-A099216(n)` -/
def P4641260784277978804.Spec : Prop :=
  ∀ n, P4641260784277978804.a n = A115390 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4641260784277978804.correct : P4641260784277978804.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A115390, Nat.add_sub_cancel, A115390.P4641260784277978804.a, A115390.P12342190980019003233.a, A099216, A099216.P661228070680486149.a, A117189, A117189.P1901729098156263523.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 0, 1] [1, -4, 4, -2] [1] [1, -4, 4, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A115390

/-! ## A115390.P12720830203680083438

`A117189(n)%A159035(n)`
-/

namespace A115390.P12720830203680083438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A117189 n) (A159035 n)

end

end A115390.P12720830203680083438

namespace A115390

/-- `A117189(n)%A159035(n)` -/
def P12720830203680083438.Spec : Prop :=
  ∀ n, P12720830203680083438.a n = A115390 n

end A115390

/-! ## A115390.P16916259310901253599

`A159036(n)-Δ[A159035(n)]`
-/

namespace A115390.P16916259310901253599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159036 n - (f1 (n + 1) - f1 n)

end

end A115390.P16916259310901253599

namespace A115390

/-- `A159036(n)-Δ[A159035(n)]` -/
def P16916259310901253599.Spec : Prop :=
  ∀ n, P16916259310901253599.a n = A115390 n

/-- Found by the tactic `unfold_references`. -/
theorem P16916259310901253599.correct : P16916259310901253599.Spec := by
  intro n
  simp only [A115390, Nat.add_sub_cancel, A115390.P16916259310901253599.f1, A115390.P16916259310901253599.a, A115390.P12342190980019003233.a, A159035, A159035.P16587480534937130279.a, A159036, A159036.P16671267747354040259.f1, A159036.P16671267747354040259.a, A117189, A117189.P1901729098156263523.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A115390

/-! ## A115390.P17396233335194897114

`∑[A073357(n)%A159035(n)]`
-/

namespace A115390.P17396233335194897114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A073357 n) (A159035 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115390.P17396233335194897114

namespace A115390

/-- `∑[A073357(n)%A159035(n)]` -/
def P17396233335194897114.Spec : Prop :=
  ∀ n, P17396233335194897114.a n = A115390 n

end A115390

/-! ## A115390.P678017196033967485

`A159035(n+1)-A099216(n)`
-/

namespace A115390.P678017196033967485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159035 (n + 1) - A099216 n

end

end A115390.P678017196033967485

namespace A115390

/-- `A159035(n+1)-A099216(n)` -/
def P678017196033967485.Spec : Prop :=
  ∀ n, P678017196033967485.a n = A115390 n

end A115390

/-! ## A115390.P10408149790328749074

`A159035(n+1)%A159035(n)`
-/

namespace A115390.P10408149790328749074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A159035 (n + 1)) (A159035 n)

end

end A115390.P10408149790328749074

namespace A115390

/-- `A159035(n+1)%A159035(n)` -/
def P10408149790328749074.Spec : Prop :=
  ∀ n, P10408149790328749074.a n = A115390 n

end A115390

/-! ## A115390.P17238802207833386144

`A103685(n)-A103685(abs(1-n))`
-/

namespace A115390.P17238802207833386144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103685 n - A103685 |1 - (n : ℤ)|.toNat

end

end A115390.P17238802207833386144

namespace A115390

/-- `A103685(n)-A103685(abs(1-n))` -/
def P17238802207833386144.Spec : Prop :=
  ∀ n, P17238802207833386144.a n = A115390 n

end A115390

/-! ## A115390.P16555438387265931543

`A159035(n)+A159036(n)-A117189(n)`
-/

namespace A115390.P16555438387265931543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159035 n + (A159036 n - A117189 n)

end

end A115390.P16555438387265931543

namespace A115390

/-- `A159035(n)+A159036(n)-A117189(n)` -/
def P16555438387265931543.Spec : Prop :=
  ∀ n, P16555438387265931543.a n = A115390 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16555438387265931543.correct : P16555438387265931543.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A115390] [A115390.P16555438387265931543.a, A115390.P12342190980019003233.a] [A117189, A117189.P1901729098156263523.a, A159035, A159035.P16587480534937130279.a, A159036, A159036.P16671267747354040259.f1, A159036.P16671267747354040259.a]

end A115390

/-! ## A115390.P16488858509644139131

`A159035(n)-(A099216(n)-Δ[A159035(n)])`
-/

namespace A115390.P16488858509644139131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159035 n - (A099216 n - (f1 (n + 1) - f1 n))

end

end A115390.P16488858509644139131

namespace A115390

/-- `A159035(n)-(A099216(n)-Δ[A159035(n)])` -/
def P16488858509644139131.Spec : Prop :=
  ∀ n, P16488858509644139131.a n = A115390 n

end A115390

/-! ## A115390.P6547747996820699367

`A159035(n)+A159036(n)-A159035(n+1)`
-/

namespace A115390.P6547747996820699367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159035 n + (A159036 n - A159035 (n + 1))

end

end A115390.P6547747996820699367

namespace A115390

/-- `A159035(n)+A159036(n)-A159035(n+1)` -/
def P6547747996820699367.Spec : Prop :=
  ∀ n, P6547747996820699367.a n = A115390 n

/-- Found by the tactic `unfold_references`. -/
theorem P6547747996820699367.correct : P6547747996820699367.Spec := by
  intro n
  simp only [A115390, Nat.add_sub_cancel, A115390.P6547747996820699367.a, A115390.P12342190980019003233.a, A159035, A159035.P16587480534937130279.a, A159036, A159036.P16671267747354040259.f1, A159036.P16671267747354040259.a, A117189, A117189.P1901729098156263523.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A115390

/-! ## A115390.P199618210134244092

`A291000(n)-∑[A117189(n)]`
-/

namespace A115390.P199618210134244092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117189 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291000 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115390.P199618210134244092

namespace A115390

/-- `A291000(n)-∑[A117189(n)]` -/
def P199618210134244092.Spec : Prop :=
  ∀ n, P199618210134244092.a n = A115390 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P199618210134244092.correct : P199618210134244092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A115390] [A115390.P199618210134244092.f1, A115390.P199618210134244092.a, A115390.P12342190980019003233.a] [A117189, A117189.P1901729098156263523.a, A291000, A291000.P14784666978163811078.a]

end A115390

/-! ## A115390.P7839428360471814959

`Δ[A103685(n)]-A073357(n)`
-/

namespace A115390.P7839428360471814959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103685 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A073357 n

end

end A115390.P7839428360471814959

namespace A115390

/-- `Δ[A103685(n)]-A073357(n)` -/
def P7839428360471814959.Spec : Prop :=
  ∀ n, P7839428360471814959.a n = A115390 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7839428360471814959.correct : P7839428360471814959.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A115390, Nat.add_sub_cancel, A115390.P7839428360471814959.f1, A115390.P7839428360471814959.a, A115390.P12342190980019003233.a, A073357, A073357.P4875726012356651748.a, A103685, A103685.P17220388730437743114.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1] [1, -4, 4, -2] [1, -5, 8, -6, 2] [1, -9, 32, -60, 68, -48, 20, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A115390

/-! ## A115390.P12360049924274399202

`A078484(n+1)-A117189(n)`
-/

namespace A115390.P12360049924274399202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078484 (n + 1) - A117189 n

end

end A115390.P12360049924274399202

namespace A115390

/-- `A078484(n+1)-A117189(n)` -/
def P12360049924274399202.Spec : Prop :=
  ∀ n, P12360049924274399202.a n = A115390 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12360049924274399202.correct : P12360049924274399202.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A115390, Nat.add_sub_cancel, A115390.P12360049924274399202.a, A115390.P12342190980019003233.a, A078484, A078484.P7462744529974171622.a, A117189, A117189.P1901729098156263523.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 0, 1] [1, -4, 4, -2] [1] [1, -4, 4, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A115390

/-!
# A115391: a(0)=0; then a(4*k+1)=a(4*k)+(4*k+1)^2, a(4*k+2)=a(4*k+1)+(4*k+3)^2, a(4*k+3)=a(4*k+2)+(4*k+2)^2, a(4*k+4)=a(4*k+3)+(4*k+4)^2.

The programs for A115391, the canonical program `A115391.P7838488073477334404` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115391 has offset 0).

The definition of A115391 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A115391.P7838488073477334404

`ogf((x+8x^2-5x^3+12x^4+7x^5+8x^6-3x^7+4x^8)/(1-2x+x^2-2x^4+4x^5-2x^6+x^8-2x^9+x^10))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A115391

/-- `ogf((x+8x^2-5x^3+12x^4+7x^5+8x^6-3x^7+4x^8)/(1-2x+x^2-2x^4+4x^5-2x^6+x^8-2x^9+x^10))` -/
def P7838488073477334404.Spec : Prop :=
  ∀ n, P7838488073477334404.a n = A115391 n

theorem P7838488073477334404.correct : P7838488073477334404.Spec := by
  intro n
  simp only [A115391]

end A115391

/-! ## A115391.P4405575581072763882

`∑[xor(n, char[or(2, n)])²]`
-/

namespace A115391.P4405575581072763882
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (if ∃ j, f2 j = n then 1 else 0) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115391.P4405575581072763882

namespace A115391

/-- `∑[xor(n, char[or(2, n)])²]` -/
def P4405575581072763882.Spec : Prop :=
  ∀ n, (P4405575581072763882.a n : ℤ) = A115391 n

end A115391

/-! ## A115391.P13994930002933768273

`∑[xor(n, a(n-1)%2)²]` with `a(0)=0`
-/

namespace A115391.P13994930002933768273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.xor n (f1 (n - 1) % 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115391.P13994930002933768273

namespace A115391

/-- `∑[xor(n, a(n-1)%2)²]` -/
def P13994930002933768273.Spec : Prop :=
  ∀ n, (P13994930002933768273.a n : ℤ) = A115391 n

end A115391

/-! ## A115391.P5778194568003720665

`∑[xor(n, and(1, a(n-1)))²]` with `a(0)=0`
-/

namespace A115391.P5778194568003720665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.xor n (Nat.land 1 (f1 (n - 1))) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115391.P5778194568003720665

namespace A115391

/-- `∑[xor(n, and(1, a(n-1)))²]` -/
def P5778194568003720665.Spec : Prop :=
  ∀ n, (P5778194568003720665.a n : ℤ) = A115391 n

end A115391

/-! ## A115391.P10730768795476306415

`∑[(∑[gcd(4, n+1)-3]+2)²]`
-/

namespace A115391.P10730768795476306415
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 4 (n + 1) : ℤ) - 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j + 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115391.P10730768795476306415

namespace A115391

/-- `∑[(∑[gcd(4, n+1)-3]+2)²]` -/
def P10730768795476306415.Spec : Prop :=
  ∀ n, P10730768795476306415.a n = A115391 n

end A115391

/-! ## A115391.P16310864948199413897

`∑[∑[floor(a(n-4))]²]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=-1, a(4)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A115391.P16310864948199413897
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2, -1, 2] fun n f2 =>
  f2 (n - 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115391.P16310864948199413897

namespace A115391

/-- `∑[∑[floor(a(n-4))]²]` -/
def P16310864948199413897.Spec : Prop :=
  ∀ n, P16310864948199413897.a n = A115391 n

end A115391

/-! ## A115391.P8097265502016925355

`∑[(1-A133256(n+1))²]`
-/

namespace A115391.P8097265502016925355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A133256 (n + 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115391.P8097265502016925355

namespace A115391

/-- `∑[(1-A133256(n+1))²]` -/
def P8097265502016925355.Spec : Prop :=
  ∀ n, P8097265502016925355.a n = A115391 n

end A115391

/-! ## A115391.P12443837440150611681

`∑[xor(n, and(1, A000096(n)))²]`
-/

namespace A115391.P12443837440150611681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (Int.land 1 (A000096 n)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115391.P12443837440150611681

namespace A115391

/-- `∑[xor(n, and(1, A000096(n)))²]` -/
def P12443837440150611681.Spec : Prop :=
  ∀ n, P12443837440150611681.a n = A115391 n

end A115391

/-! ## A115391.P1675291933369974677

`∑[A116966(n)²]-A116966(n)²`
-/

namespace A115391.P1675291933369974677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A116966 n ^ 2

end

end A115391.P1675291933369974677

namespace A115391

/-- `∑[A116966(n)²]-A116966(n)²` -/
def P1675291933369974677.Spec : Prop :=
  ∀ n, P1675291933369974677.a n = A115391 n

end A115391

/-! ## A115391.P6172568310984654581

`∑[(A102560(n+1)-n)²]`
-/

namespace A115391.P6172568310984654581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A102560 (n + 1) - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115391.P6172568310984654581

namespace A115391

/-- `∑[(A102560(n+1)-n)²]` -/
def P6172568310984654581.Spec : Prop :=
  ∀ n, P6172568310984654581.a n = A115391 n

end A115391

/-! ## A115391.P7898930176705383786

`∑[(A140081(n+1)+n-1)²]`
-/

namespace A115391.P7898930176705383786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A140081 (n + 1) + ((n : ℤ) - 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115391.P7898930176705383786

namespace A115391

/-- `∑[(A140081(n+1)+n-1)²]` -/
def P7898930176705383786.Spec : Prop :=
  ∀ n, P7898930176705383786.a n = A115391 n

end A115391

/-! ## A115391.P13139549101818666074

`∑[(A219977(n+2)+n)²]`
-/

namespace A115391.P13139549101818666074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A219977 (n + 2) + (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115391.P13139549101818666074

namespace A115391

/-- `∑[(A219977(n+2)+n)²]` -/
def P13139549101818666074.Spec : Prop :=
  ∀ n, P13139549101818666074.a n = A115391 n

end A115391

/-! ## A115391.P8406516676318604309

`∑[(3-A080412(n+3))²]`
-/

namespace A115391.P8406516676318604309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - A080412 (n + 3)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115391.P8406516676318604309

namespace A115391

/-- `∑[(3-A080412(n+3))²]` -/
def P8406516676318604309.Spec : Prop :=
  ∀ n, P8406516676318604309.a n = A115391 n

end A115391

/-! ## A115391.P13492924684249268108

`∑[(A098180(2*n+1)-A098180(n+1))²]`
-/

namespace A115391.P13492924684249268108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A098180 (2 * n + 1) - A098180 (n + 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115391.P13492924684249268108

namespace A115391

/-- `∑[(A098180(2*n+1)-A098180(n+1))²]` -/
def P13492924684249268108.Spec : Prop :=
  ∀ n, P13492924684249268108.a n = A115391 n

end A115391

/-! ## A115391.P13585896815651720864

`∑[(A080412(3*n)-4*n)²]`
-/

namespace A115391.P13585896815651720864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A080412 (3 * n) - (4 * n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115391.P13585896815651720864

namespace A115391

/-- `∑[(A080412(3*n)-4*n)²]` -/
def P13585896815651720864.Spec : Prop :=
  ∀ n, P13585896815651720864.a n = A115391 n

end A115391

/-! ## A115391.P12516021551407915391

`∑[(A140427(2*n+1)-A140427(4*n))²]`
-/

namespace A115391.P12516021551407915391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A140427 (2 * n + 1) - A140427 (4 * n)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115391.P12516021551407915391

namespace A115391

/-- `∑[(A140427(2*n+1)-A140427(4*n))²]` -/
def P12516021551407915391.Spec : Prop :=
  ∀ n, P12516021551407915391.a n = A115391 n

end A115391

/-! ## A115391.P13067575252446426103

`A394927(A116996(n))`
-/

namespace A115391.P13067575252446426103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394927 (A116996 n).toNat

end

end A115391.P13067575252446426103

namespace A115391

/-- `A394927(A116996(n))` -/
def P13067575252446426103.Spec : Prop :=
  ∀ n, P13067575252446426103.a n = A115391 n

end A115391

/-!
# A115392: First appearance of n-th prime as prime factor in list of semiprimes.

The programs for A115392, the canonical program `A115392.P17407802034294913799` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115392 has offset 1).

The definition of A115392 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A115392.P17063010964646408061

`fp[A338913(n+1)]+1`
-/

namespace A115392.P17063010964646408061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338913 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A115392.P17063010964646408061

namespace A115392

/-- `fp[A338913(n+1)]+1` -/
def P17063010964646408061.Spec : Prop :=
  ∀ n, (P17063010964646408061.a n : ℤ) = A115392 (n + 1)

end A115392

/-! ## A115392.P15492719149653557350

`fo[A176506(n+1)]+1`
-/

namespace A115392.P15492719149653557350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176506 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A115392.P15492719149653557350

namespace A115392

/-- `fo[A176506(n+1)]+1` -/
def P15492719149653557350.Spec : Prop :=
  ∀ n, (P15492719149653557350.a n : ℤ) = A115392 (n + 1)

end A115392

/-! ## A115392.P6952489700072835271

`eq[0, A106138(n+1)]+1`
-/

namespace A115392.P6952489700072835271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106138 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A115392.P6952489700072835271

namespace A115392

/-- `eq[0, A106138(n+1)]+1` -/
def P6952489700072835271.Spec : Prop :=
  ∀ n, (P6952489700072835271.a n : ℤ) = A115392 (n + 1)

end A115392

/-! ## A115392.P7921921417666740052

`eq[1, A338912(1+n)]+1`
-/

namespace A115392.P7921921417666740052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338912 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A115392.P7921921417666740052

namespace A115392

/-- `eq[1, A338912(1+n)]+1` -/
def P7921921417666740052.Spec : Prop :=
  ∀ n, (P7921921417666740052.a n : ℤ) = A115392 (n + 1)

end A115392

/-! ## A115392.P13245891394288977940

`1+eq[2, A084126(n+1)]`
-/

namespace A115392.P13245891394288977940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A115392.P13245891394288977940

namespace A115392

/-- `1+eq[2, A084126(n+1)]` -/
def P13245891394288977940.Spec : Prop :=
  ∀ n, (P13245891394288977940.a n : ℤ) = A115392 (n + 1)

end A115392

/-! ## A115392.P3113428106147386302

`lt[A338912(n+1), 2]+1`
-/

namespace A115392.P3113428106147386302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338912 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A115392.P3113428106147386302

namespace A115392

/-- `lt[A338912(n+1), 2]+1` -/
def P3113428106147386302.Spec : Prop :=
  ∀ n, (P3113428106147386302.a n : ℤ) = A115392 (n + 1)

end A115392

/-! ## A115392.P10069536294056484110

`comp[A289182(n+1)-1]+1`
-/

namespace A115392.P10069536294056484110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289182 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A115392.P10069536294056484110

namespace A115392

/-- `comp[A289182(n+1)-1]+1` -/
def P10069536294056484110.Spec : Prop :=
  ∀ n, (P10069536294056484110.a n : ℤ) = A115392 (n + 1)

end A115392

/-! ## A115392.P14791949995782882297

`eq[0, A001358(n+1)%2]+1`
-/

namespace A115392.P14791949995782882297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001358 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A115392.P14791949995782882297

namespace A115392

/-- `eq[0, A001358(n+1)%2]+1` -/
def P14791949995782882297.Spec : Prop :=
  ∀ n, (P14791949995782882297.a n : ℤ) = A115392 (n + 1)

end A115392

/-! ## A115392.P16900383655889283709

`A058933(A100484(n+1))`
-/

namespace A115392.P16900383655889283709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A100484 (n + 1)).toNat

end

end A115392.P16900383655889283709

namespace A115392

/-- `A058933(A100484(n+1))` -/
def P16900383655889283709.Spec : Prop :=
  ∀ n, P16900383655889283709.a n = A115392 (n + 1)

end A115392

/-! ## A115392.P17407802034294913799

`A072000(2*A000040(n+1))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A115392

/-- `A072000(2*A000040(n+1))` -/
def P17407802034294913799.Spec : Prop :=
  ∀ n, P17407802034294913799.a n = A115392 (n + 1)

theorem P17407802034294913799.correct : P17407802034294913799.Spec := by
  intro n
  simp only [A115392, Nat.add_sub_cancel]

end A115392

/-! ## A115392.P17423516272250928438

`fp[A112325(n+1)]+1`
-/

namespace A115392.P17423516272250928438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112325 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A115392.P17423516272250928438

namespace A115392

/-- `fp[A112325(n+1)]+1` -/
def P17423516272250928438.Spec : Prop :=
  ∀ n, (P17423516272250928438.a n : ℤ) = A115392 (n + 1)

end A115392

/-!
# A115393: Numbers k such that k, k-1 and k-2 are semiprimes.

The programs for A115393, the canonical program `A115393.P13485975269135048129` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115393 has offset 1).

The definition of A115393 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A086005, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A115393.P13485975269135048129

`A086005(n+1)+1`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A115393

/-- `A086005(n+1)+1` -/
def P13485975269135048129.Spec : Prop :=
  ∀ n, P13485975269135048129.a n = A115393 (n + 1)

theorem P13485975269135048129.correct : P13485975269135048129.Spec := by
  intro n
  simp only [A115393, Nat.add_sub_cancel]

end A115393

/-! ## A115393.P7069367140011243660

`A056809(n+1)+2`
-/

namespace A115393.P7069367140011243660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056809 (n + 1) + 2

end

end A115393.P7069367140011243660

namespace A115393

/-- `A056809(n+1)+2` -/
def P7069367140011243660.Spec : Prop :=
  ∀ n, P7069367140011243660.a n = A115393 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7069367140011243660.correct : P7069367140011243660.Spec := by
  intro n
  simp only [A115393, Nat.add_sub_cancel, A115393.P7069367140011243660.a, A115393.P13485975269135048129.a, A056809, A056809.P5257664665188293059.a, A086005, A086005.P8028588650396263204.a, A123255, A123255.P11098668165499929543.f1, A123255.P11098668165499929543.a, A082130, A082130.P5668457322223937576.a, A198327, A198327.P891835078259736494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A115393

/-! ## A115393.P5088061153792709547

`2*A086006(n+1)+1`
-/

namespace A115393.P5088061153792709547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A086006 (n + 1) + 1

end

end A115393.P5088061153792709547

namespace A115393

/-- `2*A086006(n+1)+1` -/
def P5088061153792709547.Spec : Prop :=
  ∀ n, P5088061153792709547.a n = A115393 (n + 1)

end A115393

/-! ## A115393.P15599471663834510744

`or(2, A056809(-xor(n, -1)))`
-/

namespace A115393.P15599471663834510744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A056809 (-Int.xor (n : ℤ) (-1)).toNat)

end

end A115393.P15599471663834510744

namespace A115393

/-- `or(2, A056809(-xor(n, -1)))` -/
def P15599471663834510744.Spec : Prop :=
  ∀ n, P15599471663834510744.a n = A115393 (n + 1)

end A115393

/-! ## A115393.P10235795591106172361

`∩[A110300(n+1), A278311(n+1)]+1`
-/

namespace A115393.P10235795591106172361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110300 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A115393.P10235795591106172361

namespace A115393

/-- `∩[A110300(n+1), A278311(n+1)]+1` -/
def P10235795591106172361.Spec : Prop :=
  ∀ n, (P10235795591106172361.a n : ℤ) = A115393 (n + 1)

end A115393

/-! ## A115393.P15421767311668008404

`∩[A039832(n+1), A278311(n+1)]+1`
-/

namespace A115393.P15421767311668008404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A115393.P15421767311668008404

namespace A115393

/-- `∩[A039832(n+1), A278311(n+1)]+1` -/
def P15421767311668008404.Spec : Prop :=
  ∀ n, (P15421767311668008404.a n : ℤ) = A115393 (n + 1)

end A115393

/-! ## A115393.P10937269429133505168

`∩[A263990(n+1), A278311(n+1)]+1`
-/

namespace A115393.P10937269429133505168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263990 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A115393.P10937269429133505168

namespace A115393

/-- `∩[A263990(n+1), A278311(n+1)]+1` -/
def P10937269429133505168.Spec : Prop :=
  ∀ n, (P10937269429133505168.a n : ℤ) = A115393 (n + 1)

end A115393

/-! ## A115393.P16163297479492382208

`∩[A070552(n+1), A109373(n+1)]+1`
-/

namespace A115393.P16163297479492382208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070552 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109373 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A115393.P16163297479492382208

namespace A115393

/-- `∩[A070552(n+1), A109373(n+1)]+1` -/
def P16163297479492382208.Spec : Prop :=
  ∀ n, (P16163297479492382208.a n : ℤ) = A115393 (n + 1)

end A115393

/-! ## A115393.P373101726788570238

`∩[A070552(n+1), A278311(n+1)]+1`
-/

namespace A115393.P373101726788570238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070552 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A115393.P373101726788570238

namespace A115393

/-- `∩[A070552(n+1), A278311(n+1)]+1` -/
def P373101726788570238.Spec : Prop :=
  ∀ n, (P373101726788570238.a n : ℤ) = A115393 (n + 1)

end A115393

/-! ## A115393.P4378414595533802400

`∩[A109373(n+1), A263990(n+1)]+1`
-/

namespace A115393.P4378414595533802400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109373 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263990 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A115393.P4378414595533802400

namespace A115393

/-- `∩[A109373(n+1), A263990(n+1)]+1` -/
def P4378414595533802400.Spec : Prop :=
  ∀ n, (P4378414595533802400.a n : ℤ) = A115393 (n + 1)

end A115393

/-! ## A115393.P290283052966383512

`∩[A109373(n+1), A278311(n+1)+1]`
-/

namespace A115393.P290283052966383512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109373 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278311 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A115393.P290283052966383512

namespace A115393

/-- `∩[A109373(n+1), A278311(n+1)+1]` -/
def P290283052966383512.Spec : Prop :=
  ∀ n, (P290283052966383512.a n : ℤ) = A115393 (n + 1)

end A115393

/-! ## A115393.P173029852235229642

`∩[A045939(n+1), A070552(n+1)]+2`
-/

namespace A115393.P173029852235229642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045939 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070552 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A115393.P173029852235229642

namespace A115393

/-- `∩[A045939(n+1), A070552(n+1)]+2` -/
def P173029852235229642.Spec : Prop :=
  ∀ n, (P173029852235229642.a n : ℤ) = A115393 (n + 1)

end A115393

/-! ## A115393.P9721117249326366300

`∩[A109373(n+2)+1, A109373(n+2)]`
-/

namespace A115393.P9721117249326366300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109373 (n + 2) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109373 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A115393.P9721117249326366300

namespace A115393

/-- `∩[A109373(n+2)+1, A109373(n+2)]` -/
def P9721117249326366300.Spec : Prop :=
  ∀ n, (P9721117249326366300.a n : ℤ) = A115393 (n + 1)

end A115393

/-! ## A115393.P2328339629739011181

`4*A123255(n+1)+3`
-/

namespace A115393.P2328339629739011181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A123255 (n + 1) + 3

end

end A115393.P2328339629739011181

namespace A115393

/-- `4*A123255(n+1)+3` -/
def P2328339629739011181.Spec : Prop :=
  ∀ n, P2328339629739011181.a n = A115393 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2328339629739011181.correct : P2328339629739011181.Spec := by
  intro n
  simp only [A115393, Nat.add_sub_cancel, A115393.P2328339629739011181.a, A115393.P13485975269135048129.a, A086005, A086005.P8028588650396263204.a, A123255, A123255.P11098668165499929543.f1, A123255.P11098668165499929543.a, A056809, A056809.P5257664665188293059.a, A082130, A082130.P5668457322223937576.a, A198327, A198327.P891835078259736494.a, A092207, A092207.P2317231063323524439.f1, A092207.P2317231063323524439.f2, A092207.P2317231063323524439.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A115393

/-! ## A115393.P14312737140460926437

`∩[A039832(n+1), A213025(n+1)]+1`
-/

namespace A115393.P14312737140460926437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213025 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A115393.P14312737140460926437

namespace A115393

/-- `∩[A039832(n+1), A213025(n+1)]+1` -/
def P14312737140460926437.Spec : Prop :=
  ∀ n, (P14312737140460926437.a n : ℤ) = A115393 (n + 1)

end A115393

/-! ## A115393.P10189154624161842400

`∩[A070552(n+1), A213025(n+1)]+1`
-/

namespace A115393.P10189154624161842400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070552 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213025 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A115393.P10189154624161842400

namespace A115393

/-- `∩[A070552(n+1), A213025(n+1)]+1` -/
def P10189154624161842400.Spec : Prop :=
  ∀ n, (P10189154624161842400.a n : ℤ) = A115393 (n + 1)

end A115393

/-! ## A115393.P9140404525399254851

`∩[A213025(n+1), A263990(n+1)]+1`
-/

namespace A115393.P9140404525399254851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263990 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A115393.P9140404525399254851

namespace A115393

/-- `∩[A213025(n+1), A263990(n+1)]+1` -/
def P9140404525399254851.Spec : Prop :=
  ∀ n, (P9140404525399254851.a n : ℤ) = A115393 (n + 1)

end A115393

/-! ## A115393.P11247254746282890269

`∩[A213025(n+1), A278311(n+1)]+1`
-/

namespace A115393.P11247254746282890269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A115393.P11247254746282890269

namespace A115393

/-- `∩[A213025(n+1), A278311(n+1)]+1` -/
def P11247254746282890269.Spec : Prop :=
  ∀ n, (P11247254746282890269.a n : ℤ) = A115393 (n + 1)

end A115393

/-! ## A115393.P5277735142002963096

`∩[A053177(n+1), A198327(n+1)]`
-/

namespace A115393.P5277735142002963096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053177 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198327 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A115393.P5277735142002963096

namespace A115393

/-- `∩[A053177(n+1), A198327(n+1)]` -/
def P5277735142002963096.Spec : Prop :=
  ∀ n, (P5277735142002963096.a n : ℤ) = A115393 (n + 1)

end A115393

/-! ## A115393.P9589373564219534561

`∩[A072055(n+1), A198327(n+1)]`
-/

namespace A115393.P9589373564219534561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072055 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198327 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A115393.P9589373564219534561

namespace A115393

/-- `∩[A072055(n+1), A198327(n+1)]` -/
def P9589373564219534561.Spec : Prop :=
  ∀ n, (P9589373564219534561.a n : ℤ) = A115393 (n + 1)

end A115393

/-!
# A115394: List of triples of semiprimes: each three numbers are consecutive semiprimes.

The programs for A115394, the canonical program `A115394.P5030791467478957942` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A115394 has offset 1).

The definition of A115394 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A115394.P5030791467478957942

`A056809(A008620(n))+n%3`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A115394

/-- `A056809(A008620(n))+n%3` -/
def P5030791467478957942.Spec : Prop :=
  ∀ n, P5030791467478957942.a n = A115394 (n + 1)

theorem P5030791467478957942.correct : P5030791467478957942.Spec := by
  intro n
  simp only [A115394, Nat.add_sub_cancel]

end A115394

/-! ## A115394.P12565731635331809117

`A056809(∑[char[3*n]])+A010872(n)`
-/

namespace A115394.P12565731635331809117
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056809 (∑ j ∈ Finset.range (n + 1), f1 j) + A010872 n

end

end A115394.P12565731635331809117

namespace A115394

/-- `A056809(∑[char[3*n]])+A010872(n)` -/
def P12565731635331809117.Spec : Prop :=
  ∀ n, P12565731635331809117.a n = A115394 (n + 1)

end A115394

/-!
# A115395: Primes p such that p+-6 are semiprimes.

The programs for A115395, there is no canonical definition to state claims against.
-/

/-! ## A115395.P15932607813137747726

`p?[A329692(n)+A329640(n+4)]`
-/

namespace A115395.P15932607813137747726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329692 n + A329640 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A115395.P15932607813137747726

/-!
# A115398: Numbers k such that both k^2+1 and 2^k + 1 are semiprimes.

The programs for A115398, there is no canonical definition to state claims against.
-/

/-! ## A115398.P4788132503748639483

`∩[A085722(n+1), A092559(n+1)]`
-/

namespace A115398.P4788132503748639483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085722 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092559 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A115398.P4788132503748639483

/-! ## A115398.P14663146774017643694

`∩[eq[6, A278162(n)], A092559(n+1)]`
-/

namespace A115398.P14663146774017643694
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278162 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092559 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A115398.P14663146774017643694

/-! ## A115398.P8583712784281976760

`eq[A066779(A046798(n)), A278162(n)]`
-/

namespace A115398.P8583712784281976760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066779 (A046798 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278162 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A115398.P8583712784281976760

/-!
# A115399: Expansion of c(x^2-x^3), c(x) the g.f. of A000108.

The programs for A115399, there is no canonical definition to state claims against.
-/

/-! ## A115399.P7535164904087736288

`∑[(-1)^n*A307374(n)]`
-/

namespace A115399.P7535164904087736288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A307374 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115399.P7535164904087736288

/-! ## A115399.P15868313925554386253

`∑[A307374(n)/A033999(n)]`
-/

namespace A115399.P15868313925554386253
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A307374 n : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115399.P15868313925554386253

/-! ## A115399.P15462287162528904495

`∑[A307374(n)/(2*A059841(n)-1)]`
-/

namespace A115399.P15462287162528904495
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A307374 n : ℚ) / (2 * A059841 n - 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A115399.P15462287162528904495

