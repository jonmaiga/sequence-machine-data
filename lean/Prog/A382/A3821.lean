import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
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
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C051
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A382100: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where column k is the expansion of 1/(2 - B_k(x)), where B_k(x) = 1 + x*B_k(x)^k.

The programs for A382100, there is no canonical definition to state claims against.
-/

/-! ## A382100.P4089814766394780944

`ceil(A107027(n)/2)`
-/

namespace A382100.P4089814766394780944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A107027 n : ℚ) / 2⌉

end

end A382100.P4089814766394780944

/-! ## A382100.P10037800762616579938

`A326139(A107027(n))`
-/

namespace A382100.P10037800762616579938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326139 (A107027 n).toNat

end

end A382100.P10037800762616579938

/-! ## A382100.P3054016061786562419

`A107027(n)/A238303(n)`
-/

namespace A382100.P3054016061786562419
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107027 n : ℚ) / (A238303 n : ℚ)

end

end A382100.P3054016061786562419

/-! ## A382100.P13176285754707734765

`A004525(A107027(n))`
-/

namespace A382100.P13176285754707734765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A107027 n).toNat

end

end A382100.P13176285754707734765

/-! ## A382100.P11196743764507601588

`A004526(A107027(n)+1)`
-/

namespace A382100.P11196743764507601588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A107027 n + 1).toNat

end

end A382100.P11196743764507601588

/-! ## A382100.P8554570001390509662

`A008619(A107027(n)-1)`
-/

namespace A382100.P8554570001390509662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A107027 n - 1).toNat

end

end A382100.P8554570001390509662

/-!
# A382101: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where column k is the expansion of e.g.f. exp(B_k(x) - 1), where B_k(x) = 1 + x*B_k(x)^k.

The programs for A382101, there is no canonical definition to state claims against.
-/

/-! ## A382101.P11005207648003762749

`A094802(A274391(n))`
-/

namespace A382101.P11005207648003762749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094802 (A274391 n).toNat

end

end A382101.P11005207648003762749

/-! ## A382101.P15443818759554661518

`A258266(A341033(n))`
-/

namespace A382101.P15443818759554661518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258266 (A341033 n).toNat

end

end A382101.P15443818759554661518

/-! ## A382101.P3370317716302868532

`A380807(A293012(n))`
-/

namespace A382101.P3370317716302868532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380807 (A293012 n).toNat

end

end A382101.P3370317716302868532

/-! ## A382101.P5787039925495277282

`A351831(A259844(n))+A259844(n)`
-/

namespace A382101.P5787039925495277282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351831 (A259844 n).toNat + A259844 n

end

end A382101.P5787039925495277282

/-!
# A382103: Decimal expansion of the weight factor for Legendre-Gauss quadrature corresponding to abscissa A372267.

The programs for A382103, there is no canonical definition to state claims against.
-/

/-! ## A382103.P16789084956336477832

`9-A382104(n)`
-/

namespace A382103.P16789084956336477832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A382104 n

end

end A382103.P16789084956336477832

/-!
# A382104: Decimal expansion of the weight factor for Legendre-Gauss quadrature corresponding to abscissa A372268.

The programs for A382104, there is no canonical definition to state claims against.
-/

/-! ## A382104.P7972254839854870289

`9-A382103(n)`
-/

namespace A382104.P7972254839854870289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A382103 n

end

end A382104.P7972254839854870289

/-!
# A382109: a(n) is the index of the first Issai Schur additive sequence that will accept n.

The programs for A382109, there is no canonical definition to state claims against.
-/

/-! ## A382109.P14405404397547816736

`A322523(1+n)+1`
-/

namespace A382109.P14405404397547816736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322523 (1 + n) + 1

end

end A382109.P14405404397547816736

/-! ## A382109.P15297055737931395337

`A322523(A008486(n+1))`
-/

namespace A382109.P15297055737931395337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322523 (A008486 (n + 1)).toNat

end

end A382109.P15297055737931395337

/-! ## A382109.P6044326427511251555

`A239140(A281896(n))`
-/

namespace A382109.P6044326427511251555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239140 (A281896 n).toNat

end

end A382109.P6044326427511251555

/-! ## A382109.P7124865560475829778

`A175357(A109853(n))`
-/

namespace A382109.P7124865560475829778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175357 (A109853 n).toNat

end

end A382109.P7124865560475829778

/-! ## A382109.P11166039011300952549

`A180075(A034893(n+1))`
-/

namespace A382109.P11166039011300952549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180075 (A034893 (n + 1)).toNat

end

end A382109.P11166039011300952549

/-!
# A382111: Maximum number of moves required to transition from the initial configuration (all disks on the first peg) to any possible configuration in the Towers of Hanoi puzzle with 4 pegs and n disks.

The programs for A382111, there is no canonical definition to state claims against.
-/

/-! ## A382111.P2830698456475630326

`A331282(A000322(n+1))+A007664(n)`
-/

namespace A382111.P2830698456475630326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331282 (A000322 (n + 1)).toNat + A007664 n

end

end A382111.P2830698456475630326

/-! ## A382111.P2218302693871482051

`A199092(A349976(3*n+2))+A007664(n)`
-/

namespace A382111.P2218302693871482051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199092 (A349976 (3 * n + 2)).toNat + A007664 n

end

end A382111.P2218302693871482051

/-! ## A382111.P10485926139500522269

`A010052(A325611(3*n+5))+A007664(n)`
-/

namespace A382111.P10485926139500522269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A325611 (3 * n + 5)).toNat + A007664 n

end

end A382111.P10485926139500522269

/-! ## A382111.P14386967535901281659

`A010051(A119034(n+1))+A007664(n)`
-/

namespace A382111.P14386967535901281659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A119034 (n + 1)).toNat + A007664 n

end

end A382111.P14386967535901281659

/-! ## A382111.P18208367006971177537

`A007664(n)-A178779(A036355(n+1))`
-/

namespace A382111.P18208367006971177537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007664 n - A178779 (A036355 (n + 1)).toNat

end

end A382111.P18208367006971177537

/-!
# A382113: Gray code transformation of the Zeckendorf representation of n.

The programs for A382113, the canonical program `A382113.P6513657586340795000` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382113 has offset 0).

The definition of A382113 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003714, A022290, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A382113.P6513657586340795000

`A022290(A006068(A003714(n)))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A382113

/-- `A022290(A006068(A003714(n)))` -/
def P6513657586340795000.Spec : Prop :=
  ∀ n, P6513657586340795000.a n = A382113 n

theorem P6513657586340795000.correct : P6513657586340795000.Spec := by
  intro n
  simp only [A382113]

end A382113

/-! ## A382113.P9477918600529310077

`A382112(1+n)-1`
-/

namespace A382113.P9477918600529310077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382112 (1 + n) - 1

end

end A382113.P9477918600529310077

namespace A382113

/-- `A382112(1+n)-1` -/
def P9477918600529310077.Spec : Prop :=
  ∀ n, P9477918600529310077.a n = A382113 n

end A382113

/-! ## A382113.P7256734809625337157

`abs(1-A382112(ϕ²-(ϕ-n)))`
-/

namespace A382113.P7256734809625337157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A382112 (SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 - (Real.goldenRatio - (n : ℝ)))).toNat|

end

end A382113.P7256734809625337157

namespace A382113

/-- `abs(1-A382112(ϕ²-(ϕ-n)))` -/
def P7256734809625337157.Spec : Prop :=
  ∀ n, P7256734809625337157.a n = A382113 n

end A382113

/-! ## A382113.P10671715732192417106

`A382116(A343647(n))`
-/

namespace A382113.P10671715732192417106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382116 (A343647 n).toNat

end

end A382113.P10671715732192417106

namespace A382113

/-- `A382116(A343647(n))` -/
def P10671715732192417106.Spec : Prop :=
  ∀ n, P10671715732192417106.a n = A382113 n

end A382113

/-! ## A382113.P11726144014714220701

`A105774(A000201(n+1))-1`
-/

namespace A382113.P11726144014714220701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105774 (A000201 (n + 1)).toNat - 1

end

end A382113.P11726144014714220701

namespace A382113

/-- `A105774(A000201(n+1))-1` -/
def P11726144014714220701.Spec : Prop :=
  ∀ n, P11726144014714220701.a n = A382113 n

end A382113

/-! ## A382113.P17265711399028558003

`A105774(A007067(n+1))-1`
-/

namespace A382113.P17265711399028558003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105774 (A007067 (n + 1)).toNat - 1

end

end A382113.P17265711399028558003

namespace A382113

/-- `A105774(A007067(n+1))-1` -/
def P17265711399028558003.Spec : Prop :=
  ∀ n, P17265711399028558003.a n = A382113 n

end A382113

/-! ## A382113.P8069954346081799903

`A105774(A066096(n+1))-1`
-/

namespace A382113.P8069954346081799903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105774 (A066096 (n + 1)).toNat - 1

end

end A382113.P8069954346081799903

namespace A382113

/-- `A105774(A066096(n+1))-1` -/
def P8069954346081799903.Spec : Prop :=
  ∀ n, P8069954346081799903.a n = A382113 n

end A382113

/-! ## A382113.P15837173129430290889

`A105774(A382116(n+1))-1`
-/

namespace A382113.P15837173129430290889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105774 (A382116 (n + 1)).toNat - 1

end

end A382113.P15837173129430290889

namespace A382113

/-- `A105774(A382116(n+1))-1` -/
def P15837173129430290889.Spec : Prop :=
  ∀ n, P15837173129430290889.a n = A382113 n

end A382113

/-! ## A382113.P13659481812483650486

`A105774(A022342(n+2))-1`
-/

namespace A382113.P13659481812483650486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105774 (A022342 (n + 2)).toNat - 1

end

end A382113.P13659481812483650486

namespace A382113

/-- `A105774(A022342(n+2))-1` -/
def P13659481812483650486.Spec : Prop :=
  ∀ n, P13659481812483650486.a n = A382113 n

end A382113

/-! ## A382113.P4223369693161334057

`A105669(A000201(n+1))-1`
-/

namespace A382113.P4223369693161334057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105669 (A000201 (n + 1)).toNat - 1

end

end A382113.P4223369693161334057

namespace A382113

/-- `A105669(A000201(n+1))-1` -/
def P4223369693161334057.Spec : Prop :=
  ∀ n, P4223369693161334057.a n = A382113 n

end A382113

/-! ## A382113.P14794723908742618622

`A023443(A382112(n+1))`
-/

namespace A382113.P14794723908742618622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A382112 (n + 1)).toNat

end

end A382113.P14794723908742618622

namespace A382113

/-- `A023443(A382112(n+1))` -/
def P14794723908742618622.Spec : Prop :=
  ∀ n, P14794723908742618622.a n = A382113 n

end A382113

/-!
# A382114: Semiperimeter of the unique primitive Pythagorean triple whose inradius is A000108(n) and such that its long leg and its hypotenuse are consecutive natural numbers.

The programs for A382114, the canonical program `A382114.P18285456847627497086` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382114 has offset 0).

The definition of A382114 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382114.P18285456847627497086

`(A000108(n)+1)*(2*A000108(n)+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A382114

/-- `(A000108(n)+1)*(2*A000108(n)+1)` -/
def P18285456847627497086.Spec : Prop :=
  ∀ n, P18285456847627497086.a n = A382114 n

theorem P18285456847627497086.correct : P18285456847627497086.Spec := by
  intro n
  simp only [A382114]

end A382114

/-! ## A382114.P12017848433527676711

`A383957(n)-C(2*n, n)/(n+1)`
-/

namespace A382114.P12017848433527676711
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A383957 n : ℚ) - (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ)

end

end A382114.P12017848433527676711

namespace A382114

/-- `A383957(n)-C(2*n, n)/(n+1)` -/
def P12017848433527676711.Spec : Prop :=
  ∀ n, P12017848433527676711.a n = (A382114 n : ℚ)

end A382114

/-! ## A382114.P1387412426240935099

`A383957(n)-A000108(n)`
-/

namespace A382114.P1387412426240935099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383957 n - A000108 n

end

end A382114.P1387412426240935099

namespace A382114

/-- `A383957(n)-A000108(n)` -/
def P1387412426240935099.Spec : Prop :=
  ∀ n, P1387412426240935099.a n = A382114 n

/-- Found by the tactic `unfold_references`. -/
theorem P1387412426240935099.correct : P1387412426240935099.Spec := by
  intro n
  simp only [A382114, Nat.add_sub_cancel, A382114.P1387412426240935099.a, A382114.P18285456847627497086.a, A000108, A000108.P17551949696095299361.a, A383957, A383957.P8900195989436403223.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382114

/-! ## A382114.P5420055407734267398

`(A000108(n)+1)*A383251(n)`
-/

namespace A382114.P5420055407734267398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000108 n + 1) * A383251 n

end

end A382114.P5420055407734267398

namespace A382114

/-- `(A000108(n)+1)*A383251(n)` -/
def P5420055407734267398.Spec : Prop :=
  ∀ n, P5420055407734267398.a n = A382114 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P5420055407734267398.correct : P5420055407734267398.Spec := by
  sequence_tactic Tactics.offset_window_closers [A382114] [A382114.P5420055407734267398.a, A382114.P18285456847627497086.a] []

end A382114

/-! ## A382114.P554800114139911996

`A383251(n)+A386291(n)-A000108(n)`
-/

namespace A382114.P554800114139911996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383251 n + (A386291 n - A000108 n)

end

end A382114.P554800114139911996

namespace A382114

/-- `A383251(n)+A386291(n)-A000108(n)` -/
def P554800114139911996.Spec : Prop :=
  ∀ n, P554800114139911996.a n = A382114 n

/-- Found by the tactic `unfold_references`. -/
theorem P554800114139911996.correct : P554800114139911996.Spec := by
  intro n
  simp only [A382114, Nat.add_sub_cancel, A382114.P554800114139911996.a, A382114.P18285456847627497086.a, A000108, A000108.P17551949696095299361.a, A383251, A383251.P10776672623636940607.a, A386291, A386291.P6378607592052834356.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382114

/-! ## A382114.P1895338791516872058

`C(abs(A002420(n+1)+1)+3, 2)`
-/

namespace A382114.P1895338791516872058
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (|A002420 (n + 1) + 1| + 3).toNat 2

end

end A382114.P1895338791516872058

namespace A382114

/-- `C(abs(A002420(n+1)+1)+3, 2)` -/
def P1895338791516872058.Spec : Prop :=
  ∀ n, (P1895338791516872058.a n : ℤ) = A382114 n

end A382114

/-! ## A382114.P1091280976106494727

`A381483(n)/A000108(n)`
-/

namespace A382114.P1091280976106494727
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A381483 n : ℚ) / (A000108 n : ℚ)

end

end A382114.P1091280976106494727

namespace A382114

/-- `A381483(n)/A000108(n)` -/
def P1091280976106494727.Spec : Prop :=
  ∀ n, P1091280976106494727.a n = (A382114 n : ℚ)

end A382114

/-!
# A382116: a(n) = floor(n*g+(g-1)/2), where g is the golden ratio.

The programs for A382116, the canonical program `A382116.P12069991739349171750` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382116 has offset 0).

The definition of A382116 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382116.P12069991739349171750

`floor(n*ϕ+(ϕ-1)/2)`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382116

/-- `floor(n*ϕ+(ϕ-1)/2)` -/
def P12069991739349171750.Spec : Prop :=
  ∀ n, P12069991739349171750.a n = A382116 n

theorem P12069991739349171750.correct : P12069991739349171750.Spec := by
  intro n
  simp only [A382116]

end A382116

/-! ## A382116.P12593589392557638258

`fp[round(ϕ*(n+1))]+n`
-/

namespace A382116.P12593589392557638258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (n + 1 : ℝ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + n

end

end A382116.P12593589392557638258

namespace A382116

/-- `fp[round(ϕ*(n+1))]+n` -/
def P12593589392557638258.Spec : Prop :=
  ∀ n, (P12593589392557638258.a n : ℤ) = A382116 n

end A382116

/-! ## A382116.P8306745541109087317

`fp[(n+1)/(acot(2*n+1)+ϕ)]`
-/

namespace A382116.P8306745541109087317
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) / (SequenceMachineLib.acot (2 * n + 1 : ℝ) + Real.goldenRatio)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A382116.P8306745541109087317

namespace A382116

/-- `fp[(n+1)/(acot(2*n+1)+ϕ)]` -/
def P8306745541109087317.Spec : Prop :=
  ∀ n, (P8306745541109087317.a n : ℤ) = A382116 n

end A382116

/-! ## A382116.P13869139003730717628

`fp[(n+1)/(1/(2*n+1)+ϕ)]`
-/

namespace A382116.P13869139003730717628
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) / ((1 / (2 * n + 1 : ℚ) : ℝ) + Real.goldenRatio)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A382116.P13869139003730717628

namespace A382116

/-- `fp[(n+1)/(1/(2*n+1)+ϕ)]` -/
def P13869139003730717628.Spec : Prop :=
  ∀ n, (P13869139003730717628.a n : ℤ) = A382116 n

end A382116

/-! ## A382116.P1308374079961857023

`comp[A189379(1+n)]`
-/

namespace A382116.P1308374079961857023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189379 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A382116.P1308374079961857023

namespace A382116

/-- `comp[A189379(1+n)]` -/
def P1308374079961857023.Spec : Prop :=
  ∀ n, (P1308374079961857023.a n : ℤ) = A382116 n

end A382116

/-! ## A382116.P17120386432490418690

`comp[A004937(n)-1]`
-/

namespace A382116.P17120386432490418690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004937 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A382116.P17120386432490418690

namespace A382116

/-- `comp[A004937(n)-1]` -/
def P17120386432490418690.Spec : Prop :=
  ∀ n, (P17120386432490418690.a n : ℤ) = A382116 n

end A382116

/-! ## A382116.P11179632512296915416

`∑[A166946(n)]+n-1`
-/

namespace A382116.P11179632512296915416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166946 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((n : ℤ) - 1)

end

end A382116.P11179632512296915416

namespace A382116

/-- `∑[A166946(n)]+n-1` -/
def P11179632512296915416.Spec : Prop :=
  ∀ n, P11179632512296915416.a n = A382116 n

end A382116

/-! ## A382116.P11730738710884719039

`comp[A007067(1+n)+n]`
-/

namespace A382116.P11730738710884719039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007067 (1 + n) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A382116.P11730738710884719039

namespace A382116

/-- `comp[A007067(1+n)+n]` -/
def P11730738710884719039.Spec : Prop :=
  ∀ n, (P11730738710884719039.a n : ℤ) = A382116 n

end A382116

/-! ## A382116.P17121088093177354197

`comp[n-(1-A007067(n))]`
-/

namespace A382116.P17121088093177354197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (1 - A007067 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A382116.P17121088093177354197

namespace A382116

/-- `comp[n-(1-A007067(n))]` -/
def P17121088093177354197.Spec : Prop :=
  ∀ n, (P17121088093177354197.a n : ℤ) = A382116 n

end A382116

/-! ## A382116.P14936142424085284803

`comp[floor(A003622(2*(n+1))/2)]`
-/

namespace A382116.P14936142424085284803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A003622 (2 * (n + 1)) : ℚ) / 2⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A382116.P14936142424085284803

namespace A382116

/-- `comp[floor(A003622(2*(n+1))/2)]` -/
def P14936142424085284803.Spec : Prop :=
  ∀ n, (P14936142424085284803.a n : ℤ) = A382116 n

end A382116

/-! ## A382116.P16718609008356743515

`comp[comp[A007064(n+1)]+n]-1`
-/

namespace A382116.P16718609008356743515
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007064 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - 1

end

end A382116.P16718609008356743515

namespace A382116

/-- `comp[comp[A007064(n+1)]+n]-1` -/
def P16718609008356743515.Spec : Prop :=
  ∀ n, P16718609008356743515.a n = A382116 n

end A382116

/-! ## A382116.P17579495831076351282

`∪[A327218(n+1), A004937(n)]`
-/

namespace A382116.P17579495831076351282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004937 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A382116.P17579495831076351282

namespace A382116

/-- `∪[A327218(n+1), A004937(n)]` -/
def P17579495831076351282.Spec : Prop :=
  ∀ n, (P17579495831076351282.a n : ℤ) = A382116 n

end A382116

/-! ## A382116.P14636745204093161700

`∪[A380804(n+1), A004937(n)]`
-/

namespace A382116.P14636745204093161700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380804 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004937 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A382116.P14636745204093161700

namespace A382116

/-- `∪[A380804(n+1), A004937(n)]` -/
def P14636745204093161700.Spec : Prop :=
  ∀ n, (P14636745204093161700.a n : ℤ) = A382116 n

end A382116

/-! ## A382116.P3069799363986971351

`A382113(A343646(n))`
-/

namespace A382116.P3069799363986971351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382113 (A343646 n).toNat

end

end A382116.P3069799363986971351

namespace A382116

/-- `A382113(A343646(n))` -/
def P3069799363986971351.Spec : Prop :=
  ∀ n, P3069799363986971351.a n = A382116 n

end A382116

/-! ## A382116.P9437180175101339066

`record[n+1-A190427(n+1)]`
-/

namespace A382116.P9437180175101339066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A190427 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A382116.P9437180175101339066

namespace A382116

/-- `record[n+1-A190427(n+1)]` -/
def P9437180175101339066.Spec : Prop :=
  ∀ n, P9437180175101339066.a n = A382116 n

end A382116

/-! ## A382116.P14896655370582025039

`A188222(Δ[n²])-(n+1)`
-/

namespace A382116.P14896655370582025039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188222 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - (n + 1 : ℤ)

end

end A382116.P14896655370582025039

namespace A382116

/-- `A188222(Δ[n²])-(n+1)` -/
def P14896655370582025039.Spec : Prop :=
  ∀ n, P14896655370582025039.a n = A382116 n

end A382116

/-! ## A382116.P581319040611154403

`floor((A000201(2*n+1)+7)/2)-4`
-/

namespace A382116.P581319040611154403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000201 (2 * n + 1) + 7 : ℚ) / 2⌋ - 4

end

end A382116.P581319040611154403

namespace A382116

/-- `floor((A000201(2*n+1)+7)/2)-4` -/
def P581319040611154403.Spec : Prop :=
  ∀ n, P581319040611154403.a n = A382116 n

end A382116

/-! ## A382116.P12088593711779299691

`A101803(A003622(n+1))-1`
-/

namespace A382116.P12088593711779299691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101803 (A003622 (n + 1)).toNat - 1

end

end A382116.P12088593711779299691

namespace A382116

/-- `A101803(A003622(n+1))-1` -/
def P12088593711779299691.Spec : Prop :=
  ∀ n, P12088593711779299691.a n = A382116 n

end A382116

/-! ## A382116.P8124711792743708144

`A101803(A007066(n+1))-1`
-/

namespace A382116.P8124711792743708144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101803 (A007066 (n + 1)).toNat - 1

end

end A382116.P8124711792743708144

namespace A382116

/-- `A101803(A007066(n+1))-1` -/
def P8124711792743708144.Spec : Prop :=
  ∀ n, P8124711792743708144.a n = A382116 n

end A382116

/-! ## A382116.P16461166550531882006

`record[floor(n/(A316340(n)+1))]`
-/

namespace A382116.P16461166550531882006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (A316340 n + 1 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A382116.P16461166550531882006

namespace A382116

/-- `record[floor(n/(A316340(n)+1))]` -/
def P16461166550531882006.Spec : Prop :=
  ∀ n, P16461166550531882006.a n = A382116 n

end A382116

/-!
# A382117: a(n) = sum (-1)^(((x - 1)*(y - 1))/4), where x and y are coprime positive integers, equidistant from n, such that x <= y.

The programs for A382117, there is no canonical definition to state claims against.
-/

/-! ## A382117.P17668381763893506038

`and(A004068(A001845(n)), A055034(n+1))`
-/

namespace A382117.P17668381763893506038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004068 (A001845 n).toNat) (A055034 (n + 1))

end

end A382117.P17668381763893506038

/-! ## A382117.P11643166423301552577

`A055034(n+1)%∏{p}[A051049(n+1)+1, #]`
-/

namespace A382117.P11643166423301552577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051049 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055034 (n + 1)) ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ)

end

end A382117.P11643166423301552577

/-! ## A382117.P18274703189335979500

`A055034(n+1)%A104138(A097331(n))`
-/

namespace A382117.P18274703189335979500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055034 (n + 1)) (A104138 (A097331 n).toNat)

end

end A382117.P18274703189335979500

/-! ## A382117.P17649643154094033198

`C(A000010(n+1), A168532(A000079(n)))`
-/

namespace A382117.P17649643154094033198
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000010 (n + 1)).toNat (A168532 (A000079 n).toNat).toNat

end

end A382117.P17649643154094033198

/-! ## A382117.P8648731486256321154

`C(A000010(n+1), A158821(A274638(n)))`
-/

namespace A382117.P8648731486256321154
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000010 (n + 1)).toNat (A158821 (A274638 n).toNat).toNat

end

end A382117.P8648731486256321154

/-!
# A382118: Prime indices k such that prime(k) and prime(k) + 9 are anagrams.

The programs for A382118, the canonical program `A382118.P6433040917030261749` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382118 has offset 1).

The definition of A382118 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 942 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A382118.P6433040917030261749

`p?[A379208(n+1)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A382118

/-- `p?[A379208(n+1)]` -/
def P6433040917030261749.Spec : Prop :=
  ∀ n, P6433040917030261749.a n = A382118 (n + 1)

theorem P6433040917030261749.correct : P6433040917030261749.Spec := by
  intro n
  simp only [A382118, Nat.add_sub_cancel]

end A382118

/-! ## A382118.P10927886011305682293

`∩[A000040(n+1), A379208(n+1)]`
-/

namespace A382118.P10927886011305682293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P10927886011305682293

namespace A382118

/-- `∩[A000040(n+1), A379208(n+1)]` -/
def P10927886011305682293.Spec : Prop :=
  ∀ n, (P10927886011305682293.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P11191134311016941719

`∩[A004139(n+1), A379208(n+1)]`
-/

namespace A382118.P11191134311016941719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P11191134311016941719

namespace A382118

/-- `∩[A004139(n+1), A379208(n+1)]` -/
def P11191134311016941719.Spec : Prop :=
  ∀ n, (P11191134311016941719.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P9936253239869537768

`∩[A006005(n+1), A379208(n+1)]`
-/

namespace A382118.P9936253239869537768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P9936253239869537768

namespace A382118

/-- `∩[A006005(n+1), A379208(n+1)]` -/
def P9936253239869537768.Spec : Prop :=
  ∀ n, (P9936253239869537768.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P16698300552687908115

`∩[A008578(n+1), A379208(n+1)]`
-/

namespace A382118.P16698300552687908115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P16698300552687908115

namespace A382118

/-- `∩[A008578(n+1), A379208(n+1)]` -/
def P16698300552687908115.Spec : Prop :=
  ∀ n, (P16698300552687908115.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P11356684955613910197

`∩[A045319(n+1), A379208(n+1)]`
-/

namespace A382118.P11356684955613910197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P11356684955613910197

namespace A382118

/-- `∩[A045319(n+1), A379208(n+1)]` -/
def P11356684955613910197.Spec : Prop :=
  ∀ n, (P11356684955613910197.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P2230868677287746242

`∩[A045344(n+1), A379208(n+1)]`
-/

namespace A382118.P2230868677287746242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P2230868677287746242

namespace A382118

/-- `∩[A045344(n+1), A379208(n+1)]` -/
def P2230868677287746242.Spec : Prop :=
  ∀ n, (P2230868677287746242.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P4495048172301187863

`∩[A046022(n+1), A379208(n+1)]`
-/

namespace A382118.P4495048172301187863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P4495048172301187863

namespace A382118

/-- `∩[A046022(n+1), A379208(n+1)]` -/
def P4495048172301187863.Spec : Prop :=
  ∀ n, (P4495048172301187863.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P17284796373693208808

`∩[A051948(n+1), A379208(n+1)]`
-/

namespace A382118.P17284796373693208808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P17284796373693208808

namespace A382118

/-- `∩[A051948(n+1), A379208(n+1)]` -/
def P17284796373693208808.Spec : Prop :=
  ∀ n, (P17284796373693208808.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P1864752493227861350

`∩[A053813(n+1), A379208(n+1)]`
-/

namespace A382118.P1864752493227861350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P1864752493227861350

namespace A382118

/-- `∩[A053813(n+1), A379208(n+1)]` -/
def P1864752493227861350.Spec : Prop :=
  ∀ n, (P1864752493227861350.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P15722882250427728388

`∩[A060634(n+1), A379208(n+1)]`
-/

namespace A382118.P15722882250427728388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060634 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P15722882250427728388

namespace A382118

/-- `∩[A060634(n+1), A379208(n+1)]` -/
def P15722882250427728388.Spec : Prop :=
  ∀ n, (P15722882250427728388.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P7662110434734134379

`∩[A062972(n+1), A379208(n+1)]`
-/

namespace A382118.P7662110434734134379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P7662110434734134379

namespace A382118

/-- `∩[A062972(n+1), A379208(n+1)]` -/
def P7662110434734134379.Spec : Prop :=
  ∀ n, (P7662110434734134379.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P5235457552776767721

`∩[A064728(n+1), A379208(n+1)]`
-/

namespace A382118.P5235457552776767721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064728 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P5235457552776767721

namespace A382118

/-- `∩[A064728(n+1), A379208(n+1)]` -/
def P5235457552776767721.Spec : Prop :=
  ∀ n, (P5235457552776767721.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P16118851798524553973

`∩[A065091(n+1), A379208(n+1)]`
-/

namespace A382118.P16118851798524553973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P16118851798524553973

namespace A382118

/-- `∩[A065091(n+1), A379208(n+1)]` -/
def P16118851798524553973.Spec : Prop :=
  ∀ n, (P16118851798524553973.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P2943737799491229627

`∩[A065396(n+1), A379208(n+1)]`
-/

namespace A382118.P2943737799491229627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P2943737799491229627

namespace A382118

/-- `∩[A065396(n+1), A379208(n+1)]` -/
def P2943737799491229627.Spec : Prop :=
  ∀ n, (P2943737799491229627.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P6278502400834469646

`∩[A066542(n+1), A379208(n+1)]`
-/

namespace A382118.P6278502400834469646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P6278502400834469646

namespace A382118

/-- `∩[A066542(n+1), A379208(n+1)]` -/
def P6278502400834469646.Spec : Prop :=
  ∀ n, (P6278502400834469646.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P2086045684930798443

`∩[A174090(n+1), A379208(n+1)]`
-/

namespace A382118.P2086045684930798443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382118.P2086045684930798443

namespace A382118

/-- `∩[A174090(n+1), A379208(n+1)]` -/
def P2086045684930798443.Spec : Prop :=
  ∀ n, (P2086045684930798443.a n : ℤ) = A382118 (n + 1)

end A382118

/-! ## A382118.P107917854349951030

`filter[A379208(n+1), A010051(#)]`
-/

namespace A382118.P107917854349951030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A382118.P107917854349951030

namespace A382118

/-- `filter[A379208(n+1), A010051(#)]` -/
def P107917854349951030.Spec : Prop :=
  ∀ n, P107917854349951030.a n = A382118 (n + 1)

end A382118

/-! ## A382118.P2648018631878968926

`filter[A379208(n+1), A323152(#)]`
-/

namespace A382118.P2648018631878968926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A382118.P2648018631878968926

namespace A382118

/-- `filter[A379208(n+1), A323152(#)]` -/
def P2648018631878968926.Spec : Prop :=
  ∀ n, P2648018631878968926.a n = A382118 (n + 1)

end A382118

/-! ## A382118.P809231008601250319

`filter[A379208(n+1), A323153(#)]`
-/

namespace A382118.P809231008601250319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379208 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A382118.P809231008601250319

namespace A382118

/-- `filter[A379208(n+1), A323153(#)]` -/
def P809231008601250319.Spec : Prop :=
  ∀ n, P809231008601250319.a n = A382118 (n + 1)

end A382118

/-!
# A382119: Numbers k = x*y such that (x*2^k - 1)*(y*2^k - 1) is semiprime.

The programs for A382119, there is no canonical definition to state claims against.
-/

/-! ## A382119.P16244894676597039304

`∑[∏[1+C(n, 3)]]+1`
-/

namespace A382119.P16244894676597039304
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.choose n 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A382119.P16244894676597039304

/-!
# A382120: Numbers k in A024619 such that there exists a prime p | k for which p^(m+1) == r (mod k), where r is also in A024619, and a prime q | k for which q^(m+1) == r (mod k), where r is a prime power.

The programs for A382120, there is no canonical definition to state claims against.
-/

/-! ## A382120.P16845232693450069195

`lt[A207088(n+1), A372651(A000010(n+1))]`
-/

namespace A382120.P16845232693450069195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207088 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372651 (A000010 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A382120.P16845232693450069195

/-!
# A382122: G.f. satisfies Sum_{n>=0} x^n * abs(1/A(x)^n) = C(x), where C(x) = 1 + x*C(x)^2 and abs(F(x)) equals the series expansion formed by the unsigned coefficients in F(x).

The programs for A382122, there is no canonical definition to state claims against.
-/

/-! ## A382122.P10310551362226857226

`A112689(A263582(n+1))`
-/

namespace A382122.P10310551362226857226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112689 (A263582 (n + 1)).toNat

end

end A382122.P10310551362226857226

/-! ## A382122.P15619214810120477683

`A026806(A263582(n+1)+1)-1`
-/

namespace A382122.P15619214810120477683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026806 (A263582 (n + 1) + 1).toNat - 1

end

end A382122.P15619214810120477683

/-! ## A382122.P3273864676926870980

`A008620(A000079(n)²-A162551(n))`
-/

namespace A382122.P3273864676926870980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A000079 n ^ 2 - A162551 n).toNat

end

end A382122.P3273864676926870980

/-!
# A382123: a(n) = sigma(n)*sigma(2*n)/3 for n >= 1.

The programs for A382123, the canonical program `A382123.P171162339606438149` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382123 has offset 1).

The definition of A382123 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382123.P171162339606438149

`A000203(n+1)*A062731(n+1)/3`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A382123

/-- `A000203(n+1)*A062731(n+1)/3` -/
def P171162339606438149.Spec : Prop :=
  ∀ n, P171162339606438149.a n = (A382123 (n + 1) : ℚ)

end A382123

/-! ## A382123.P6988297066863443541

`A000203(n+1)*A000203(2*(n+1))/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A382123.P6988297066863443541
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) * A000203 (2 * (n + 1)) : ℚ) / 3

end

end A382123.P6988297066863443541

namespace A382123

/-- `A000203(n+1)*A000203(2*(n+1))/3` -/
def P6988297066863443541.Spec : Prop :=
  ∀ n, P6988297066863443541.a n = (A382123 (n + 1) : ℚ)

end A382123

/-! ## A382123.P7855636891464248944

`∑{d}[n+1, #*A065766((n+1)/#)]`
-/

namespace A382123.P7855636891464248944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A065766 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A382123.P7855636891464248944

namespace A382123

/-- `∑{d}[n+1, #*A065766((n+1)/#)]` -/
def P7855636891464248944.Spec : Prop :=
  ∀ n, P7855636891464248944.a n = A382123 (n + 1)

end A382123

/-! ## A382123.P11877425471066416697

`∑{d}[n+1, A064987(#)*A206787((n+1)/#)]`
-/

namespace A382123.P11877425471066416697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A064987 d * A206787 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A382123.P11877425471066416697

namespace A382123

/-- `∑{d}[n+1, A064987(#)*A206787((n+1)/#)]` -/
def P11877425471066416697.Spec : Prop :=
  ∀ n, P11877425471066416697.a n = A382123 (n + 1)

end A382123

/-! ## A382123.P14687359484179397948

`A255588(A000203(n+1)*A062731(n+1))`
-/

namespace A382123.P14687359484179397948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255588 (A000203 (n + 1) * A062731 (n + 1)).toNat

end

end A382123.P14687359484179397948

namespace A382123

/-- `A255588(A000203(n+1)*A062731(n+1))` -/
def P14687359484179397948.Spec : Prop :=
  ∀ n, P14687359484179397948.a n = A382123 (n + 1)

end A382123

/-!
# A382124: G.f. A(x) = exp( Sum_{n>=1} sigma(n)*sigma(2*n)/3 * x^n/n ), where sigma(n) = A000203(n) is the sum of the divisors of n.

The programs for A382124, there is no canonical definition to state claims against.
-/

/-! ## A382124.P9588499597719888276

`A190899(A198785(n))`
-/

namespace A382124.P9588499597719888276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190899 (A198785 n).toNat

end

end A382124.P9588499597719888276

/-! ## A382124.P4830535112306210522

`A371167(A000740(n+1))`
-/

namespace A382124.P4830535112306210522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371167 (A000740 (n + 1)).toNat

end

end A382124.P4830535112306210522

/-! ## A382124.P12416679618076947740

`A356720(A265385(n+1))`
-/

namespace A382124.P12416679618076947740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356720 (A265385 (n + 1)).toNat

end

end A382124.P12416679618076947740

/-!
# A382125: G.f. A(x) = exp( Sum_{n>=1} sigma(n)*sigma(2*n) * x^n/n ), where sigma(n) = A000203(n) is the sum of the divisors of n.

The programs for A382125, there is no canonical definition to state claims against.
-/

/-! ## A382125.P16193476190154875160

`A000006(A133646(n))`
-/

namespace A382125.P16193476190154875160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (A133646 n).toNat

end

end A382125.P16193476190154875160

/-!
# A382126: G.f. satisfies A(x) = A(x^2)*A(x^3) / (1-x).

The programs for A382126, there is no canonical definition to state claims against.
-/

/-! ## A382126.P2657366407448312784

`A100883(n)+A046660(A157405(n))`
-/

namespace A382126.P2657366407448312784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100883 n + A046660 (A157405 n).toNat

end

end A382126.P2657366407448312784

/-! ## A382126.P5077100052895537482

`A171111(A202784(n))+A100883(n)`
-/

namespace A382126.P5077100052895537482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171111 (A202784 n).toNat + A100883 n

end

end A382126.P5077100052895537482

/-! ## A382126.P4526427994328590820

`A333382(A078671(n+3))+A317256(n)`
-/

namespace A382126.P4526427994328590820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333382 (A078671 (n + 3)).toNat + A317256 n

end

end A382126.P4526427994328590820

/-! ## A382126.P5931074193791228836

`A100883(n)+char[A007970(A340117(n)+1)]`
-/

namespace A382126.P5931074193791228836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007970 (A340117 n + 1).toNat

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100883 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A382126.P5931074193791228836

/-! ## A382126.P15079977672577651290

`A375933(A100883(3*n+4))+A100883(n)`
-/

namespace A382126.P15079977672577651290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375933 (A100883 (3 * n + 4)).toNat + A100883 n

end

end A382126.P15079977672577651290

/-!
# A382128: Fractalization of the Recamán sequence.

The programs for A382128, there is no canonical definition to state claims against.
-/

/-! ## A382128.P12187891882714129204

`A005132(floor(n/(xor(n, n+1)+1)))`
-/

namespace A382128.P12187891882714129204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005132 ⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋.toNat

end

end A382128.P12187891882714129204

/-! ## A382128.P11681970429555369021

`A063733(round((n+1)/(xor(n, n+1)+1)))-1`
-/

namespace A382128.P11681970429555369021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063733 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ))).toNat - 1

end

end A382128.P11681970429555369021

/-! ## A382128.P944477718796961179

`A334950(A000265(n+1))`
-/

namespace A382128.P944477718796961179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334950 (A000265 (n + 1)).toNat

end

end A382128.P944477718796961179

/-! ## A382128.P18131946611259660819

`A279027(A353791(n+1))`
-/

namespace A382128.P18131946611259660819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279027 (A353791 (n + 1)).toNat

end

end A382128.P18131946611259660819

/-!
# A382129: Fractalization of the prime numbers.

The programs for A382129, the canonical program `A382129.P11262417196826873827` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382129 has offset 1).

The definition of A382129 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003602, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A382129.P11262417196826873827

`A000040(A003602(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A382129

/-- `A000040(A003602(n+1))` -/
def P11262417196826873827.Spec : Prop :=
  ∀ n, P11262417196826873827.a n = A382129 (n + 1)

theorem P11262417196826873827.correct : P11262417196826873827.Spec := by
  intro n
  simp only [A382129, Nat.add_sub_cancel]

end A382129

/-! ## A382129.P2115595618504267862

`A109763(floor(n/2^val(n+1, 2))+1)`
-/

namespace A382129.P2115595618504267862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109763 (⌊(n : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)⌋ + 1).toNat

end

end A382129.P2115595618504267862

namespace A382129

/-- `A109763(floor(n/2^val(n+1, 2))+1)` -/
def P2115595618504267862.Spec : Prop :=
  ∀ n, P2115595618504267862.a n = A382129 (n + 1)

end A382129

/-! ## A382129.P16633229517422283755

`A073846(floor(n/2^val(n+1, 2))+2)`
-/

namespace A382129.P16633229517422283755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (⌊(n : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)⌋ + 2).toNat

end

end A382129.P16633229517422283755

namespace A382129

/-- `A073846(floor(n/2^val(n+1, 2))+2)` -/
def P16633229517422283755.Spec : Prop :=
  ∀ n, P16633229517422283755.a n = A382129 (n + 1)

end A382129

/-! ## A382129.P2797112461638120373

`A000040(1+floor(n/(xor(n, n+1)+1)))`
-/

namespace A382129.P2797112461638120373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (1 + ⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋).toNat

end

end A382129.P2797112461638120373

namespace A382129

/-- `A000040(1+floor(n/(xor(n, n+1)+1)))` -/
def P2797112461638120373.Spec : Prop :=
  ∀ n, P2797112461638120373.a n = A382129 (n + 1)

end A382129

/-! ## A382129.P2268534374159875488

`A008578(2+floor(n/(xor(n, n+1)+1)))`
-/

namespace A382129.P2268534374159875488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (2 + ⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋).toNat

end

end A382129.P2268534374159875488

namespace A382129

/-- `A008578(2+floor(n/(xor(n, n+1)+1)))` -/
def P2268534374159875488.Spec : Prop :=
  ∀ n, P2268534374159875488.a n = A382129 (n + 1)

end A382129

/-! ## A382129.P10320617368969047387

`A158611(floor(n/(xor(n, n+1)+1))+3)`
-/

namespace A382129.P10320617368969047387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋ + 3).toNat

end

end A382129.P10320617368969047387

namespace A382129

/-- `A158611(floor(n/(xor(n, n+1)+1))+3)` -/
def P10320617368969047387.Spec : Prop :=
  ∀ n, P10320617368969047387.a n = A382129 (n + 1)

end A382129

/-! ## A382129.P8142413322217445384

`A219606((n+1)/2^val(n+1, 2)+1)`
-/

namespace A382129.P8142413322217445384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219606 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ) + 1)).toNat

end

end A382129.P8142413322217445384

namespace A382129

/-- `A219606((n+1)/2^val(n+1, 2)+1)` -/
def P8142413322217445384.Spec : Prop :=
  ∀ n, P8142413322217445384.a n = A382129 (n + 1)

end A382129

/-! ## A382129.P14521279664771144184

`A067747(A000265(n+1))`
-/

namespace A382129.P14521279664771144184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (A000265 (n + 1)).toNat

end

end A382129.P14521279664771144184

namespace A382129

/-- `A067747(A000265(n+1))` -/
def P14521279664771144184.Spec : Prop :=
  ∀ n, P14521279664771144184.a n = A382129 (n + 1)

end A382129

/-! ## A382129.P13236571264341465652

`A063934(A322250(n+1))`
-/

namespace A382129.P13236571264341465652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063934 (A322250 (n + 1)).toNat

end

end A382129.P13236571264341465652

namespace A382129

/-- `A063934(A322250(n+1))` -/
def P13236571264341465652.Spec : Prop :=
  ∀ n, P13236571264341465652.a n = A382129 (n + 1)

end A382129

/-! ## A382129.P5566265258544692140

`A181363(A349102(n+1))`
-/

namespace A382129.P5566265258544692140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181363 (A349102 (n + 1)).toNat

end

end A382129.P5566265258544692140

namespace A382129

/-- `A181363(A349102(n+1))` -/
def P5566265258544692140.Spec : Prop :=
  ∀ n, P5566265258544692140.a n = A382129 (n + 1)

end A382129

/-! ## A382129.P12381301463898213494

`A045965(A181363(n+1))`
-/

namespace A382129.P12381301463898213494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045965 (A181363 (n + 1)).toNat

end

end A382129.P12381301463898213494

namespace A382129

/-- `A045965(A181363(n+1))` -/
def P12381301463898213494.Spec : Prop :=
  ∀ n, P12381301463898213494.a n = A382129 (n + 1)

end A382129

/-! ## A382129.P18129520046120701472

`A069577(A213642(n+1))`
-/

namespace A382129.P18129520046120701472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069577 (A213642 (n + 1)).toNat

end

end A382129.P18129520046120701472

namespace A382129

/-- `A069577(A213642(n+1))` -/
def P18129520046120701472.Spec : Prop :=
  ∀ n, P18129520046120701472.a n = A382129 (n + 1)

end A382129

/-! ## A382129.P794438841893722863

`A104887(A249725(n+1))`
-/

namespace A382129.P794438841893722863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104887 (A249725 (n + 1)).toNat

end

end A382129.P794438841893722863

namespace A382129

/-- `A104887(A249725(n+1))` -/
def P794438841893722863.Spec : Prop :=
  ∀ n, P794438841893722863.a n = A382129 (n + 1)

end A382129

/-! ## A382129.P2732673358815033043

`A037126(A209268(n+1))`
-/

namespace A382129.P2732673358815033043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037126 (A209268 (n + 1)).toNat

end

end A382129.P2732673358815033043

namespace A382129

/-- `A037126(A209268(n+1))` -/
def P2732673358815033043.Spec : Prop :=
  ∀ n, P2732673358815033043.a n = A382129 (n + 1)

end A382129

/-! ## A382129.P6719900738502319344

`A071956(A191871(n+1))`
-/

namespace A382129.P6719900738502319344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071956 (A191871 (n + 1)).toNat

end

end A382129.P6719900738502319344

namespace A382129

/-- `A071956(A191871(n+1))` -/
def P6719900738502319344.Spec : Prop :=
  ∀ n, P6719900738502319344.a n = A382129 (n + 1)

end A382129

/-!
# A382130: Fractalization of the golden ratio.

The programs for A382130, there is no canonical definition to state claims against.
-/

/-! ## A382130.P2103567678306699125

`A001622(((n+1)/xor(n, or(n, n+1))-1)/2)`
-/

namespace A382130.P2103567678306699125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001622 ((SequenceMachineLib.roundAway (((n + 1 : ℚ) / (Nat.xor n (Nat.lor n (n + 1)) : ℚ) - 1) / 2)).toNat + 1)

end

end A382130.P2103567678306699125

/-! ## A382130.P9082913548288465040

`A098369(C(floor(n/(xor(n, n+1)+1))+1, 2))`
-/

namespace A382130.P9082913548288465040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098369 (Nat.choose (⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋ + 1).toNat 2)

end

end A382130.P9082913548288465040

/-! ## A382130.P2696835376968004201

`A095713(A249725(n+1))`
-/

namespace A382130.P2696835376968004201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095713 (A249725 (n + 1)).toNat

end

end A382130.P2696835376968004201

/-! ## A382130.P7569746200682976337

`A138116(A209268(n+1))`
-/

namespace A382130.P7569746200682976337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138116 (A209268 (n + 1)).toNat

end

end A382130.P7569746200682976337

/-!
# A382131: Complement of A381767.

The programs for A382131, there is no canonical definition to state claims against.
-/

/-! ## A382131.P6544447832203161057

`A387243(1+n)+1+n`
-/

namespace A382131.P6544447832203161057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387243 (1 + n) + 1 + (n : ℤ)

end

end A382131.P6544447832203161057

/-! ## A382131.P16727211193879673379

`comp[A381767(n+1)-1]+1`
-/

namespace A382131.P16727211193879673379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381767 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A382131.P16727211193879673379

/-! ## A382131.P17210228859988393242

`∩[comp[A381767(n+1)], A389544(n+1)]`
-/

namespace A382131.P17210228859988393242
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381767 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389544 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A382131.P17210228859988393242

/-!
# A382132: Centered pentagonal numbers which are semiprimes.

The programs for A382132, there is no canonical definition to state claims against.
-/

/-! ## A382132.P7078631069969491930

`∩[A001358(n+1), A005891(n)]`
-/

namespace A382132.P7078631069969491930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005891 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382132.P7078631069969491930

/-! ## A382132.P14007291382147312370

`∩[A241013(n+1), A005891(n)]`
-/

namespace A382132.P14007291382147312370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241013 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005891 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382132.P14007291382147312370

/-! ## A382132.P2848746338809177823

`∩[A241013(n+1), A330133(n)]`
-/

namespace A382132.P2848746338809177823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241013 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330133 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382132.P2848746338809177823

/-! ## A382132.P10709764171630555595

`filter[A005891(n), A064911(#)]`
-/

namespace A382132.P10709764171630555595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005891 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A382132.P10709764171630555595

/-! ## A382132.P15798670562360886721

`filter[A028895(n)+1, A064911(#)]`
-/

namespace A382132.P15798670562360886721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028895 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A382132.P15798670562360886721

/-! ## A382132.P14378022561324981756

`filter[A087099(2*n+1), A064911(#)]`
-/

namespace A382132.P14378022561324981756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087099 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A382132.P14378022561324981756

/-! ## A382132.P11999748847403025880

`filter[A111712(2*n+1), A064911(#)]`
-/

namespace A382132.P11999748847403025880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111712 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A382132.P11999748847403025880

/-! ## A382132.P10180529032326656556

`filter[A330133(2*n+1), A064911(#)]`
-/

namespace A382132.P10180529032326656556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330133 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A382132.P10180529032326656556

/-!
# A382133: Products of 4 distinct primes that are the average of two consecutive primes.

The programs for A382133, the canonical program `A382133.P15663710745626438162` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382133 has offset 1).

The definition of A382133 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1061 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A382133.P15663710745626438162

`∩[A046386(n+1), A162800(n)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A382133

/-- `∩[A046386(n+1), A162800(n)]` -/
def P15663710745626438162.Spec : Prop :=
  ∀ n, (P15663710745626438162.a n : ℤ) = A382133 (n + 1)

theorem P15663710745626438162.correct : P15663710745626438162.Spec := by
  intro n
  simp only [A382133, Nat.add_sub_cancel]

end A382133

/-! ## A382133.P14126341629674805164

`∩[A024675(n+1), A046386(n+1)]`
-/

namespace A382133.P14126341629674805164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046386 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382133.P14126341629674805164

namespace A382133

/-- `∩[A024675(n+1), A046386(n+1)]` -/
def P14126341629674805164.Spec : Prop :=
  ∀ n, (P14126341629674805164.a n : ℤ) = A382133 (n + 1)

end A382133

/-! ## A382133.P1254388408814550175

`∩[A046386(n+1), A162735(n+1)]`
-/

namespace A382133.P1254388408814550175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046386 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162735 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382133.P1254388408814550175

namespace A382133

/-- `∩[A046386(n+1), A162735(n+1)]` -/
def P1254388408814550175.Spec : Prop :=
  ∀ n, (P1254388408814550175.a n : ℤ) = A382133 (n + 1)

end A382133

/-! ## A382133.P11717485216846063286

`∩[A046386(n+1), A145025(n+1)]`
-/

namespace A382133.P11717485216846063286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046386 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145025 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382133.P11717485216846063286

namespace A382133

/-- `∩[A046386(n+1), A145025(n+1)]` -/
def P11717485216846063286.Spec : Prop :=
  ∀ n, (P11717485216846063286.a n : ℤ) = A382133 (n + 1)

end A382133

/-! ## A382133.P3158001779339101295

`∩[A151797(n+1), A162800(n)]`
-/

namespace A382133.P3158001779339101295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151797 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162800 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382133.P3158001779339101295

namespace A382133

/-- `∩[A151797(n+1), A162800(n)]` -/
def P3158001779339101295.Spec : Prop :=
  ∀ n, (P3158001779339101295.a n : ℤ) = A382133 (n + 1)

end A382133

/-!
# A382134: Number of completely asymmetric matchings (not containing centered or coupled arcs) of [2n].

The programs for A382134, there is no canonical definition to state claims against.
-/

/-! ## A382134.P14365605439335217808

`2^n*A001205(n)`
-/

namespace A382134.P14365605439335217808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A001205 n

end

end A382134.P14365605439335217808

/-! ## A382134.P12512397443281258830

`2^n*A144161(∑[n]+n)`
-/

namespace A382134.P12512397443281258830
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A144161 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A382134.P12512397443281258830

/-! ## A382134.P10546381739972815552

`A001205(n)*A011782(n+1)`
-/

namespace A382134.P10546381739972815552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001205 n * A011782 (n + 1)

end

end A382134.P10546381739972815552

/-! ## A382134.P17423278703990777839

`A144161(A000096(n))*2^n`
-/

namespace A382134.P17423278703990777839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144161 (A000096 n).toNat * (2 ^ n : ℤ)

end

end A382134.P17423278703990777839

/-! ## A382134.P1240208886823498251

`A001205(n)*A016116(2*n+1)`
-/

namespace A382134.P1240208886823498251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001205 n * A016116 (2 * n + 1)

end

end A382134.P1240208886823498251

/-! ## A382134.P18298613389199112732

`A001205(n)*A059268(A001105(n))`
-/

namespace A382134.P18298613389199112732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001205 n * A059268 (A001105 n).toNat

end

end A382134.P18298613389199112732

/-! ## A382134.P7414792042453624490

`A001205(n)*A156552(A000040(n+1))`
-/

namespace A382134.P7414792042453624490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001205 n * A156552 (A000040 (n + 1)).toNat

end

end A382134.P7414792042453624490

/-!
# A382135: Square array read by antidiagonals: T(n,k) = S(n+k) - S(n) - S(k) - min(n,k), where S(k) = A000788(k-1).

The programs for A382135, there is no canonical definition to state claims against.
-/

/-! ## A382135.P4551371297677962025

`A062301(A059366(n))`
-/

namespace A382135.P4551371297677962025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062301 (A059366 n).toNat

end

end A382135.P4551371297677962025

/-! ## A382135.P11179604657982089987

`A092248(A085881(n))`
-/

namespace A382135.P11179604657982089987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092248 (A085881 n).toNat

end

end A382135.P11179604657982089987

/-! ## A382135.P3148878672973572338

`A138712(A098509(n))`
-/

namespace A382135.P3148878672973572338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138712 (A098509 n).toNat

end

end A382135.P3148878672973572338

/-! ## A382135.P11199695611562606635

`A179010(A156197(n))`
-/

namespace A382135.P11199695611562606635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179010 (A156197 n).toNat

end

end A382135.P11199695611562606635

/-!
# A382136: Number of triples of non-crossing lattice paths from (0,0) to (n,n) using (1,0) and (0,1) as steps.

The programs for A382136, there is no canonical definition to state claims against.
-/

/-! ## A382136.P15171286106827174424

`A056939(∑[4*n])`
-/

namespace A382136.P15171286106827174424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056939 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A382136.P15171286106827174424

/-! ## A382136.P5584759114512699938

`A359363(2*(n+1)²)`
-/

namespace A382136.P5584759114512699938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359363 (2 * (n + 1) ^ 2)

end

end A382136.P5584759114512699938

/-! ## A382136.P15288069268279655265

`C(2*n, n)/(n+1)*A001246(n+1)`
-/

namespace A382136.P15288069268279655265
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ) * (A001246 (n + 1) : ℚ)

end

end A382136.P15288069268279655265

/-! ## A382136.P13268309781163334357

`C(2*n, n)/(n+1)*A000108(n+1)²`
-/

namespace A382136.P13268309781163334357
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ) * (A000108 (n + 1) ^ 2 : ℚ)

end

end A382136.P13268309781163334357

/-! ## A382136.P9931420772543700307

`C(2*n, n)/(n+1)*A168491(n+1)²`
-/

namespace A382136.P9931420772543700307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ) * (A168491 (n + 1) ^ 2 : ℚ)

end

end A382136.P9931420772543700307

/-! ## A382136.P8074780225215874420

`C(2*n, n)/(n+1)*A120588(n+2)²`
-/

namespace A382136.P8074780225215874420
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ) * (A120588 (n + 2) ^ 2 : ℚ)

end

end A382136.P8074780225215874420

/-! ## A382136.P5248713553343951592

`C(2*n, n)/(n+1)*A028303(2*(n+1))²`
-/

namespace A382136.P5248713553343951592
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ) * (A028303 (2 * (n + 1)) ^ 2 : ℚ)

end

end A382136.P5248713553343951592

/-! ## A382136.P13157161871924637678

`∑{#}[n, C(n, #)²]/(n+1)*A126120(2*(n+1))²`
-/

namespace A382136.P13157161871924637678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k ^ 2 : ℕ) : ℚ) / (n + 1 : ℚ) * (A126120 (2 * (n + 1)) ^ 2 : ℚ)

end

end A382136.P13157161871924637678

/-! ## A382136.P1029725492797132209

`∑{#}[n, C(n, #)²]/(n+1)*A208355(2*n+1)²`
-/

namespace A382136.P1029725492797132209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k ^ 2 : ℕ) : ℚ) / (n + 1 : ℚ) * (A208355 (2 * n + 1) ^ 2 : ℚ)

end

end A382136.P1029725492797132209

/-! ## A382136.P17494173957416380226

`record[A106566(n)]*A005568(n)`
-/

namespace A382136.P17494173957416380226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106566 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A005568 n

end

end A382136.P17494173957416380226

/-!
# A382138: a(n) = A381800(n) - A381798(n).

The programs for A382138, there is no canonical definition to state claims against.
-/

/-! ## A382138.P2033886451854517304

`A381800(n+1)-A381798(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A382138.P2033886451854517304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381800 (n + 1) - A381798 (n + 1)

end

end A382138.P2033886451854517304

/-! ## A382138.P10676210638256559985

`1-A381802(n+1)+n-A381798(n+1)`
-/

namespace A382138.P10676210638256559985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A381802 (n + 1) + (n : ℤ) - A381798 (n + 1)

end

end A382138.P10676210638256559985

/-! ## A382138.P10356868654663384301

`A010846(n+1)+A381804(n+1)-A381798(n+1)`
-/

namespace A382138.P10356868654663384301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010846 (n + 1) + (A381804 (n + 1) - A381798 (n + 1))

end

end A382138.P10356868654663384301

/-! ## A382138.P1410255092448159468

`A051953(n+1)+1-A381803(n+1)-A381798(n+1)`
-/

namespace A382138.P1410255092448159468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 1) + 1 - A381803 (n + 1) - A381798 (n + 1)

end

end A382138.P1410255092448159468

/-! ## A382138.P13800624944822388068

`Δ[lt[A381801(n+1), 1]]-A381798(n+1)`
-/

namespace A382138.P13800624944822388068
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381801 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A381798 (n + 1)

end

end A382138.P13800624944822388068

/-!
# A382139: Number of matchings of [2n] with no coupled arcs.

The programs for A382139, there is no canonical definition to state claims against.
-/

/-! ## A382139.P17120718837748446095

`or(1, A343379(A051890(n)))`
-/

namespace A382139.P17120718837748446095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A343379 (A051890 n).toNat)

end

end A382139.P17120718837748446095

/-! ## A382139.P105053916162126512

`A097992((1-A147704(n))²)`
-/

namespace A382139.P105053916162126512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097992 ((1 - A147704 n) ^ 2).toNat

end

end A382139.P105053916162126512

/-!
# A382140: Number of facets of the semigroup S_1 arising in studying the "saturation question" for the Lie group A_n.

The programs for A382140, there is no canonical definition to state claims against.
-/

/-! ## A382140.P5105192853613175839

`∑[A112532(n+2)+3]`
-/

namespace A382140.P5105192853613175839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112532 (n + 2) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382140.P5105192853613175839

/-!
# A382141: Number of extremal rays of the semigroup S_1 arising in studying the "saturation question" for the Lie group A_n.

The programs for A382141, there is no canonical definition to state claims against.
-/

/-! ## A382141.P2057907157530856559

`14*a(n-3)` with `a(0)=3, a(1)=8, a(2)=18`
-/

namespace A382141.P2057907157530856559
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 8, 18] fun n a =>
  14 * a (n - 3)

end

end A382141.P2057907157530856559

/-!
# A382148: Index of first occurrence of n in A381238, or -1 if n does not appear there.

The programs for A382148, there is no canonical definition to state claims against.
-/

/-! ## A382148.P7889730284444434369

`fo[A381238(n)-1]`
-/

namespace A382148.P7889730284444434369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381238 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A382148.P7889730284444434369

/-!
# A382149: Primes p such that the elliptic curve X_0^{+}(p) has genus 2.

The programs for A382149, there is no canonical definition to state claims against.
-/

/-! ## A382149.P8487522128671268373

`p?[A276185(n+1)]`
-/

namespace A382149.P8487522128671268373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276185 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A382149.P8487522128671268373

/-!
# A382150: Primes p such that the elliptic curve X_0^{+}(p) has genus 3.

The programs for A382150, there is no canonical definition to state claims against.
-/

/-! ## A382150.P12756060070150504117

`p?[A276186(n+1)]`
-/

namespace A382150.P12756060070150504117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276186 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A382150.P12756060070150504117

/-! ## A382150.P12226959061184678097

`filter[A276186(n+1), A010051(#)]`
-/

namespace A382150.P12226959061184678097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276186 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A382150.P12226959061184678097

/-! ## A382150.P364578308524140471

`filter[A276186(n+1), A080339(#)]`
-/

namespace A382150.P364578308524140471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276186 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A382150.P364578308524140471

/-! ## A382150.P15084200837511033836

`filter[A276186(n+1), A080545(#)]`
-/

namespace A382150.P15084200837511033836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276186 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080545 (f1 j).toNat = 1) n)

end

end A382150.P15084200837511033836

/-! ## A382150.P1151454145429398031

`filter[A276186(n+1), A171387(#)]`
-/

namespace A382150.P1151454145429398031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276186 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A171387 (f1 j).toNat = 1) n)

end

end A382150.P1151454145429398031

/-!
# A382151: Primes p such that some elliptic curve over Q admits a Q-rational p-isogeny.

The programs for A382151, there is no canonical definition to state claims against.
-/

/-! ## A382151.P13674067010420165398

`p?[A382152(n+1)]`
-/

namespace A382151.P13674067010420165398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A382151.P13674067010420165398

/-! ## A382151.P3529195996838646597

`filter[A382152(n+1), A003415(#)]`
-/

namespace A382151.P3529195996838646597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A003415 (f1 j).toNat = 1) n)

end

end A382151.P3529195996838646597

/-! ## A382151.P5873968819951698238

`filter[A382152(n+1), A010051(#)]`
-/

namespace A382151.P5873968819951698238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A382151.P5873968819951698238

/-! ## A382151.P5763068973873923153

`filter[A382152(n+1), A252233(#)]`
-/

namespace A382151.P5763068973873923153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A252233 (f1 j).toNat = 1) n)

end

end A382151.P5763068973873923153

/-! ## A382151.P11970105328383436763

`filter[A382152(n+1), A358751(#)]`
-/

namespace A382151.P11970105328383436763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A382151.P11970105328383436763

/-!
# A382152: Numbers k such that there is an elliptic curve defined over Q with a Q-rational cyclic isogeny of degree k.

The programs for A382152, there is no canonical definition to state claims against.
-/

/-! ## A382152.P1698023174769212775

`lt[A337601(n), A302984(A358428(n+1))]`
-/

namespace A382152.P1698023174769212775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337601 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302984 (A358428 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A382152.P1698023174769212775

/-! ## A382152.P3265503648340205522

`lt[A324241(A091195(n+1)), A341515(n+1)]`
-/

namespace A382152.P3265503648340205522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324241 (A091195 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341515 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A382152.P3265503648340205522

/-! ## A382152.P8874331569513890088

`lt[A000265(A179309(n+3)), A000096(n+1)]`
-/

namespace A382152.P8874331569513890088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A179309 (n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A382152.P8874331569513890088

/-! ## A382152.P7810952888190391579

`lt[A057163(A325365(n+4)), A018900(n+1)]`
-/

namespace A382152.P7810952888190391579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057163 (A325365 (n + 4)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018900 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A382152.P7810952888190391579

/-! ## A382152.P17282813662417580137

`lt[A179386(A328399(n+2)), A287266(3*n+1)]`
-/

namespace A382152.P17282813662417580137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179386 (A328399 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287266 (3 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A382152.P17282813662417580137

/-!
# A382153: Numbers k such that there is an exceptional k-isogeny arising from the rational points on an elliptic curve X_0^{+}(k) of genus at most 6.

The programs for A382153, there is no canonical definition to state claims against.
-/

/-! ## A382153.P2870582365379906295

`A353686(xor(A003333(2*(n+2)), A275593(n+1)))`
-/

namespace A382153.P2870582365379906295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353686 (Int.xor (A003333 (2 * (n + 2))) (A275593 (n + 1))).toNat

end

end A382153.P2870582365379906295

/-!
# A382154: a(0) = 1; thereafter a(n) = 2*n if n even or 4*n if n odd.

The programs for A382154, the canonical program `A382154.P14216963715490760896` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382154 has offset 0).

The definition of A382154 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382154.P14216963715490760896

`ogf((1+4x+2x^2+4x^3+x^4)/(1-2x^2+x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382154

/-- `ogf((1+4x+2x^2+4x^3+x^4)/(1-2x^2+x^4))` -/
def P14216963715490760896.Spec : Prop :=
  ∀ n, P14216963715490760896.a n = A382154 n

theorem P14216963715490760896.correct : P14216963715490760896.Spec := by
  intro n
  simp only [A382154]

end A382154

/-! ## A382154.P10161342781847152294

`row(2*lcm(2, n)²)+1`
-/

namespace A382154.P10161342781847152294
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (2 * Nat.lcm 2 n ^ 2) + 1

end

end A382154.P10161342781847152294

namespace A382154

/-- `row(2*lcm(2, n)²)+1` -/
def P10161342781847152294.Spec : Prop :=
  ∀ n, (P10161342781847152294.a n : ℤ) = A382154 n

end A382154

/-! ## A382154.P1655851325384858627

`round(sqrt(lcm(4, 2*n)²+1))`
-/

namespace A382154.P1655851325384858627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (Nat.lcm 4 (2 * n) ^ 2 + 1 : ℝ))

end

end A382154.P1655851325384858627

namespace A382154

/-- `round(sqrt(lcm(4, 2*n)²+1))` -/
def P1655851325384858627.Spec : Prop :=
  ∀ n, P1655851325384858627.a n = A382154 n

end A382154

/-! ## A382154.P898931881963536979

`a(n-2)/(1-2/n)` with `a(0)=1, a(1)=4, a(2)=4`
-/

namespace A382154.P898931881963536979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4, 4] fun n a =>
  a (n - 2) / (1 - 2 / (n : ℚ))

end

end A382154.P898931881963536979

namespace A382154

/-- `a(n-2)/(1-2/n)` -/
def P898931881963536979.Spec : Prop :=
  ∀ n, P898931881963536979.a n = (A382154 n : ℚ)

end A382154

/-! ## A382154.P13827486285861681580

`round(sqrt((n*(3-(-1)^n))²+1))`
-/

namespace A382154.P13827486285861681580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (((n : ℤ) * (3 - (-1) ^ n)) ^ 2 + 1 : ℝ))

end

end A382154.P13827486285861681580

namespace A382154

/-- `round(sqrt((n*(3-(-1)^n))²+1))` -/
def P13827486285861681580.Spec : Prop :=
  ∀ n, P13827486285861681580.a n = A382154 n

end A382154

/-! ## A382154.P4247884322051058096

`n*gcd(2*(n+1), a(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A382154.P4247884322051058096
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  n * Nat.gcd (2 * (n + 1)) (a (n - 1))

end

end A382154.P4247884322051058096

namespace A382154

/-- `n*gcd(2*(n+1), a(n-1))` -/
def P4247884322051058096.Spec : Prop :=
  ∀ n, (P4247884322051058096.a n : ℤ) = A382154 n

end A382154

/-! ## A382154.P4920062545437542671

`n*((a(n-1)+4)%n+2)` with `a(0)=1, a(1)=4`
-/

namespace A382154.P4920062545437542671
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  n * ((a (n - 1) + 4) % n + 2)

end

end A382154.P4920062545437542671

namespace A382154

/-- `n*((a(n-1)+4)%n+2)` -/
def P4920062545437542671.Spec : Prop :=
  ∀ n, (P4920062545437542671.a n : ℤ) = A382154 n

end A382154

/-! ## A382154.P15051296754441761762

`gcd(C(n, 2)*a(n-1), (2*n)²)` with `a(0)=1`
-/

namespace A382154.P15051296754441761762
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.gcd (Nat.choose n 2 * a (n - 1)) ((2 * n) ^ 2)

end

end A382154.P15051296754441761762

namespace A382154

/-- `gcd(C(n, 2)*a(n-1), (2*n)²)` -/
def P15051296754441761762.Spec : Prop :=
  ∀ n, (P15051296754441761762.a n : ℤ) = A382154 n

end A382154

/-! ## A382154.P9214230032462588772

`C(2, n+2)+2*n*gcd(2, n+1)`
-/

namespace A382154.P9214230032462588772
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (n + 2) + 2 * n * Nat.gcd 2 (n + 1)

end

end A382154.P9214230032462588772

namespace A382154

/-- `C(2, n+2)+2*n*gcd(2, n+1)` -/
def P9214230032462588772.Spec : Prop :=
  ∀ n, (P9214230032462588772.a n : ℤ) = A382154 n

end A382154

/-! ## A382154.P1229488922785823568

`a(n-1)*a(n%2)-a(n-2)` with `a(0)=1, a(1)=4, a(2)=4`
-/

namespace A382154.P1229488922785823568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 4] fun n a =>
  a (n - 1) * a (n % 2) - a (n - 2)

end

end A382154.P1229488922785823568

namespace A382154

/-- `a(n-1)*a(n%2)-a(n-2)` -/
def P1229488922785823568.Spec : Prop :=
  ∀ n, P1229488922785823568.a n = A382154 n

end A382154

/-! ## A382154.P3019117786845585350

`gcd(2*n*gcd(n-1, 2*n), C(n, 2*n))`
-/

namespace A382154.P3019117786845585350
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 * n * Int.gcd ((n : ℤ) - 1) (2 * n : ℤ)) (Nat.choose n (2 * n))

end

end A382154.P3019117786845585350

namespace A382154

/-- `gcd(2*n*gcd(n-1, 2*n), C(n, 2*n))` -/
def P3019117786845585350.Spec : Prop :=
  ∀ n, (P3019117786845585350.a n : ℤ) = A382154 n

end A382154

/-! ## A382154.P5547186918336189352

`gcd((n+1)*2*n, floor((2*n+1)²/(n+1)))`
-/

namespace A382154.P5547186918336189352
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n + 1) * (2 * n) : ℤ) ⌊((2 * n + 1) ^ 2 : ℚ) / (n + 1 : ℚ)⌋

end

end A382154.P5547186918336189352

namespace A382154

/-- `gcd((n+1)*2*n, floor((2*n+1)²/(n+1)))` -/
def P5547186918336189352.Spec : Prop :=
  ∀ n, (P5547186918336189352.a n : ℤ) = A382154 n

end A382154

/-! ## A382154.P7572528669654303422

`A008574(A026741(n))`
-/

namespace A382154.P7572528669654303422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A026741 n).toNat

end

end A382154.P7572528669654303422

namespace A382154

/-- `A008574(A026741(n))` -/
def P7572528669654303422.Spec : Prop :=
  ∀ n, P7572528669654303422.a n = A382154 n

end A382154

/-! ## A382154.P12001613010540033842

`A181983(n)+A008486(n)`
-/

namespace A382154.P12001613010540033842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181983 n + A008486 n

end

end A382154.P12001613010540033842

namespace A382154

/-- `A181983(n)+A008486(n)` -/
def P12001613010540033842.Spec : Prop :=
  ∀ n, P12001613010540033842.a n = A382154 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12001613010540033842.correct : P12001613010540033842.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382154, Nat.add_sub_cancel, A382154.P12001613010540033842.a, A382154.P14216963715490760896.a, A008486, A008486.P11623131867527198563.a, A181983, A181983.P3699358180015306672.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 4, 2, 4, 1] [1, 0, -2, 0, 1] [1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 1] [1, -2, 1] [1, 2, 1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A382154

/-! ## A382154.P5346055824214125508

`A266437(n)+A042948(n)`
-/

namespace A382154.P5346055824214125508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266437 n + A042948 n

end

end A382154.P5346055824214125508

namespace A382154

/-- `A266437(n)+A042948(n)` -/
def P5346055824214125508.Spec : Prop :=
  ∀ n, P5346055824214125508.a n = A382154 n

end A382154

/-! ## A382154.P2887307804315692129

`A347365(n)+A028310(n)`
-/

namespace A382154.P2887307804315692129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347365 n + A028310 n

end

end A382154.P2887307804315692129

namespace A382154

/-- `A347365(n)+A028310(n)` -/
def P2887307804315692129.Spec : Prop :=
  ∀ n, P2887307804315692129.a n = A382154 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2887307804315692129.correct : P2887307804315692129.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382154, Nat.add_sub_cancel, A382154.P2887307804315692129.a, A382154.P14216963715490760896.a, A028310, A028310.P18130301328277559831.a, A347365, A347365.P3727264330530101463.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 4, 2, 4, 1] [1, 0, -2, 0, 1] [1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, 1] [1, -2, 1] [1, 2, 1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A382154

/-! ## A382154.P13206783661167608637

`A008486(n)-A038608(n)`
-/

namespace A382154.P13206783661167608637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 n - A038608 n

end

end A382154.P13206783661167608637

namespace A382154

/-- `A008486(n)-A038608(n)` -/
def P13206783661167608637.Spec : Prop :=
  ∀ n, P13206783661167608637.a n = A382154 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13206783661167608637.correct : P13206783661167608637.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382154, Nat.add_sub_cancel, A382154.P13206783661167608637.a, A382154.P14216963715490760896.a, A008486, A008486.P11623131867527198563.a, A038608, A038608.P11893247063823867553.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 4, 2, 4, 1] [1, 0, -2, 0, 1] [1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 1] [1, -2, 1] [1, 2, 1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A382154

/-! ## A382154.P327883871879988957

`A298026(n)-A109043(n)`
-/

namespace A382154.P327883871879988957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298026 n - A109043 n

end

end A382154.P327883871879988957

namespace A382154

/-- `A298026(n)-A109043(n)` -/
def P327883871879988957.Spec : Prop :=
  ∀ n, P327883871879988957.a n = A382154 n

end A382154

/-! ## A382154.P7739477447443705664

`A000034(n)*A004277(n)`
-/

namespace A382154.P7739477447443705664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A004277 n

end

end A382154.P7739477447443705664

namespace A382154

/-- `A000034(n)*A004277(n)` -/
def P7739477447443705664.Spec : Prop :=
  ∀ n, P7739477447443705664.a n = A382154 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7739477447443705664.correct : P7739477447443705664.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382154] [A382154.P7739477447443705664.a, A382154.P14216963715490760896.a] [A000034, A000034.P10773112074177680709.a, A004277, A004277.P16884561295845951342.a]

end A382154

/-! ## A382154.P5213110339084910772

`A010685(n)*A257088(n)`
-/

namespace A382154.P5213110339084910772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010685 n * A257088 n

end

end A382154.P5213110339084910772

namespace A382154

/-- `A010685(n)*A257088(n)` -/
def P5213110339084910772.Spec : Prop :=
  ∀ n, P5213110339084910772.a n = A382154 n

end A382154

/-!
# A382155: a(n) = (n+1)! if n <= 2; thereafter a(n) = 4*n if n even or 2*n if n odd.

The programs for A382155, the canonical program `A382155.P8495794091082794615` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382155 has offset 0).

The definition of A382155 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382155.P8495794091082794615

`ogf((1+2x+4x^2+2x^3+5x^4-2x^6)/(1-2x^2+x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382155

/-- `ogf((1+2x+4x^2+2x^3+5x^4-2x^6)/(1-2x^2+x^4))` -/
def P8495794091082794615.Spec : Prop :=
  ∀ n, P8495794091082794615.a n = A382155 n

theorem P8495794091082794615.correct : P8495794091082794615.Spec := by
  intro n
  simp only [A382155]

end A382155

/-! ## A382155.P16995613761310066282

`2*n*a(and(1, n+1))` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A382155.P16995613761310066282
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  2 * n * a (Nat.land 1 (n + 1))

end

end A382155.P16995613761310066282

namespace A382155

/-- `2*n*a(and(1, n+1))` -/
def P16995613761310066282.Spec : Prop :=
  ∀ n, (P16995613761310066282.a n : ℤ) = A382155 n

end A382155

/-! ## A382155.P8363971922315349988

`2*n*a(∑[(-1)^n])` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A382155.P8363971922315349988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  2 * n * a (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A382155.P8363971922315349988

namespace A382155

/-- `2*n*a(∑[(-1)^n])` -/
def P8363971922315349988.Spec : Prop :=
  ∀ n, (P8363971922315349988.a n : ℤ) = A382155 n

end A382155

/-! ## A382155.P389833531043919300

`(gcd(n, C(2, n))+n)*gcd(2, ∏{p}[n, #])`
-/

namespace A382155.P389833531043919300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.gcd n (Nat.choose 2 n) + n) * Nat.gcd 2 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A382155.P389833531043919300

namespace A382155

/-- `(gcd(n, C(2, n))+n)*gcd(2, ∏{p}[n, #])` -/
def P389833531043919300.Spec : Prop :=
  ∀ n, (P389833531043919300.a n : ℤ) = A382155 n

end A382155

/-! ## A382155.P12231125150771395166

`A040001(n)*A316571(n+1)`
-/

namespace A382155.P12231125150771395166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 n * A316571 (n + 1)

end

end A382155.P12231125150771395166

namespace A382155

/-- `A040001(n)*A316571(n+1)` -/
def P12231125150771395166.Spec : Prop :=
  ∀ n, P12231125150771395166.a n = A382155 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12231125150771395166.correct : P12231125150771395166.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382155] [A382155.P12231125150771395166.a, A382155.P8495794091082794615.a] [A040001, A040001.P3736219326973752799.a, A316571, A316571.P10134120899406305458.a]

end A382155

/-! ## A382155.P2480868089970869677

`gcd(2, A062050(n+1))*A316571(n+1)`
-/

namespace A382155.P2480868089970869677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A062050 (n + 1)) : ℤ) * A316571 (n + 1)

end

end A382155.P2480868089970869677

namespace A382155

/-- `gcd(2, A062050(n+1))*A316571(n+1)` -/
def P2480868089970869677.Spec : Prop :=
  ∀ n, P2480868089970869677.a n = A382155 n

end A382155

/-! ## A382155.P12124991392991735797

`A299231(A093178(n+1))+A163985(n)`
-/

namespace A382155.P12124991392991735797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299231 (A093178 (n + 1)).toNat + A163985 n

end

end A382155.P12124991392991735797

namespace A382155

/-- `A299231(A093178(n+1))+A163985(n)` -/
def P12124991392991735797.Spec : Prop :=
  ∀ n, P12124991392991735797.a n = A382155 n

end A382155

/-! ## A382155.P13304095115735701033

`A004277(A022998(A185012(n)+n))`
-/

namespace A382155.P13304095115735701033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A022998 (A185012 n + (n : ℤ)).toNat).toNat

end

end A382155.P13304095115735701033

namespace A382155

/-- `A004277(A022998(A185012(n)+n))` -/
def P13304095115735701033.Spec : Prop :=
  ∀ n, P13304095115735701033.a n = A382155 n

end A382155

/-! ## A382155.P14651075662342477817

`A288699(n)+A123168(n+1)`
-/

namespace A382155.P14651075662342477817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288699 n + A123168 (n + 1)

end

end A382155.P14651075662342477817

namespace A382155

/-- `A288699(n)+A123168(n+1)` -/
def P14651075662342477817.Spec : Prop :=
  ∀ n, P14651075662342477817.a n = A382155 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14651075662342477817.correct : P14651075662342477817.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382155] [A382155.P14651075662342477817.a, A382155.P8495794091082794615.a] [A123168, A123168.P13864632802710169538.a, A288699, A288699.P6171938525442146434.a]

end A382155

/-! ## A382155.P3023104030539222425

`A288699(A257088(n))*A316571(n+1)`
-/

namespace A382155.P3023104030539222425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288699 (A257088 n).toNat * A316571 (n + 1)

end

end A382155.P3023104030539222425

namespace A382155

/-- `A288699(A257088(n))*A316571(n+1)` -/
def P3023104030539222425.Spec : Prop :=
  ∀ n, P3023104030539222425.a n = A382155 n

end A382155

/-!
# A382156: Partial sums of A382155.

The programs for A382156, the canonical program `A382156.P9055316686753480481` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382156 has offset 0).

The definition of A382156 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A382156.P9055316686753480481

`∑[C(2*n, a(n-1)+1)+2*n]` with `a(0)=1, a(1)=2, a(2)=6`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382156

/-- `∑[C(2*n, a(n-1)+1)+2*n]` -/
def P9055316686753480481.Spec : Prop :=
  ∀ n, (P9055316686753480481.a n : ℤ) = A382156 n

theorem P9055316686753480481.correct : P9055316686753480481.Spec := by
  intro n
  simp only [A382156]

end A382156

/-! ## A382156.P11477405119484333047

`∑[floor((2*n+1)/a(n-1))]+n²` with `a(0)=1, a(1)=1, a(2)=3, a(3)=1`
-/

namespace A382156.P11477405119484333047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 1] fun n f1 =>
  ⌊(2 * n + 1 : ℚ) / (f1 (n - 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℤ)

end

end A382156.P11477405119484333047

namespace A382156

/-- `∑[floor((2*n+1)/a(n-1))]+n²` -/
def P11477405119484333047.Spec : Prop :=
  ∀ n, P11477405119484333047.a n = A382156 n

end A382156

/-! ## A382156.P1713514795179601398

`∑[A382155(n)]`
-/

namespace A382156.P1713514795179601398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382155 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382156.P1713514795179601398

namespace A382156

/-- `∑[A382155(n)]` -/
def P1713514795179601398.Spec : Prop :=
  ∀ n, P1713514795179601398.a n = A382156 n

end A382156

/-! ## A382156.P4196262321183698606

`A186424(n)-2%A079097(n)`
-/

namespace A382156.P4196262321183698606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186424 n - Int.tmod 2 (A079097 n)

end

end A382156.P4196262321183698606

namespace A382156

/-- `A186424(n)-2%A079097(n)` -/
def P4196262321183698606.Spec : Prop :=
  ∀ n, P4196262321183698606.a n = A382156 n

end A382156

/-! ## A382156.P2747637903253707035

`∑[A040001(n)*A316571(n+1)]`
-/

namespace A382156.P2747637903253707035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 n * A316571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382156.P2747637903253707035

namespace A382156

/-- `∑[A040001(n)*A316571(n+1)]` -/
def P2747637903253707035.Spec : Prop :=
  ∀ n, P2747637903253707035.a n = A382156 n

end A382156

/-! ## A382156.P6530039947338407148

`∑[A288699(n)+A123168(n+1)]`
-/

namespace A382156.P6530039947338407148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288699 n + A123168 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382156.P6530039947338407148

namespace A382156

/-- `∑[A288699(n)+A123168(n+1)]` -/
def P6530039947338407148.Spec : Prop :=
  ∀ n, P6530039947338407148.a n = A382156 n

end A382156

/-!
# A382157: Number of n-node digraphs without loops, not necessarily connected, which are squares.

The programs for A382157, there is no canonical definition to state claims against.
-/

/-! ## A382157.P14260391008524413319

`A194413(A107876(∑[1+n]))`
-/

namespace A382157.P14260391008524413319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194413 (A107876 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A382157.P14260391008524413319

/-! ## A382157.P3967972955678000843

`A393971(A060546(2*(n+1))+1)-1`
-/

namespace A382157.P3967972955678000843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393971 (A060546 (2 * (n + 1)) + 1).toNat - 1

end

end A382157.P3967972955678000843

/-!
# A382158: Number of n-node oriented graphs (no loops or cycles of length 2), not necessarily connected, which are squares.

The programs for A382158, there is no canonical definition to state claims against.
-/

/-! ## A382158.P9146199393213678650

`A027563(A000108(n))`
-/

namespace A382158.P9146199393213678650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027563 (A000108 n).toNat

end

end A382158.P9146199393213678650

/-!
# A382162: Number of pairs (i,j), 1 <= i < j <= n such that A019444(i) < A019444(j).

The programs for A382162, there is no canonical definition to state claims against.
-/

/-! ## A382162.P237010811846513463

`∑[A026354(4+floor(ϕ*n))-3]`
-/

namespace A382162.P237010811846513463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026354 (4 + ⌊Real.goldenRatio * (n : ℝ)⌋).toNat - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382162.P237010811846513463

/-! ## A382162.P8946160280263155137

`∑[A019586(A007066(1+n))]`
-/

namespace A382162.P8946160280263155137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019586 (A007066 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382162.P8946160280263155137

/-! ## A382162.P11887526667502731144

`∑[A019586(A026352(n)+1)]`
-/

namespace A382162.P11887526667502731144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019586 (A026352 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382162.P11887526667502731144

/-! ## A382162.P5602609128525109668

`A293688(n)-C(A000201(n+1)-n, 2)`
-/

namespace A382162.P5602609128525109668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293688 n - (Nat.choose (A000201 (n + 1) - (n : ℤ)).toNat 2 : ℤ)

end

end A382162.P5602609128525109668

/-! ## A382162.P13149530244693203002

`A293688(n)-A000217(A005206(n))`
-/

namespace A382162.P13149530244693203002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293688 n - A000217 (A005206 n).toNat

end

end A382162.P13149530244693203002

/-! ## A382162.P13703645411334712447

`A000124(n)-A000124(A060144(n+1))`
-/

namespace A382162.P13703645411334712447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - A000124 (A060144 (n + 1)).toNat

end

end A382162.P13703645411334712447

/-! ## A382162.P1139344362326572189

`A000217(n)-A000217(A060144(n+1))`
-/

namespace A382162.P1139344362326572189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n - A000217 (A060144 (n + 1)).toNat

end

end A382162.P1139344362326572189

/-!
# A382165: Kaprekar numbers (A006886) that are divisible by the sum of their digits.

The programs for A382165, there is no canonical definition to state claims against.
-/

/-! ## A382165.P648382934849907430

`filter[A006886(n+1), A065518(#)]`
-/

namespace A382165.P648382934849907430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006886 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065518 (f1 j).toNat = 1) n)

end

end A382165.P648382934849907430

/-! ## A382165.P16055295282794081778

`filter[A006886(n+1), A144261(#)]`
-/

namespace A382165.P16055295282794081778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006886 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A144261 (f1 j).toNat = 1) n)

end

end A382165.P16055295282794081778

/-! ## A382165.P7990719946501165480

`filter[A006886(n+1), A188641(#)]`
-/

namespace A382165.P7990719946501165480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006886 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188641 (f1 j).toNat = 1) n)

end

end A382165.P7990719946501165480

/-! ## A382165.P680371632875243145

`filter[A194218(n+1)+A194219(n+1), A065518(#)]`
-/

namespace A382165.P680371632875243145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194218 (n + 1) + A194219 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065518 (f1 j).toNat = 1) n)

end

end A382165.P680371632875243145

/-! ## A382165.P8225753597529905066

`filter[A194218(n+1)+A194219(n+1), A144261(#)]`
-/

namespace A382165.P8225753597529905066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194218 (n + 1) + A194219 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A144261 (f1 j).toNat = 1) n)

end

end A382165.P8225753597529905066

/-!
# A382166: Self-numbers (A003052) that are cubes.

The programs for A382166, there is no canonical definition to state claims against.
-/

/-! ## A382166.P13160618304798784162

`A179163(A196529(n+1)+A130246(n))`
-/

namespace A382166.P13160618304798784162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179163 (A196529 (n + 1) + A130246 n).toNat

end

end A382166.P13160618304798784162

/-!
# A382167: Repdigit self-numbers that are not in A337208.

The programs for A382167, there is no canonical definition to state claims against.
-/

/-! ## A382167.P7672455504264916040

`A072482(2+a(n-1))` with `a(0)=3`
-/

namespace A382167.P7672455504264916040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A072482 (2 + a (n - 1)).toNat

end

end A382167.P7672455504264916040

/-!
# A382168: Number of triples (i,j,k), 1 <= i < j < k <= n such that A019444(i) < A019444(k) < A019444(j).

The programs for A382168, there is no canonical definition to state claims against.
-/

/-! ## A382168.P10423379339677355621

`A382169(A189663(n+2))`
-/

namespace A382168.P10423379339677355621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382169 (A189663 (n + 2)).toNat

end

end A382168.P10423379339677355621

/-!
# A382169: A382168 with duplicates removed.

The programs for A382169, there is no canonical definition to state claims against.
-/

/-! ## A382169.P13130860119008919068

`∑[C(ceil(ϕ*n), 2)]`
-/

namespace A382169.P13130860119008919068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌈Real.goldenRatio * (n : ℝ)⌉.toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382169.P13130860119008919068

/-! ## A382169.P1805625224454644964

`∑[∑{#}[floor(ϕ*n), #]]`
-/

namespace A382169.P1805625224454644964
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n : ℝ)⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1).toNat, k

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382169.P1805625224454644964

/-! ## A382169.P7662556364515954685

`C(floor(ϕ*n)+1, 2)+a(n-1)` with `a(0)=0`
-/

namespace A382169.P7662556364515954685
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.choose (⌊Real.goldenRatio * (n : ℝ)⌋ + 1).toNat 2 + a (n - 1)

end

end A382169.P7662556364515954685

/-! ## A382169.P1718645294822496581

`∑[A000217(floor(ϕ*n))]`
-/

namespace A382169.P1718645294822496581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 ⌊Real.goldenRatio * (n : ℝ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382169.P1718645294822496581

/-! ## A382169.P15653106822876010212

`∑[A002378(floor(ϕ*n))/2]`
-/

namespace A382169.P15653106822876010212
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002378 ⌊Real.goldenRatio * (n : ℝ)⌋.toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382169.P15653106822876010212

/-!
# A382170: a(0) = 0; for n >= 1, one-eighth of the number of points on the elliptic curve y^2 = x^3 - x defined over GF(5^n).

The programs for A382170, the canonical program `A382170.P14728909917062795604` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382170 has offset 0).

The definition of A382170 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382170.P14728909917062795604

`ogf((x-5x^3)/(1-4x-2x^2-20x^3+25x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382170

/-- `ogf((x-5x^3)/(1-4x-2x^2-20x^3+25x^4))` -/
def P14728909917062795604.Spec : Prop :=
  ∀ n, P14728909917062795604.a n = A382170 n

theorem P14728909917062795604.correct : P14728909917062795604.Spec := by
  intro n
  simp only [A382170]

end A382170

/-! ## A382170.P11792357655857652179

`A296610(A000045(2*n)+floor(n/(xor(n, n+1)+1)))`
-/

namespace A382170.P11792357655857652179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296610 (A000045 (2 * n) + ⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋).toNat

end

end A382170.P11792357655857652179

namespace A382170

/-- `A296610(A000045(2*n)+floor(n/(xor(n, n+1)+1)))` -/
def P11792357655857652179.Spec : Prop :=
  ∀ n, P11792357655857652179.a n = A382170 n

end A382170

/-!
# A382171: a(0) = 0; for n >= 1, one quarter of the number of points on the elliptic curve y^2 = x^3 - x defined over GF(3^n).

The programs for A382171, the canonical program `A382171.P2091322236583926105` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382171 has offset 0).

The definition of A382171 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382171.P2091322236583926105

`ogf((x-3x^3)/(1-4x+6x^2-12x^3+9x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382171

/-- `ogf((x-3x^3)/(1-4x+6x^2-12x^3+9x^4))` -/
def P2091322236583926105.Spec : Prop :=
  ∀ n, P2091322236583926105.a n = A382171 n

theorem P2091322236583926105.correct : P2091322236583926105.Spec := by
  intro n
  simp only [A382171]

end A382171

/-! ## A382171.P10475230083943175409

`A153773(n+1)-A398538(n+2)`
-/

namespace A382171.P10475230083943175409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153773 (n + 1) - A398538 (n + 2)

end

end A382171.P10475230083943175409

namespace A382171

/-- `A153773(n+1)-A398538(n+2)` -/
def P10475230083943175409.Spec : Prop :=
  ∀ n, P10475230083943175409.a n = A382171 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10475230083943175409.correct : P10475230083943175409.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382171, Nat.add_sub_cancel, A382171.P10475230083943175409.a, A382171.P2091322236583926105.a, A153773, A153773.P12085444522958709200.a, A398538, A398538.P17523405333718738598.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 0, -3] [1, -4, 6, -12, 9] [1, -3, -1, 3] [1, -7, 17, -23, 27, 3, -45, 27] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -1] [1, -2, 0, -6, -9] [1, -5, 7, -3] [1, -7, 17, -23, 27, 3, -45, 27] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A382171

/-! ## A382171.P10731794385224402235

`A343317(A099583(n+1))`
-/

namespace A382171.P10731794385224402235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343317 (A099583 (n + 1)).toNat

end

end A382171.P10731794385224402235

namespace A382171

/-- `A343317(A099583(n+1))` -/
def P10731794385224402235.Spec : Prop :=
  ∀ n, P10731794385224402235.a n = A382171 n

end A382171

/-!
# A382172: Irregular triangle read by rows in which row n contains the digits of the period of 1/n when expanded in golden ratio base.

The programs for A382172, there is no canonical definition to state claims against.
-/

/-! ## A382172.P319148143721200780

`and(A129376(n+1), A179763(n+1))`
-/

namespace A382172.P319148143721200780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A129376 (n + 1)) (A179763 (n + 1))

end

end A382172.P319148143721200780

/-! ## A382172.P4715447497974411507

`A179831(A328673(n+4)+A179831(n+1))`
-/

namespace A382172.P4715447497974411507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179831 (A328673 (n + 4) + A179831 (n + 1)).toNat

end

end A382172.P4715447497974411507

/-! ## A382172.P2482469023438961159

`A000720(A122237(2*(n+1)))%2`
-/

namespace A382172.P2482469023438961159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000720 (A122237 (2 * (n + 1))).toNat) 2

end

end A382172.P2482469023438961159

/-! ## A382172.P13267357208449279928

`A075743(A270867(n+4)+A165052(n))`
-/

namespace A382172.P13267357208449279928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075743 (A270867 (n + 4) + A165052 n).toNat

end

end A382172.P13267357208449279928

/-! ## A382172.P14860331619371131410

`A074286(A331785(2*(n+2)))%A074292(n+1)`
-/

namespace A382172.P14860331619371131410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A074286 (A331785 (2 * (n + 2))).toNat) (A074292 (n + 1))

end

end A382172.P14860331619371131410

/-!
# A382174: Numbers k such that A382173(k) >= k.

The programs for A382174, there is no canonical definition to state claims against.
-/

/-! ## A382174.P12801607365055831045

`lt[n, A382173(n+1)]+1`
-/

namespace A382174.P12801607365055831045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382173 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A382174.P12801607365055831045

/-!
# A382175: Indices of records in A382173.

The programs for A382175, there is no canonical definition to state claims against.
-/

/-! ## A382175.P11624094282123730726

`∩[A014853(n+1), A371421(n+1)]`
-/

namespace A382175.P11624094282123730726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014853 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371421 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382175.P11624094282123730726

/-! ## A382175.P15791633854525942182

`filter[A018626(n+1), A334946(#)]`
-/

namespace A382175.P15791633854525942182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018626 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A334946 (f1 j).toNat = 1) n)

end

end A382175.P15791633854525942182

/-! ## A382175.P11256379571203154907

`eq[A097886(n+1), A101040(n+1)]`
-/

namespace A382175.P11256379571203154907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097886 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101040 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A382175.P11256379571203154907

/-! ## A382175.P3173377317086206744

`eq[A097886(n+1), A174726(n+1)]`
-/

namespace A382175.P3173377317086206744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097886 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174726 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A382175.P3173377317086206744

/-!
# A382176: Numbers k such that the period of 1/k when expanded in golden ratio base is palindromic.

The programs for A382176, there is no canonical definition to state claims against.
-/

/-! ## A382176.P11631679099018023387

`A001077(n)*A112798(A002089(n))`
-/

namespace A382176.P11631679099018023387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001077 n * A112798 (A002089 n).toNat

end

end A382176.P11631679099018023387

/-!
# A382177: a(n) is the least k > 1 such that the factorial base expansion of k*n starts with that of n while the remaining digits are zeros.

The programs for A382177, there is no canonical definition to state claims against.
-/

/-! ## A382177.P7198192998148252319

`A167865(A208248(n))+(val(n+1, 2)+1)*∑{d}[n+1, #%2]`
-/

namespace A382177.P7198192998148252319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167865 (A208248 n).toNat + (((SequenceMachineLib.valuation (n + 1) 2 + 1) * (∑ d ∈ Nat.divisors (f1 n), d % 2) : ℕ) : ℤ)

end

end A382177.P7198192998148252319

/-! ## A382177.P9783719917922084783

`A225644(n)+A027751(A000357(n))`
-/

namespace A382177.P9783719917922084783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225644 n + A027751 (A000357 n).toNat

end

end A382177.P9783719917922084783

/-!
# A382183: Binary sequence linking A105774 and A382113.

The programs for A382183, there is no canonical definition to state claims against.
-/

/-! ## A382183.P9897379260630498047

`and(A001468(n), A095111(n))`
-/

namespace A382183.P9897379260630498047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001468 n) (A095111 n)

end

end A382183.P9897379260630498047

/-! ## A382183.P10868689072349315728

`and(A052499(n), A095111(n))`
-/

namespace A382183.P10868689072349315728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A052499 n) (A095111 n)

end

end A382183.P10868689072349315728

/-! ## A382183.P1279947316112583108

`and(A095111(n), A191402(n))`
-/

namespace A382183.P1279947316112583108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A095111 n) (A191402 n)

end

end A382183.P1279947316112583108

/-! ## A382183.P17016582328746942248

`and(A095111(n), A232559(n+1))`
-/

namespace A382183.P17016582328746942248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A095111 n) (A232559 (n + 1))

end

end A382183.P17016582328746942248

/-! ## A382183.P5944707468844674478

`and(A095111(n), A276867(n+1))`
-/

namespace A382183.P5944707468844674478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A095111 n) (A276867 (n + 1))

end

end A382183.P5944707468844674478

/-! ## A382183.P10311166441050640978

`and(A095111(n), A392842(n+1))`
-/

namespace A382183.P10311166441050640978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A095111 n) (A392842 (n + 1))

end

end A382183.P10311166441050640978

/-!
# A382185: a(n) is the n-th tribonacci number modulo the n-th prime.

The programs for A382185, the canonical program `A382185.P2903184745648601010` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382185 has offset 1).

The definition of A382185 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382185.P2903184745648601010

`A000073(n+1)%A000040(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A382185

/-- `A000073(n+1)%A000040(n+1)` -/
def P2903184745648601010.Spec : Prop :=
  ∀ n, P2903184745648601010.a n = A382185 (n + 1)

theorem P2903184745648601010.correct : P2903184745648601010.Spec := by
  intro n
  simp only [A382185, Nat.add_sub_cancel]

end A382185

/-! ## A382185.P3573012059671383348

`∑[A001590(n)]%A000040(n+1)`
-/

namespace A382185.P3573012059671383348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A000040 (n + 1))

end

end A382185.P3573012059671383348

namespace A382185

/-- `∑[A001590(n)]%A000040(n+1)` -/
def P3573012059671383348.Spec : Prop :=
  ∀ n, P3573012059671383348.a n = A382185 (n + 1)

end A382185

/-! ## A382185.P2771412814386707149

`∑[A276658(n)-A081172(n)]%A000040(n+1)`
-/

namespace A382185.P2771412814386707149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276658 n - A081172 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A000040 (n + 1))

end

end A382185.P2771412814386707149

namespace A382185

/-- `∑[A276658(n)-A081172(n)]%A000040(n+1)` -/
def P2771412814386707149.Spec : Prop :=
  ∀ n, P2771412814386707149.a n = A382185 (n + 1)

end A382185

/-! ## A382185.P17324869990720163344

`∑[A114952(A014601(n+1)-2)]%A000040(n+1)`
-/

namespace A382185.P17324869990720163344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114952 (A014601 (n + 1) - 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A000040 (n + 1))

end

end A382185.P17324869990720163344

namespace A382185

/-- `∑[A114952(A014601(n+1)-2)]%A000040(n+1)` -/
def P17324869990720163344.Spec : Prop :=
  ∀ n, P17324869990720163344.a n = A382185 (n + 1)

end A382185

/-! ## A382185.P17319514313986209511

`∑[2*A000213(n)-A214899(n)]%A000040(n+1)`
-/

namespace A382185.P17319514313986209511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000213 n - A214899 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A000040 (n + 1))

end

end A382185.P17319514313986209511

namespace A382185

/-- `∑[2*A000213(n)-A214899(n)]%A000040(n+1)` -/
def P17319514313986209511.Spec : Prop :=
  ∀ n, P17319514313986209511.a n = A382185 (n + 1)

end A382185

/-! ## A382185.P8207897401853295229

`∑[A214825(n)-A047081(n)]%A000040(n+1)`
-/

namespace A382185.P8207897401853295229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214825 n - A047081 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A000040 (n + 1))

end

end A382185.P8207897401853295229

namespace A382185

/-- `∑[A214825(n)-A047081(n)]%A000040(n+1)` -/
def P8207897401853295229.Spec : Prop :=
  ∀ n, P8207897401853295229.a n = A382185 (n + 1)

end A382185

/-!
# A382186: Prime numbers that are the sum of the m-th prime and the m-th semiprime for some m.

The programs for A382186, the canonical program `A382186.P6044696986790569923` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382186 has offset 1).

The definition of A382186 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A092108, A133796, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A382186.P6044696986790569923

`A133796(A092108(n+1))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A382186

/-- `A133796(A092108(n+1))` -/
def P6044696986790569923.Spec : Prop :=
  ∀ n, P6044696986790569923.a n = A382186 (n + 1)

theorem P6044696986790569923.correct : P6044696986790569923.Spec := by
  intro n
  simp only [A382186, Nat.add_sub_cancel]

end A382186

/-! ## A382186.P3133070158727267548

`p?[A133796(n+1)]`
-/

namespace A382186.P3133070158727267548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A382186.P3133070158727267548

namespace A382186

/-- `p?[A133796(n+1)]` -/
def P3133070158727267548.Spec : Prop :=
  ∀ n, P3133070158727267548.a n = A382186 (n + 1)

end A382186

/-! ## A382186.P323081750334862572

`∩[A348283(n+1), A133796(n+1)]`
-/

namespace A382186.P323081750334862572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348283 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P323081750334862572

namespace A382186

/-- `∩[A348283(n+1), A133796(n+1)]` -/
def P323081750334862572.Spec : Prop :=
  ∀ n, (P323081750334862572.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P3662195207454672429

`p?[A001358(n+1)+A000040(n+1)]`
-/

namespace A382186.P3662195207454672429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1) + A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A382186.P3662195207454672429

namespace A382186

/-- `p?[A001358(n+1)+A000040(n+1)]` -/
def P3662195207454672429.Spec : Prop :=
  ∀ n, P3662195207454672429.a n = A382186 (n + 1)

end A382186

/-! ## A382186.P6528509160692780227

`∩[A133796(n+1), A332787(n+1)]`
-/

namespace A382186.P6528509160692780227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332787 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P6528509160692780227

namespace A382186

/-- `∩[A133796(n+1), A332787(n+1)]` -/
def P6528509160692780227.Spec : Prop :=
  ∀ n, (P6528509160692780227.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P18069064395464758996

`∩[A133796(n+1), A220627(n+1)]`
-/

namespace A382186.P18069064395464758996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P18069064395464758996

namespace A382186

/-- `∩[A133796(n+1), A220627(n+1)]` -/
def P18069064395464758996.Spec : Prop :=
  ∀ n, (P18069064395464758996.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P13774197557556120014

`∩[A000040(n+1), A133796(n+1)]`
-/

namespace A382186.P13774197557556120014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P13774197557556120014

namespace A382186

/-- `∩[A000040(n+1), A133796(n+1)]` -/
def P13774197557556120014.Spec : Prop :=
  ∀ n, (P13774197557556120014.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P5085558859888644148

`∩[A004139(n+1), A133796(n+1)]`
-/

namespace A382186.P5085558859888644148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P5085558859888644148

namespace A382186

/-- `∩[A004139(n+1), A133796(n+1)]` -/
def P5085558859888644148.Spec : Prop :=
  ∀ n, (P5085558859888644148.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P13061222980996425041

`∩[A006005(n+1), A133796(n+1)]`
-/

namespace A382186.P13061222980996425041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P13061222980996425041

namespace A382186

/-- `∩[A006005(n+1), A133796(n+1)]` -/
def P13061222980996425041.Spec : Prop :=
  ∀ n, (P13061222980996425041.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P9259504495747649834

`∩[A008578(n+1), A133796(n+1)]`
-/

namespace A382186.P9259504495747649834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P9259504495747649834

namespace A382186

/-- `∩[A008578(n+1), A133796(n+1)]` -/
def P9259504495747649834.Spec : Prop :=
  ∀ n, (P9259504495747649834.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P12961719880100158668

`∩[A045319(n+1), A133796(n+1)]`
-/

namespace A382186.P12961719880100158668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P12961719880100158668

namespace A382186

/-- `∩[A045319(n+1), A133796(n+1)]` -/
def P12961719880100158668.Spec : Prop :=
  ∀ n, (P12961719880100158668.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P14804124908013239859

`∩[A045344(n+1), A133796(n+1)]`
-/

namespace A382186.P14804124908013239859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P14804124908013239859

namespace A382186

/-- `∩[A045344(n+1), A133796(n+1)]` -/
def P14804124908013239859.Spec : Prop :=
  ∀ n, (P14804124908013239859.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P1239708393359870911

`∩[A046022(n+1), A133796(n+1)]`
-/

namespace A382186.P1239708393359870911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P1239708393359870911

namespace A382186

/-- `∩[A046022(n+1), A133796(n+1)]` -/
def P1239708393359870911.Spec : Prop :=
  ∀ n, (P1239708393359870911.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P14520844785498930538

`∩[A062972(n+1), A133796(n+1)]`
-/

namespace A382186.P14520844785498930538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P14520844785498930538

namespace A382186

/-- `∩[A062972(n+1), A133796(n+1)]` -/
def P14520844785498930538.Spec : Prop :=
  ∀ n, (P14520844785498930538.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P11877728924559134889

`∩[A065091(n+1), A133796(n+1)]`
-/

namespace A382186.P11877728924559134889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P11877728924559134889

namespace A382186

/-- `∩[A065091(n+1), A133796(n+1)]` -/
def P11877728924559134889.Spec : Prop :=
  ∀ n, (P11877728924559134889.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P12182390368968073057

`∩[A065376(n+1), A133796(n+1)]`
-/

namespace A382186.P12182390368968073057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065376 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P12182390368968073057

namespace A382186

/-- `∩[A065376(n+1), A133796(n+1)]` -/
def P12182390368968073057.Spec : Prop :=
  ∀ n, (P12182390368968073057.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P12907598790877939626

`∩[A065396(n+1), A133796(n+1)]`
-/

namespace A382186.P12907598790877939626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P12907598790877939626

namespace A382186

/-- `∩[A065396(n+1), A133796(n+1)]` -/
def P12907598790877939626.Spec : Prop :=
  ∀ n, (P12907598790877939626.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P17360002804394495003

`∩[A070957(n+1), A133796(n+1)]`
-/

namespace A382186.P17360002804394495003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070957 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P17360002804394495003

namespace A382186

/-- `∩[A070957(n+1), A133796(n+1)]` -/
def P17360002804394495003.Spec : Prop :=
  ∀ n, (P17360002804394495003.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P15564877210633997071

`∩[A078138(n+1), A133796(n+1)]`
-/

namespace A382186.P15564877210633997071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078138 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P15564877210633997071

namespace A382186

/-- `∩[A078138(n+1), A133796(n+1)]` -/
def P15564877210633997071.Spec : Prop :=
  ∀ n, (P15564877210633997071.a n : ℤ) = A382186 (n + 1)

end A382186

/-! ## A382186.P12861447412458484101

`∩[A210494(n+1), A133796(n+1)]`
-/

namespace A382186.P12861447412458484101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210494 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382186.P12861447412458484101

namespace A382186

/-- `∩[A210494(n+1), A133796(n+1)]` -/
def P12861447412458484101.Spec : Prop :=
  ∀ n, (P12861447412458484101.a n : ℤ) = A382186 (n + 1)

end A382186

/-!
# A382187: Expansion of 1/(1 - 4 * Sum_{k>=0} x^(2^k))^(1/2).

The programs for A382187, there is no canonical definition to state claims against.
-/

/-! ## A382187.P16755873780682690390

`∪[A150840(n), A312005(A150866(2*n+1))]`
-/

namespace A382187.P16755873780682690390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A150840 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A312005 (A150866 (2 * n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A382187.P16755873780682690390

/-! ## A382187.P9821097163144290994

`A150840(A001096(n))`
-/

namespace A382187.P9821097163144290994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A150840 (A001096 n).toNat

end

end A382187.P9821097163144290994

/-!
# A382188: Expansion of 1/(1 - 9 * Sum_{k>=0} x^(2^k))^(1/3).

The programs for A382188, there is no canonical definition to state claims against.
-/

/-! ## A382188.P8432665122616676067

`Δ[A004526(∑[A118351(n)])]`
-/

namespace A382188.P8432665122616676067
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118351 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A382188.P8432665122616676067

/-!
# A382190: Expansion of 1/(1 - 9 * Sum_{k>=0} x^(3^k))^(1/3).

The programs for A382190, there is no canonical definition to state claims against.
-/

/-! ## A382190.P18443416544135970716

`∑[A258049(∑[A349255(n)])]`
-/

namespace A382190.P18443416544135970716
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349255 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258049 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382190.P18443416544135970716

/-!
# A382191: Number of edges of the graph with code A076184(n).

The programs for A382191, there is no canonical definition to state claims against.
-/

/-! ## A382191.P7529413577350342126

`A000120(A076184(n+1))`
-/

namespace A382191.P7529413577350342126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A076184 (n + 1)).toNat

end

end A382191.P7529413577350342126

/-! ## A382191.P16409602237373712440

`A048881(lcm(2, A076184(n+1)))`
-/

namespace A382191.P16409602237373712440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (Int.lcm 2 (A076184 (n + 1)))

end

end A382191.P16409602237373712440

/-! ## A382191.P2927395083903262561

`A048881(2*A076184(n+1))`
-/

namespace A382191.P2927395083903262561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (2 * A076184 (n + 1)).toNat

end

end A382191.P2927395083903262561

/-! ## A382191.P289254902657612362

`A000120(A382756(n+1))-1`
-/

namespace A382191.P289254902657612362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A382756 (n + 1)).toNat - 1

end

end A382191.P289254902657612362

/-!
# A382192: Number of components of the graph with code A076184(n).

The programs for A382192, there is no canonical definition to state claims against.
-/

/-! ## A382192.P17813227829218781159

`A351014(gcd(A157915(2*n+5), A375017(n+1)))`
-/

namespace A382192.P17813227829218781159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351014 (Int.gcd (A157915 (2 * n + 5)) (A375017 (n + 1)))

end

end A382192.P17813227829218781159

/-! ## A382192.P5969150611753386172

`val(A334269(n+1)+A202699(n+1), 10)+1`
-/

namespace A382192.P5969150611753386172
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A334269 (n + 1) + A202699 (n + 1)).toNat 10 + 1

end

end A382192.P5969150611753386172

/-! ## A382192.P18062165167768381152

`A046223(gcd(A052130(n), A231348(n+2)))`
-/

namespace A382192.P18062165167768381152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046223 (Int.gcd (A052130 n) (A231348 (n + 2)))

end

end A382192.P18062165167768381152

/-! ## A382192.P4035768733987227878

`A111616(A372081(n+1)+A022303(n+1))`
-/

namespace A382192.P4035768733987227878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111616 (A372081 (n + 1) + A022303 (n + 1)).toNat

end

end A382192.P4035768733987227878

/-! ## A382192.P8775049431398174983

`gcd(A054350(n), A098969(n))`
-/

namespace A382192.P8775049431398174983
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A054350 n) (A098969 n)

end

end A382192.P8775049431398174983

/-!
# A382193: List of connected graphs, encoded as in A076184.

The programs for A382193, there is no canonical definition to state claims against.
-/

/-! ## A382193.P6249447382832319185

`record[A076184(n+1)/A382192(n+1)]`
-/

namespace A382193.P6249447382832319185
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076184 (n + 1) : ℚ) / (A382192 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A382193.P6249447382832319185

/-! ## A382193.P2917742473716591449

`A076184(A109234(n+1)%A243078(2*n+5))`
-/

namespace A382193.P2917742473716591449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076184 (Int.tmod (A109234 (n + 1)) (A243078 (2 * n + 5))).toNat

end

end A382193.P2917742473716591449

/-! ## A382193.P4123290205618281340

`∩[A076184(n+1), A203076(n)]`
-/

namespace A382193.P4123290205618281340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076184 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203076 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382193.P4123290205618281340

/-! ## A382193.P5659789322961759372

`∩[A076184(n+1), A171948(n+1)]`
-/

namespace A382193.P5659789322961759372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076184 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171948 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382193.P5659789322961759372

/-! ## A382193.P3802648317917181330

`record[A382281(A004177(n))]`
-/

namespace A382193.P3802648317917181330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382281 (A004177 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A382193.P3802648317917181330

/-!
# A382194: List of connected graphs that are squares, encoded as in A076184.

The programs for A382194, there is no canonical definition to state claims against.
-/

/-! ## A382194.P10635602233638449328

`eq[A071562(A237593(2*n+1)), A109395(n+1)]`
-/

namespace A382194.P10635602233638449328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071562 (A237593 (2 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109395 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A382194.P10635602233638449328

/-! ## A382194.P2979183419628678042

`A175339(A227364(n))`
-/

namespace A382194.P2979183419628678042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175339 (A227364 n).toNat

end

end A382194.P2979183419628678042

/-!
# A382199: Primes p such that for each digit of p, 2*p*(digit) + 1 is prime.

The programs for A382199, there is no canonical definition to state claims against.
-/

/-! ## A382199.P7015907416607959533

`p?[A382179(n+1)]`
-/

namespace A382199.P7015907416607959533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382179 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A382199.P7015907416607959533

/-! ## A382199.P7577886847417445337

`∩[A038618(n+1), A382179(n+1)]`
-/

namespace A382199.P7577886847417445337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382199.P7577886847417445337

/-! ## A382199.P18416731517215296971

`∩[A040062(n+1), A382179(n+1)]`
-/

namespace A382199.P18416731517215296971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382199.P18416731517215296971

/-! ## A382199.P1213537092172780991

`filter[A382179(n+1), A001222(#)]`
-/

namespace A382199.P1213537092172780991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382179 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j).toNat = 1) n)

end

end A382199.P1213537092172780991

/-! ## A382199.P2438493588331231435

`filter[A382179(n+1), A010051(#)]`
-/

namespace A382199.P2438493588331231435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382179 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A382199.P2438493588331231435

