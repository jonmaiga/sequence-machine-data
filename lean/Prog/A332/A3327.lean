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
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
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
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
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
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.window7_closers_references
import Tactics.generating_function
import Tactics.recursion_induction
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A332700: A(n, k) = Sum_{j=0..n} j!*Stirling2(n, j)*(k-1)^(n-j), for n >= 0 and k >= 0, read by ascending antidiagonals.

The programs for A332700, there is no canonical definition to state claims against.
-/

/-! ## A332700.P12998572315419680724

`A326323(A061579(n%A141596(n)))`
-/

namespace A332700.P12998572315419680724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326323 (A061579 (Int.tmod (n : ℤ) (A141596 n)).toNat).toNat

end

end A332700.P12998572315419680724

/-! ## A332700.P16451942541422125966

`A326323(∑[2*n]%comp[∑[n]])`
-/

namespace A332700.P16451942541422125966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326323 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A332700.P16451942541422125966

/-! ## A332700.P3417368729351227795

`A167904(A256268(n))`
-/

namespace A332700.P3417368729351227795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167904 (A256268 n).toNat

end

end A332700.P3417368729351227795

/-! ## A332700.P12987069413377451109

`A317746(A135900(n))`
-/

namespace A332700.P12987069413377451109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317746 (A135900 n).toNat

end

end A332700.P12987069413377451109

/-!
# A332701: Lexicographically earliest sequence of distinct positive terms such that the digitsum of a(n) is the length of a(n+1).

The programs for A332701, there is no canonical definition to state claims against.
-/

/-! ## A332701.P14413909983504790607

`A245062(lt[A000700(n), A070979(n+1)])`
-/

namespace A332701.P14413909983504790607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245062 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A332701.P14413909983504790607

/-! ## A332701.P14110744865403495104

`A245062(lt[A006649(n), A113389(n)])`
-/

namespace A332701.P14110744865403495104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006649 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113389 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245062 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A332701.P14110744865403495104

/-!
# A332704: Record indices of the ratio A280008(n) / A002375(n) (Goldbach conjecture related).

The programs for A332704, there is no canonical definition to state claims against.
-/

/-! ## A332704.P12493072777426696422

`A071053(A134826(n+1)+A000169(n+1))`
-/

namespace A332704.P12493072777426696422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071053 (A134826 (n + 1) + A000169 (n + 1)).toNat

end

end A332704.P12493072777426696422

/-!
# A332705: Number of unit square faces (or surface area) of a stage-n Menger sponge.

The programs for A332705, the canonical program `A332705.P7985966596760899598` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332705 has offset 0).

The definition of A332705 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332705.P7066516918152779384

`ogf((6-96x)/(1-28x+160x^2))`
-/

namespace A332705.P7066516918152779384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -96] [1, -28, 160] n

end

end A332705.P7066516918152779384

namespace A332705

/-- `ogf((6-96x)/(1-28x+160x^2))` -/
def P7066516918152779384.Spec : Prop :=
  ∀ n, P7066516918152779384.a n = A332705 n

/-- Found by the tactic `generating_function`. -/
theorem P7066516918152779384.correct : P7066516918152779384.Spec := by
  sequence_tactic Tactics.generating_function [A332705] [A332705.P7066516918152779384.a, A332705.P7985966596760899598.a] [] {numerator := [6, -96], denominator := [1, -28, 160], expansion := "program", features := []}

end A332705

/-! ## A332705.P7985966596760899598

`2*20^n+4*8^n`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332705

/-- `2*20^n+4*8^n` -/
def P7985966596760899598.Spec : Prop :=
  ∀ n, (P7985966596760899598.a n : ℤ) = A332705 n

theorem P7985966596760899598.correct : P7985966596760899598.Spec := by
  intro n
  simp only [A332705]

end A332705

/-! ## A332705.P3838132669965910527

`28*a(n-1)-160*a(n-2)` with `a(0)=6, a(1)=72`
-/

namespace A332705.P3838132669965910527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 72] fun n a =>
  28 * a (n - 1) - 160 * a (n - 2)

end

end A332705.P3838132669965910527

namespace A332705

/-- `28*a(n-1)-160*a(n-2)` -/
def P3838132669965910527.Spec : Prop :=
  ∀ n, P3838132669965910527.a n = A332705 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3838132669965910527.correct : P3838132669965910527.Spec := by
  sequence_tactic Tactics.recursion_induction [A332705] [A332705.P3838132669965910527.a, A332705.P7985966596760899598.a] [] {seeds := 2, shifts := [1, 2], recursive := "program"}

end A332705

/-! ## A332705.P9621563989625624632

`2*(A013730(n)+A009964(n))`
-/

namespace A332705.P9621563989625624632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A013730 n + A009964 n)

end

end A332705.P9621563989625624632

namespace A332705

/-- `2*(A013730(n)+A009964(n))` -/
def P9621563989625624632.Spec : Prop :=
  ∀ n, P9621563989625624632.a n = A332705 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9621563989625624632.correct : P9621563989625624632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332705] [A332705.P9621563989625624632.a, A332705.P7985966596760899598.a] [A009964, A009964.P4172866360070751422.a, A013730, A013730.P2917030097575924018.a]

end A332705

/-! ## A332705.P17095274945143606126

`Δ[A052548(2*n+1)]*A247313(n)`
-/

namespace A332705.P17095274945143606126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052548 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A247313 n

end

end A332705.P17095274945143606126

namespace A332705

/-- `Δ[A052548(2*n+1)]*A247313(n)` -/
def P17095274945143606126.Spec : Prop :=
  ∀ n, P17095274945143606126.a n = A332705 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17095274945143606126.correct : P17095274945143606126.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332705] [A332705.P17095274945143606126.f1, A332705.P17095274945143606126.a, A332705.P7985966596760899598.a] [A052548, A052548.P18180923888402085992.a, A247313, A247313.P13197956833150267392.a]

end A332705

/-! ## A332705.P8532119776679913519

`lcm(A011557(n)+A004171(n), A004171(n))`
-/

namespace A332705.P8532119776679913519
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A011557 n + A004171 n) (A004171 n)

end

end A332705.P8532119776679913519

namespace A332705

/-- `lcm(A011557(n)+A004171(n), A004171(n))` -/
def P8532119776679913519.Spec : Prop :=
  ∀ n, (P8532119776679913519.a n : ℤ) = A332705 n

end A332705

/-! ## A332705.P13427955161016866581

`(A004643(2*n)+2*A000079(n)²)*A000079(n+1)`
-/

namespace A332705.P13427955161016866581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004643 (2 * n) + 2 * A000079 n ^ 2) * A000079 (n + 1)

end

end A332705.P13427955161016866581

namespace A332705

/-- `(A004643(2*n)+2*A000079(n)²)*A000079(n+1)` -/
def P13427955161016866581.Spec : Prop :=
  ∀ n, P13427955161016866581.a n = A332705 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13427955161016866581.correct : P13427955161016866581.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332705] [A332705.P13427955161016866581.a, A332705.P7985966596760899598.a] [A000079, A000079.P10855139691139572931.a, A004643, A004643.P6153302396370785038.a]

end A332705

/-! ## A332705.P4532210108370383315

`(A026383(2*n)+A000079(n+1))*2*A000079(n)²`
-/

namespace A332705.P4532210108370383315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A026383 (2 * n) + A000079 (n + 1)) * (2 * A000079 n ^ 2)

end

end A332705.P4532210108370383315

namespace A332705

/-- `(A026383(2*n)+A000079(n+1))*2*A000079(n)²` -/
def P4532210108370383315.Spec : Prop :=
  ∀ n, P4532210108370383315.a n = A332705 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4532210108370383315.correct : P4532210108370383315.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332705] [A332705.P4532210108370383315.a, A332705.P7985966596760899598.a] [A000079, A000079.P10855139691139572931.a, A026383, A026383.P10508355315579602220.a]

end A332705

/-! ## A332705.P12431883294021057328

`(A056451(2*n)+A000079(n+1))*2*A000079(n)²`
-/

namespace A332705.P12431883294021057328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A056451 (2 * n) + A000079 (n + 1)) * (2 * A000079 n ^ 2)

end

end A332705.P12431883294021057328

namespace A332705

/-- `(A056451(2*n)+A000079(n+1))*2*A000079(n)²` -/
def P12431883294021057328.Spec : Prop :=
  ∀ n, P12431883294021057328.a n = A332705 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12431883294021057328.correct : P12431883294021057328.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332705] [A332705.P12431883294021057328.a, A332705.P7985966596760899598.a] [A000079, A000079.P10855139691139572931.a, A056451, A056451.P6670273673849657536.a]

end A332705

/-! ## A332705.P9985150908351199264

`(A286508(2*n)+2*A000079(n)²)*A000079(n+1)`
-/

namespace A332705.P9985150908351199264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A286508 (2 * n) + 2 * A000079 n ^ 2) * A000079 (n + 1)

end

end A332705.P9985150908351199264

namespace A332705

/-- `(A286508(2*n)+2*A000079(n)²)*A000079(n+1)` -/
def P9985150908351199264.Spec : Prop :=
  ∀ n, P9985150908351199264.a n = A332705 n

end A332705

/-!
# A332706: Index position of {2}^n within the list of partitions of 2n in canonical ordering.

The programs for A332706, there is no canonical definition to state claims against.
-/

/-! ## A332706.P3271528056160696289

`A058984(2*n)`
-/

namespace A332706.P3271528056160696289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058984 (2 * n)

end

end A332706.P3271528056160696289

/-! ## A332706.P12740152288520188208

`A000041(2*n)-n`
-/

namespace A332706.P12740152288520188208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (2 * n) - (n : ℤ)

end

end A332706.P12740152288520188208

/-! ## A332706.P11923217493917825483

`A058696(n)-n`
-/

namespace A332706.P11923217493917825483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058696 n - (n : ℤ)

end

end A332706.P11923217493917825483

/-! ## A332706.P17330628706746221996

`∑[A027336(2*n)]-n`
-/

namespace A332706.P17330628706746221996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027336 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A332706.P17330628706746221996

/-! ## A332706.P9129446280567887731

`A000065(2*n)+1-n`
-/

namespace A332706.P9129446280567887731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 (2 * n) + (1 - (n : ℤ))

end

end A332706.P9129446280567887731

/-! ## A332706.P7744458955366252800

`record[A000041(A014681(n))]-n`
-/

namespace A332706.P7744458955366252800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A332706.P7744458955366252800

/-! ## A332706.P17031403932378143597

`record[A000041(A029578(n))]-n`
-/

namespace A332706.P17031403932378143597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A029578 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A332706.P17031403932378143597

/-! ## A332706.P10495655304775607100

`record[A000041(A083220(n))]-n`
-/

namespace A332706.P10495655304775607100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A083220 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A332706.P10495655304775607100

/-! ## A332706.P7261883388564440464

`record[A000041(A131452(n))]-n`
-/

namespace A332706.P7261883388564440464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A131452 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A332706.P7261883388564440464

/-! ## A332706.P17908328267367641641

`A004250(A300576(n+2))+1`
-/

namespace A332706.P17908328267367641641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004250 (A300576 (n + 2)).toNat + 1

end

end A332706.P17908328267367641641

/-! ## A332706.P13758085432398516534

`A004250(A028310(2*n))+1`
-/

namespace A332706.P13758085432398516534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004250 (A028310 (2 * n)).toNat + 1

end

end A332706.P13758085432398516534

/-! ## A332706.P13847226323839161136

`A004250(A028310(n)+n)+1`
-/

namespace A332706.P13847226323839161136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004250 (A028310 n + (n : ℤ)).toNat + 1

end

end A332706.P13847226323839161136

/-! ## A332706.P15784343517732822118

`A001489(n)+A000041(2*n)`
-/

namespace A332706.P15784343517732822118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 n + A000041 (2 * n)

end

end A332706.P15784343517732822118

/-! ## A332706.P18079719816594406127

`A024000(n)+A000065(2*n)`
-/

namespace A332706.P18079719816594406127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 n + A000065 (2 * n)

end

end A332706.P18079719816594406127

/-! ## A332706.P1499704282119279728

`record[A000041(A026200(n+1))]-n`
-/

namespace A332706.P1499704282119279728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A026200 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A332706.P1499704282119279728

/-! ## A332706.P12653530198301474855

`A001057(2*n)+A000041(2*n)`
-/

namespace A332706.P12653530198301474855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (2 * n) + A000041 (2 * n)

end

end A332706.P12653530198301474855

/-! ## A332706.P11783474586122303298

`A139582(2*n)/2-n`
-/

namespace A332706.P11783474586122303298
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139582 (2 * n) : ℚ) / 2 - (n : ℚ)

end

end A332706.P11783474586122303298

/-! ## A332706.P13240897864069139689

`A000070(2*n+1)-(A120452(2*(n+1))+n)`
-/

namespace A332706.P13240897864069139689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 (2 * n + 1) - (A120452 (2 * (n + 1)) + (n : ℤ))

end

end A332706.P13240897864069139689

/-! ## A332706.P10633915398095611908

`A035363(4*n)-n`
-/

namespace A332706.P10633915398095611908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (4 * n) - (n : ℤ)

end

end A332706.P10633915398095611908

/-! ## A332706.P18174230533065829172

`A054225(A000217(2*n))-n`
-/

namespace A332706.P18174230533065829172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054225 (A000217 (2 * n)).toNat - (n : ℤ)

end

end A332706.P18174230533065829172

/-!
# A332707: Factors k > 2 such that the polynomial x^2 + k*x + 1 produces a new minimum of its Hardy-Littlewood constant.

The programs for A332707, there is no canonical definition to state claims against.
-/

/-! ## A332707.P15299362082535449200

`A206914(A003182(n))+A040976(n+1)`
-/

namespace A332707.P15299362082535449200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206914 (A003182 n).toNat + A040976 (n + 1)

end

end A332707.P15299362082535449200

/-! ## A332707.P11810384379424448754

`A000032(A334017(n+1))+p?[A059450(n)]`
-/

namespace A332707.P11810384379424448754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059450 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (A334017 (n + 1)).toNat + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A332707.P11810384379424448754

/-!
# A332710: Maximum value in n-th row of A332709.

The programs for A332710, there is no canonical definition to state claims against.
-/

/-! ## A332710.P3363111915491196582

`A078480(2+n)-and(1, n)`
-/

namespace A332710.P3363111915491196582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078480 (2 + n) - (Nat.land 1 n : ℤ)

end

end A332710.P3363111915491196582

/-! ## A332710.P9513369442112826252

`∑[A000271(n+2)]+(n+1)%2`
-/

namespace A332710.P9513369442112826252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000271 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (((n + 1) % 2 : ℕ) : ℤ)

end

end A332710.P9513369442112826252

/-! ## A332710.P11578036394473618827

`A078480(n+2)-A059841(n+1)`
-/

namespace A332710.P11578036394473618827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078480 (n + 2) - A059841 (n + 1)

end

end A332710.P11578036394473618827

/-! ## A332710.P8135760979686242654

`A000035(n+1)+∑[A000271(n+2)]`
-/

namespace A332710.P8135760979686242654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000271 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332710.P8135760979686242654

/-! ## A332710.P12843877998386525908

`A332709(A105343(n+1))`
-/

namespace A332710.P12843877998386525908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332709 (A105343 (n + 1)).toNat

end

end A332710.P12843877998386525908

/-!
# A332711: Sum of all numbers in bijective base-n numeration with digit sum n.

The programs for A332711, there is no canonical definition to state claims against.
-/

/-! ## A332711.P3639699110842338260

`A172474(∑[A279553(n)]²)`
-/

namespace A332711.P3639699110842338260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279553 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172474 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2).toNat

end

end A332711.P3639699110842338260

/-!
# A332712: a(n) = Sum_{d|n} mu(d/gcd(d, n/d)).

The programs for A332712, the canonical program `A332712.P1581201475283545442` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332712 has offset 1).

The definition of A332712 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, A008683(#/gcd(#, (n+1)/#))]` (program `A332712.P1581201475283545442`, by `A332712.P1581201475283545442.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332712.P1581201475283545442

`∑{d}[n+1, A008683(#/gcd(#, (n+1)/#))]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A332712

/-- `∑{d}[n+1, A008683(#/gcd(#, (n+1)/#))]` -/
def P1581201475283545442.Spec : Prop :=
  ∀ n, P1581201475283545442.a n = A332712 (n + 1)

theorem P1581201475283545442.correct : P1581201475283545442.Spec := by
  intro n
  simp only [A332712, Nat.add_sub_cancel]

end A332712

/-! ## A332712.P10198321609371272361

`∑{d}[n+1, A008683(lcm(#, (n+1)/#)/#)]`
-/

namespace A332712.P10198321609371272361
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 (SequenceMachineLib.roundAway ((Int.lcm (d : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))) : ℚ) / (d : ℚ))).toNat

end

end A332712.P10198321609371272361

namespace A332712

/-- `∑{d}[n+1, A008683(lcm(#, (n+1)/#)/#)]` -/
def P10198321609371272361.Spec : Prop :=
  ∀ n, P10198321609371272361.a n = A332712 (n + 1)

end A332712

/-! ## A332712.P1505641211116884488

`∑{d}[n+1, A010052((n+1)/#)*A112526(#)]`
-/

namespace A332712.P1505641211116884488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010052 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A112526 d

end

end A332712.P1505641211116884488

namespace A332712

/-- `∑{d}[n+1, A010052((n+1)/#)*A112526(#)]` -/
def P1505641211116884488.Spec : Prop :=
  ∀ n, P1505641211116884488.a n = A332712 (n + 1)

end A332712

/-! ## A332712.P5619779832362976123

`∑{d}[n+1, (-1)^A001222((n+1)/#)*A005361(#)]`
-/

namespace A332712.P5619779832362976123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (-1 : ℚ) ^ (A001222 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat : ℤ) * (A005361 d : ℚ)

end

end A332712.P5619779832362976123

namespace A332712

/-- `∑{d}[n+1, (-1)^A001222((n+1)/#)*A005361(#)]` -/
def P5619779832362976123.Spec : Prop :=
  ∀ n, P5619779832362976123.a n = (A332712 (n + 1) : ℚ)

end A332712

/-! ## A332712.P11263257585322346788

`abs(A389887(n+1))`
-/

namespace A332712.P11263257585322346788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A389887 (n + 1)|

end

end A332712.P11263257585322346788

namespace A332712

/-- `abs(A389887(n+1))` -/
def P11263257585322346788.Spec : Prop :=
  ∀ n, P11263257585322346788.a n = A332712 (n + 1)

end A332712

/-! ## A332712.P7227450806952922240

`∏{e}[n+1, A028242(#)]`
-/

namespace A332712.P7227450806952922240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A028242 (Nat.factorization (f1 n) p)

end

end A332712.P7227450806952922240

namespace A332712

/-- `∏{e}[n+1, A028242(#)]` -/
def P7227450806952922240.Spec : Prop :=
  ∀ n, P7227450806952922240.a n = A332712 (n + 1)

end A332712

/-! ## A332712.P691777156879319936

`∏{e}[n+1, A030451(#-1)]`
-/

namespace A332712.P691777156879319936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A030451 (Nat.factorization (f1 n) p - 1)

end

end A332712.P691777156879319936

namespace A332712

/-- `∏{e}[n+1, A030451(#-1)]` -/
def P691777156879319936.Spec : Prop :=
  ∀ n, P691777156879319936.a n = A332712 (n + 1)

end A332712

/-! ## A332712.P15038248972532449074

`∏{e}[n+1, ceil(A097062(#)/2)]`
-/

namespace A332712.P15038248972532449074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌈(A097062 (Nat.factorization (f1 n) p) : ℚ) / 2⌉

end

end A332712.P15038248972532449074

namespace A332712

/-- `∏{e}[n+1, ceil(A097062(#)/2)]` -/
def P15038248972532449074.Spec : Prop :=
  ∀ n, P15038248972532449074.a n = A332712 (n + 1)

end A332712

/-! ## A332712.P4984973542846871288

`∏{e}[n+1, A008619(#)-#%2]`
-/

namespace A332712.P4984973542846871288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (A008619 (Nat.factorization (f1 n) p) - ((Nat.factorization (f1 n) p % 2 : ℕ) : ℤ))

end

end A332712.P4984973542846871288

namespace A332712

/-- `∏{e}[n+1, A008619(#)-#%2]` -/
def P4984973542846871288.Spec : Prop :=
  ∀ n, P4984973542846871288.a n = A332712 (n + 1)

end A332712

/-! ## A332712.P2541789636877727989

`∏{e}[n+1, A047216(#+1)-2*#]`
-/

namespace A332712.P2541789636877727989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (A047216 (Nat.factorization (f1 n) p + 1) - (2 * Nat.factorization (f1 n) p : ℤ))

end

end A332712.P2541789636877727989

namespace A332712

/-- `∏{e}[n+1, A047216(#+1)-2*#]` -/
def P2541789636877727989.Spec : Prop :=
  ∀ n, P2541789636877727989.a n = A332712 (n + 1)

end A332712

/-! ## A332712.P11529512698635730332

`A369308(A056192(n+1))`
-/

namespace A332712.P11529512698635730332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369308 (A056192 (n + 1)).toNat

end

end A332712.P11529512698635730332

namespace A332712

/-- `A369308(A056192(n+1))` -/
def P11529512698635730332.Spec : Prop :=
  ∀ n, P11529512698635730332.a n = A332712 (n + 1)

end A332712

/-! ## A332712.P14685855035139740031

`gcd(A000038(n), A389887(n+1))`
-/

namespace A332712.P14685855035139740031
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A389887 (n + 1))

end

end A332712.P14685855035139740031

namespace A332712

/-- `gcd(A000038(n), A389887(n+1))` -/
def P14685855035139740031.Spec : Prop :=
  ∀ n, (P14685855035139740031.a n : ℤ) = A332712 (n + 1)

end A332712

/-! ## A332712.P8006779701606386885

`A008836(n+1)*A389887(n+1)`
-/

namespace A332712.P8006779701606386885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (n + 1) * A389887 (n + 1)

end

end A332712.P8006779701606386885

namespace A332712

/-- `A008836(n+1)*A389887(n+1)` -/
def P8006779701606386885.Spec : Prop :=
  ∀ n, P8006779701606386885.a n = A332712 (n + 1)

end A332712

/-! ## A332712.P8726439517917499432

`A307423(n+1)*A389887(n+1)`
-/

namespace A332712.P8726439517917499432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307423 (n + 1) * A389887 (n + 1)

end

end A332712.P8726439517917499432

namespace A332712

/-- `A307423(n+1)*A389887(n+1)` -/
def P8726439517917499432.Spec : Prop :=
  ∀ n, P8726439517917499432.a n = A332712 (n + 1)

end A332712

/-! ## A332712.P3529835759686677900

`∑{d}[n+1, A005361(#)*A008836((n+1)/#)]`
-/

namespace A332712.P3529835759686677900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A005361 d * A008836 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332712.P3529835759686677900

namespace A332712

/-- `∑{d}[n+1, A005361(#)*A008836((n+1)/#)]` -/
def P3529835759686677900.Spec : Prop :=
  ∀ n, P3529835759686677900.a n = A332712 (n + 1)

end A332712

/-! ## A332712.P12018376888171108200

`∑{d}[n+1, A046951(#)*A363551((n+1)/#)]`
-/

namespace A332712.P12018376888171108200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046951 d * A363551 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332712.P12018376888171108200

namespace A332712

/-- `∑{d}[n+1, A046951(#)*A363551((n+1)/#)]` -/
def P12018376888171108200.Spec : Prop :=
  ∀ n, P12018376888171108200.a n = A332712 (n + 1)

end A332712

/-! ## A332712.P2686299329719193217

`A046951(n+1)/A325837(n+1)*A365550(n+1)`
-/

namespace A332712.P2686299329719193217
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046951 (n + 1) : ℚ) / (A325837 (n + 1) : ℚ) * (A365550 (n + 1) : ℚ)

end

end A332712.P2686299329719193217

namespace A332712

/-- `A046951(n+1)/A325837(n+1)*A365550(n+1)` -/
def P2686299329719193217.Spec : Prop :=
  ∀ n, P2686299329719193217.a n = (A332712 (n + 1) : ℚ)

end A332712

/-! ## A332712.P8816874980595849961

`∏{e}[(n+1)², A110659(#)]`
-/

namespace A332712.P8816874980595849961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A110659 (Nat.factorization (f1 n) p)

end

end A332712.P8816874980595849961

namespace A332712

/-- `∏{e}[(n+1)², A110659(#)]` -/
def P8816874980595849961.Spec : Prop :=
  ∀ n, P8816874980595849961.a n = A332712 (n + 1)

end A332712

/-!
# A332713: a(n) = Sum_{d|n} phi(d/gcd(d, n/d)).

The programs for A332713, the canonical program `A332713.P18000649405297464785` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332713 has offset 1).

The definition of A332713 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, A000010(#/gcd(#, (n+1)/#))]` (program `A332713.P18000649405297464785`, by `A332713.P18000649405297464785.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332713.P18000649405297464785

`∑{d}[n+1, A000010(#/gcd(#, (n+1)/#))]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A332713

/-- `∑{d}[n+1, A000010(#/gcd(#, (n+1)/#))]` -/
def P18000649405297464785.Spec : Prop :=
  ∀ n, P18000649405297464785.a n = A332713 (n + 1)

theorem P18000649405297464785.correct : P18000649405297464785.Spec := by
  intro n
  simp only [A332713, Nat.add_sub_cancel]

end A332713

/-! ## A332713.P7817305937555498877

`∑{d}[n+1, A000010(lcm(#, (n+1)/#)/#)]`
-/

namespace A332713.P7817305937555498877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 (SequenceMachineLib.roundAway ((Int.lcm (d : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))) : ℚ) / (d : ℚ))).toNat

end

end A332713.P7817305937555498877

namespace A332713

/-- `∑{d}[n+1, A000010(lcm(#, (n+1)/#)/#)]` -/
def P7817305937555498877.Spec : Prop :=
  ∀ n, P7817305937555498877.a n = A332713 (n + 1)

end A332713

/-! ## A332713.P9593383146456127040

`∑{d}[n+1, A010052((n+1)/#)*A055653(#)]`
-/

namespace A332713.P9593383146456127040
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010052 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A055653 d

end

end A332713.P9593383146456127040

namespace A332713

/-- `∑{d}[n+1, A010052((n+1)/#)*A055653(#)]` -/
def P9593383146456127040.Spec : Prop :=
  ∀ n, P9593383146456127040.a n = A332713 (n + 1)

end A332713

/-! ## A332713.P4521098992453899735

`∑{#}[n, A010052((n+1)/gcd(n+1, #+1))*A055653(gcd(n+1, #+1))/A000010((n+1)/gcd(n+1, #+1))]`
-/

namespace A332713.P4521098992453899735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A010052 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Nat.gcd (n + 1) (k + 1) : ℚ))).toNat * A055653 (Nat.gcd (n + 1) (k + 1)) : ℚ) / (A000010 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Nat.gcd (n + 1) (k + 1) : ℚ))).toNat : ℚ)

end

end A332713.P4521098992453899735

namespace A332713

/-- `∑{#}[n, A010052((n+1)/gcd(n+1, #+1))*A055653(gcd(n+1, #+1))/A000010((n+1)/gcd(n+1, #+1))]` -/
def P4521098992453899735.Spec : Prop :=
  ∀ n, P4521098992453899735.a n = (A332713 (n + 1) : ℚ)

end A332713

/-! ## A332713.P17424258502132475637

`∑{d}[n+1, A046951(#)*A114810((n+1)/#)]`
-/

namespace A332713.P17424258502132475637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046951 d * A114810 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332713.P17424258502132475637

namespace A332713

/-- `∑{d}[n+1, A046951(#)*A114810((n+1)/#)]` -/
def P17424258502132475637.Spec : Prop :=
  ∀ n, P17424258502132475637.a n = A332713 (n + 1)

end A332713

/-! ## A332713.P7358086875125668987

`∑{d}[n+1, A008836(#)*A360522((n+1)/#)]`
-/

namespace A332713.P7358086875125668987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008836 d * A360522 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332713.P7358086875125668987

namespace A332713

/-- `∑{d}[n+1, A008836(#)*A360522((n+1)/#)]` -/
def P7358086875125668987.Spec : Prop :=
  ∀ n, P7358086875125668987.a n = A332713 (n + 1)

end A332713

/-! ## A332713.P15418515930008233025

`∑{d}[n+1, A076752(#)*A395496((n+1)/#)]`
-/

namespace A332713.P15418515930008233025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A076752 d * A395496 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332713.P15418515930008233025

namespace A332713

/-- `∑{d}[n+1, A076752(#)*A395496((n+1)/#)]` -/
def P15418515930008233025.Spec : Prop :=
  ∀ n, P15418515930008233025.a n = A332713 (n + 1)

end A332713

/-!
# A332716: Number of compositions of n^2 where each part is less than or equal to n.

The programs for A332716, there is no canonical definition to state claims against.
-/

/-! ## A332716.P10122858924856062082

`A364526(n²)`
-/

namespace A332716.P10122858924856062082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364526 (n ^ 2)

end

end A332716.P10122858924856062082

/-!
# A332718: Number of possible eventual periods of cellular automaton rule 110 in a cyclic universe of width n.

The programs for A332718, there is no canonical definition to state claims against.
-/

/-! ## A332718.P15488623059353372628

`Δ[eq[1, A332717(n+1)]]`
-/

namespace A332718.P15488623059353372628
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332717 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A332718.P15488623059353372628

/-! ## A332718.P17737095587464789161

`Δ[record[n-A332717(A000027(n+1))]]`
-/

namespace A332718.P17737095587464789161
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A332717 (A000027 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332718.P17737095587464789161

/-! ## A332718.P3357453686306967993

`Δ[record[A023443(n)-A332717(n+1)]]`
-/

namespace A332718.P3357453686306967993
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 n - A332717 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332718.P3357453686306967993

/-! ## A332718.P14295948216552101048

`A329320(A275329(n))`
-/

namespace A332718.P14295948216552101048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329320 (A275329 n).toNat

end

end A332718.P14295948216552101048

/-! ## A332718.P11679403562209643827

`A211272(A050871(n+1))`
-/

namespace A332718.P11679403562209643827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211272 (A050871 (n + 1)).toNat

end

end A332718.P11679403562209643827

/-!
# A332719: Index position of {n}^3 within the list of partitions of 3n in canonical ordering.

The programs for A332719, there is no canonical definition to state claims against.
-/

/-! ## A332719.P4070555695692706311

`A330661(A152949(3*n+1)%A000070(3*n+1))`
-/

namespace A332719.P4070555695692706311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330661 (Int.tmod (A152949 (3 * n + 1)) (A000070 (3 * n + 1))).toNat

end

end A332719.P4070555695692706311

/-! ## A332719.P12028502673663894123

`A262689(A073391(n)-n)`
-/

namespace A332719.P12028502673663894123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262689 (A073391 n - (n : ℤ)).toNat

end

end A332719.P12028502673663894123

/-!
# A332720: Index position of {3}^n within the list of partitions of 3n in canonical ordering.

The programs for A332720, there is no canonical definition to state claims against.
-/

/-! ## A332720.P16264684766916247576

`A000041(3*n)-A331952(n+1)`
-/

namespace A332720.P16264684766916247576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (3 * n) - A331952 (n + 1)

end

end A332720.P16264684766916247576

/-! ## A332720.P5272273146295666557

`A000041(3*n)-A253186(3*n)`
-/

namespace A332720.P5272273146295666557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (3 * n) - A253186 (3 * n)

end

end A332720.P5272273146295666557

/-! ## A332720.P1837216987734531901

`A000041(3*n)+1-A077043(n+1)`
-/

namespace A332720.P1837216987734531901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (3 * n) + 1 - A077043 (n + 1)

end

end A332720.P1837216987734531901

/-! ## A332720.P16267630376520863231

`A000041(3*n)+1-A001399(3*n)`
-/

namespace A332720.P16267630376520863231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (3 * n) + (1 - A001399 (3 * n))

end

end A332720.P16267630376520863231

/-! ## A332720.P4701365981114373660

`A000065(3*n)+2-A001399(3*n)`
-/

namespace A332720.P4701365981114373660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 (3 * n) + (2 - A001399 (3 * n))

end

end A332720.P4701365981114373660

/-! ## A332720.P12882656418527661862

`A000041(3*n)-(A211540(3*(n+1))+n)`
-/

namespace A332720.P12882656418527661862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (3 * n) - (A211540 (3 * (n + 1)) + (n : ℤ))

end

end A332720.P12882656418527661862

/-! ## A332720.P7868074709930067712

`A000041(3*n)-A057353(A135276(2*n))`
-/

namespace A332720.P7868074709930067712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (3 * n) - A057353 (A135276 (2 * n)).toNat

end

end A332720.P7868074709930067712

/-!
# A332722: Index position of [2n-1, 2n-3, ..., 3, 1] within the list of partitions of n^2 in canonical ordering.

The programs for A332722, there is no canonical definition to state claims against.
-/

/-! ## A332722.P16560143180697957990

`A195120(A218679(n))`
-/

namespace A332722.P16560143180697957990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195120 (A218679 n).toNat

end

end A332722.P16560143180697957990

/-! ## A332722.P14648686262506316025

`A276797(A228714(n))+1`
-/

namespace A332722.P14648686262506316025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276797 (A228714 n).toNat + 1

end

end A332722.P14648686262506316025

/-!
# A332724: Number of length n - 1 ordered set partitions of {1..n} where no element of any block is greater than any element of a non-adjacent consecutive block.

The programs for A332724, the canonical program `A332724.P7717163579128536045` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332724 has offset 0).

The definition of A332724 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332724.P7717163579128536045

`2*a(n-1)+a(n-2)-2*a(n-3)-a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=6, a(4)=14`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332724

/-- `2*a(n-1)+a(n-2)-2*a(n-3)-a(n-4)` -/
def P7717163579128536045.Spec : Prop :=
  ∀ n, P7717163579128536045.a n = A332724 n

theorem P7717163579128536045.correct : P7717163579128536045.Spec := by
  intro n
  simp only [A332724]

end A332724

/-! ## A332724.P3699010480785396166

`ogf((x^2+4x^3+x^4)/(1-2x-x^2+2x^3+x^4))`
-/

namespace A332724.P3699010480785396166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 4, 1] [1, -2, -1, 2, 1] n

end

end A332724.P3699010480785396166

namespace A332724

/-- `ogf((x^2+4x^3+x^4)/(1-2x-x^2+2x^3+x^4))` -/
def P3699010480785396166.Spec : Prop :=
  ∀ n, P3699010480785396166.a n = A332724 n

/-- Found by the tactic `generating_function`. -/
theorem P3699010480785396166.correct : P3699010480785396166.Spec := by
  sequence_tactic Tactics.generating_function [A332724] [A332724.P3699010480785396166.a, A332724.P7717163579128536045.a] [] {numerator := [0, 0, 1, 4, 1], denominator := [1, -2, -1, 2, 1], expansion := "program", seeds := 5, shifts := [1, 2, 3, 4], features := []}

end A332724

/-! ## A332724.P8248479252546563668

`A006478(n)+A057428(n)+A045925(n)`
-/

namespace A332724.P8248479252546563668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006478 n + (A057428 n + A045925 n)

end

end A332724.P8248479252546563668

namespace A332724

/-- `A006478(n)+A057428(n)+A045925(n)` -/
def P8248479252546563668.Spec : Prop :=
  ∀ n, P8248479252546563668.a n = A332724 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8248479252546563668.correct : P8248479252546563668.Spec := by
  sequence_tactic Tactics.window7_closers_references [A332724] [A332724.P8248479252546563668.a, A332724.P7717163579128536045.a] [A006478, A006478.P12481983628482939867.a, A045925, A045925.P2609971174242523106.a, A057428, A057428.P8574537373872850588.a, A000045, A000045.P1633355882836688186.a]

end A332724

/-! ## A332724.P4390647699674183783

`(n*record[A000032(n)])%A023610(n)`
-/

namespace A332724.P4390647699674183783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A023610 n)

end

end A332724.P4390647699674183783

namespace A332724

/-- `(n*record[A000032(n)])%A023610(n)` -/
def P4390647699674183783.Spec : Prop :=
  ∀ n, P4390647699674183783.a n = A332724 n

end A332724

/-! ## A332724.P13985045058034888106

`(n*A000032(n+1))%A023610(n)`
-/

namespace A332724.P13985045058034888106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * A000032 (n + 1)) (A023610 n)

end

end A332724.P13985045058034888106

namespace A332724

/-- `(n*A000032(n+1))%A023610(n)` -/
def P13985045058034888106.Spec : Prop :=
  ∀ n, P13985045058034888106.a n = A332724 n

end A332724

/-! ## A332724.P14423153623021065487

`(n*A000204(n+1))%A023610(n)`
-/

namespace A332724.P14423153623021065487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * A000204 (n + 1)) (A023610 n)

end

end A332724.P14423153623021065487

namespace A332724

/-- `(n*A000204(n+1))%A023610(n)` -/
def P14423153623021065487.Spec : Prop :=
  ∀ n, P14423153623021065487.a n = A332724 n

end A332724

/-! ## A332724.P793796209103916897

`A004799(n+1)%(A004798(n+1)-A045925(n))`
-/

namespace A332724.P793796209103916897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004799 (n + 1)) (A004798 (n + 1) - A045925 n)

end

end A332724.P793796209103916897

namespace A332724

/-- `A004799(n+1)%(A004798(n+1)-A045925(n))` -/
def P793796209103916897.Spec : Prop :=
  ∀ n, P793796209103916897.a n = A332724 n

end A332724

/-!
# A332725: Heinz numbers of integer partitions whose negated first differences are not unimodal.

The programs for A332725, there is no canonical definition to state claims against.
-/

/-! ## A332725.P16722660149909812221

`3*A091454(A032555(n+1))`
-/

namespace A332725.P16722660149909812221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A091454 (A032555 (n + 1)).toNat

end

end A332725.P16722660149909812221

/-! ## A332725.P17616511750348076635

`3*A091454(A082217(n+1))`
-/

namespace A332725.P17616511750348076635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A091454 (A082217 (n + 1)).toNat

end

end A332725.P17616511750348076635

/-! ## A332725.P8252879311005091896

`18*A059485(A077739(n+1))`
-/

namespace A332725.P8252879311005091896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  18 * A059485 (A077739 (n + 1)).toNat

end

end A332725.P8252879311005091896

/-! ## A332725.P7344655253750024517

`A091454(n+1)*A215885(A061134(n+1))`
-/

namespace A332725.P7344655253750024517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091454 (n + 1) * A215885 (A061134 (n + 1)).toNat

end

end A332725.P7344655253750024517

/-!
# A332726: Number of compositions of n whose run-lengths are unimodal.

The programs for A332726, there is no canonical definition to state claims against.
-/

/-! ## A332726.P6940729364577557193

`A011782(n)-A332727(n)`
-/

namespace A332726.P6940729364577557193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A332727 n

end

end A332726.P6940729364577557193

/-! ## A332726.P1778236032544831118

`∑[A034008(n)]-A332727(n)`
-/

namespace A332726.P1778236032544831118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A332727 n

end

end A332726.P1778236032544831118

/-! ## A332726.P11397266981333876711

`A001523(n)+A115981(n)-A332727(n)`
-/

namespace A332726.P11397266981333876711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001523 n + (A115981 n - A332727 n)

end

end A332726.P11397266981333876711

/-! ## A332726.P9353069948693177488

`A332836(n)+A332871(n)-A332727(n)`
-/

namespace A332726.P9353069948693177488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332836 n + (A332871 n - A332727 n)

end

end A332726.P9353069948693177488

/-! ## A332726.P6790378918007803963

`Δ[A056469(n)]-A332727(n)`
-/

namespace A332726.P6790378918007803963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056469 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A332727 n

end

end A332726.P6790378918007803963

/-! ## A332726.P2518281700010419221

`Δ[A094373(n)]-A332727(n)`
-/

namespace A332726.P2518281700010419221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094373 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A332727 n

end

end A332726.P2518281700010419221

/-! ## A332726.P2552352210319114999

`Δ[A131577(n)]-A332727(n)`
-/

namespace A332726.P2552352210319114999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A332727 n

end

end A332726.P2552352210319114999

/-! ## A332726.P4465853907996214585

`A130321(A161680(n))-A332727(n)`
-/

namespace A332726.P4465853907996214585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 (A161680 n).toNat - A332727 n

end

end A332726.P4465853907996214585

/-!
# A332727: Number of compositions of n whose run-lengths are not unimodal.

The programs for A332727, there is no canonical definition to state claims against.
-/

/-! ## A332727.P13690431561548206015

`ceil(2^(n-1))-A332726(round(sqrt(n²+1)))`
-/

namespace A332727.P13690431561548206015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ - A332726 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

end

end A332727.P13690431561548206015

/-! ## A332727.P537165691744456003

`A001523(n)+A115981(n)-A332726(n)`
-/

namespace A332727.P537165691744456003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001523 n + (A115981 n - A332726 n)

end

end A332727.P537165691744456003

/-! ## A332727.P9379127334658531400

`A011782(n)-A332726(n)%A199772(n+2)`
-/

namespace A332727.P9379127334658531400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - Int.tmod (A332726 n) (A199772 (n + 2))

end

end A332727.P9379127334658531400

/-! ## A332727.P18265704787360629031

`A180601(A372076(n+1))`
-/

namespace A332727.P18265704787360629031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180601 (A372076 (n + 1)).toNat

end

end A332727.P18265704787360629031

/-! ## A332727.P1821051757208212765

`A057911(A146921(n+2))`
-/

namespace A332727.P1821051757208212765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057911 (A146921 (n + 2)).toNat

end

end A332727.P1821051757208212765

/-!
# A332728: Number of integer partitions of n whose negated first differences (assuming the last part is zero) are unimodal.

The programs for A332728, there is no canonical definition to state claims against.
-/

/-! ## A332728.P15778514100508382257

`A000041(n)-A332744(n)`
-/

namespace A332728.P15778514100508382257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A332744 n

end

end A332728.P15778514100508382257

/-! ## A332728.P14345288259628229390

`∑[A002865(n)]-A332744(n)`
-/

namespace A332728.P14345288259628229390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A332744 n

end

end A332728.P14345288259628229390

/-! ## A332728.P2531299713660721880

`A035363(2*n)-A332744(n)`
-/

namespace A332728.P2531299713660721880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * n) - A332744 n

end

end A332728.P2531299713660721880

/-! ## A332728.P451868536249818414

`A133041(n)-(A332744(n)+n)`
-/

namespace A332728.P451868536249818414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133041 n - (A332744 n + (n : ℤ))

end

end A332728.P451868536249818414

/-! ## A332728.P2697506440802416450

`A332283(n)+A332284(n)-A332744(n)`
-/

namespace A332728.P2697506440802416450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332283 n + (A332284 n - A332744 n)

end

end A332728.P2697506440802416450

/-! ## A332728.P699509878221641275

`A284592(A000096(n))-A332744(n)`
-/

namespace A332728.P699509878221641275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284592 (A000096 n).toNat - A332744 n

end

end A332728.P699509878221641275

/-! ## A332728.P16464357769525431287

`A284592(A000217(n))-A332744(n)`
-/

namespace A332728.P16464357769525431287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284592 (A000217 n).toNat - A332744 n

end

end A332728.P16464357769525431287

/-! ## A332728.P10099624202454554863

`A299769(A000124(n))-A332744(n)`
-/

namespace A332728.P10099624202454554863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299769 (A000124 n).toNat - A332744 n

end

end A332728.P10099624202454554863

/-!
# A332729: Number of nonnegative integer n X n matrices with row and column sums 2 and sum of entries below the main diagonal n - 1.

The programs for A332729, there is no canonical definition to state claims against.
-/

/-! ## A332729.P5892909411534180255

`A269742((n+1)²-(n+1)+1)`
-/

namespace A332729.P5892909411534180255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269742 (((n + 1) ^ 2 : ℤ) - (n + 1 : ℤ) + 1).toNat

end

end A332729.P5892909411534180255

/-! ## A332729.P16317654252758615864

`A269742(lcm(n+1, n)+1)`
-/

namespace A332729.P16317654252758615864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269742 (Nat.lcm (n + 1) n + 1)

end

end A332729.P16317654252758615864

/-!
# A332730: a(n) = Sum_{d|n} tau(d/gcd(d, n/d)), where tau = A000005.

The programs for A332730, the canonical program `A332730.P3482831465883486988` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332730 has offset 1).

The definition of A332730 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, A000005(#/gcd(#, (n+1)/#))]` (program `A332730.P3482831465883486988`, by `A332730.P3482831465883486988.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332730.P8572861949830629075

`∑{d}[n+1, A322483(#)]`
-/

namespace A332730.P8572861949830629075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A322483 d

end

end A332730.P8572861949830629075

namespace A332730

/-- `∑{d}[n+1, A322483(#)]` -/
def P8572861949830629075.Spec : Prop :=
  ∀ n, P8572861949830629075.a n = A332730 (n + 1)

end A332730

/-! ## A332730.P3482831465883486988

`∑{d}[n+1, A000005(#/gcd(#, (n+1)/#))]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A332730

/-- `∑{d}[n+1, A000005(#/gcd(#, (n+1)/#))]` -/
def P3482831465883486988.Spec : Prop :=
  ∀ n, P3482831465883486988.a n = A332730 (n + 1)

theorem P3482831465883486988.correct : P3482831465883486988.Spec := by
  intro n
  simp only [A332730, Nat.add_sub_cancel]

end A332730

/-! ## A332730.P15922273306552003503

`∑{d}[n+1, A000005((n+1)/#)*A295316(#)]`
-/

namespace A332730.P15922273306552003503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A295316 d

end

end A332730.P15922273306552003503

namespace A332730

/-- `∑{d}[n+1, A000005((n+1)/#)*A295316(#)]` -/
def P15922273306552003503.Spec : Prop :=
  ∀ n, P15922273306552003503.a n = A332730 (n + 1)

end A332730

/-! ## A332730.P15568740088891474695

`∑{d}[n+1, A000005(A019554(#))]`
-/

namespace A332730.P15568740088891474695
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 (A019554 d).toNat

end

end A332730.P15568740088891474695

namespace A332730

/-- `∑{d}[n+1, A000005(A019554(#))]` -/
def P15568740088891474695.Spec : Prop :=
  ∀ n, P15568740088891474695.a n = A332730 (n + 1)

end A332730

/-! ## A332730.P10523381774753905955

`∑{d}[n+1, A000005(sqrt(A053143(#)))]`
-/

namespace A332730.P10523381774753905955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 (SequenceMachineLib.roundAway (Real.sqrt (A053143 d : ℝ))).toNat

end

end A332730.P10523381774753905955

namespace A332730

/-- `∑{d}[n+1, A000005(sqrt(A053143(#)))]` -/
def P10523381774753905955.Spec : Prop :=
  ∀ n, P10523381774753905955.a n = A332730 (n + 1)

end A332730

/-! ## A332730.P11170084323067947931

`∑{d}[n+1, A046951(#)*A056671((n+1)/#)]`
-/

namespace A332730.P11170084323067947931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046951 d * A056671 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332730.P11170084323067947931

namespace A332730

/-- `∑{d}[n+1, A046951(#)*A056671((n+1)/#)]` -/
def P11170084323067947931.Spec : Prop :=
  ∀ n, P11170084323067947931.a n = A332730 (n + 1)

end A332730

/-! ## A332730.P15092084377822034231

`∑{d}[n+1, A124315(#)*A189021((n+1)/#)]`
-/

namespace A332730.P15092084377822034231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A124315 d * A189021 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332730.P15092084377822034231

namespace A332730

/-- `∑{d}[n+1, A124315(#)*A189021((n+1)/#)]` -/
def P15092084377822034231.Spec : Prop :=
  ∀ n, P15092084377822034231.a n = A332730 (n + 1)

end A332730

/-! ## A332730.P3839334926059209638

`∑{d}[n+1, A034444(#)*A401088((n+1)/#)]`
-/

namespace A332730.P3839334926059209638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034444 d * A401088 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332730.P3839334926059209638

namespace A332730

/-- `∑{d}[n+1, A034444(#)*A401088((n+1)/#)]` -/
def P3839334926059209638.Spec : Prop :=
  ∀ n, P3839334926059209638.a n = A332730 (n + 1)

end A332730

/-! ## A332730.P819609697610877596

`∑{d}[n+1, A130054(#)*A385135((n+1)/#)]`
-/

namespace A332730.P819609697610877596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A130054 d * A385135 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332730.P819609697610877596

namespace A332730

/-- `∑{d}[n+1, A130054(#)*A385135((n+1)/#)]` -/
def P819609697610877596.Spec : Prop :=
  ∀ n, P819609697610877596.a n = A332730 (n + 1)

end A332730

/-! ## A332730.P16633311610229482008

`∏{e}[(n+1)*∏{p}[n+1, #], A213706(#)]`
-/

namespace A332730.P16633311610229482008
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A213706 (Nat.factorization (f1 n) p)

end

end A332730.P16633311610229482008

namespace A332730

/-- `∏{e}[(n+1)*∏{p}[n+1, #], A213706(#)]` -/
def P16633311610229482008.Spec : Prop :=
  ∀ n, P16633311610229482008.a n = A332730 (n + 1)

end A332730

/-!
# A332732: Dirichlet g.f.: zeta(6*s) / (zeta(s) * zeta(2*s) * zeta(3*s)).

The programs for A332732, the canonical program `A332732.P17493840999222546194` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332732 has offset 1).

The definition of A332732 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A299406, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A332732.P17493840999222546194

`∑{d}[n+1, A007427((n+1)/#)*A299406(#)]`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A332732

/-- `∑{d}[n+1, A007427((n+1)/#)*A299406(#)]` -/
def P17493840999222546194.Spec : Prop :=
  ∀ n, P17493840999222546194.a n = A332732 (n + 1)

theorem P17493840999222546194.correct : P17493840999222546194.Spec := by
  intro n
  simp only [A332732, Nat.add_sub_cancel]

end A332732

/-! ## A332732.P1327658730935975654

`∏{e}[1+n, A163810(#)]`
-/

namespace A332732.P1327658730935975654
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A163810 (Nat.factorization (f1 n) p)

end

end A332732.P1327658730935975654

namespace A332732

/-- `∏{e}[1+n, A163810(#)]` -/
def P1327658730935975654.Spec : Prop :=
  ∀ n, P1327658730935975654.a n = A332732 (n + 1)

end A332732

/-! ## A332732.P13758558419483283311

`∏{e}[1+n, A000484(#+2)]`
-/

namespace A332732.P13758558419483283311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A000484 (Nat.factorization (f1 n) p + 2)

end

end A332732.P13758558419483283311

namespace A332732

/-- `∏{e}[1+n, A000484(#+2)]` -/
def P13758558419483283311.Spec : Prop :=
  ∀ n, P13758558419483283311.a n = A332732 (n + 1)

end A332732

/-! ## A332732.P3715952501865161868

`∏{e}[n+1, 1-A164965(#)]`
-/

namespace A332732.P3715952501865161868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (1 - A164965 (Nat.factorization (f1 n) p))

end

end A332732.P3715952501865161868

namespace A332732

/-- `∏{e}[n+1, 1-A164965(#)]` -/
def P3715952501865161868.Spec : Prop :=
  ∀ n, P3715952501865161868.a n = A332732 (n + 1)

end A332732

/-! ## A332732.P13155881420907588163

`∏{e}[n+1, 1-A026394(#+3)%3]`
-/

namespace A332732.P13155881420907588163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (1 - Int.tmod (A026394 (Nat.factorization (f1 n) p + 3)) 3)

end

end A332732.P13155881420907588163

namespace A332732

/-- `∏{e}[n+1, 1-A026394(#+3)%3]` -/
def P13155881420907588163.Spec : Prop :=
  ∀ n, P13155881420907588163.a n = A332732 (n + 1)

end A332732

/-! ## A332732.P10418591956356455209

`A076479(n+1)*A387298(n+1)`
-/

namespace A332732.P10418591956356455209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076479 (n + 1) * A387298 (n + 1)

end

end A332732.P10418591956356455209

namespace A332732

/-- `A076479(n+1)*A387298(n+1)` -/
def P10418591956356455209.Spec : Prop :=
  ∀ n, P10418591956356455209.a n = A332732 (n + 1)

end A332732

/-! ## A332732.P17155879823776408695

`A307427(n+1)*A387298(n+1)`
-/

namespace A332732.P17155879823776408695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307427 (n + 1) * A387298 (n + 1)

end

end A332732.P17155879823776408695

namespace A332732

/-- `A307427(n+1)*A387298(n+1)` -/
def P17155879823776408695.Spec : Prop :=
  ∀ n, P17155879823776408695.a n = A332732 (n + 1)

end A332732

/-! ## A332732.P6828674963817318574

`∑{d}[n+1, A355837(#)*A387298((n+1)/#)]`
-/

namespace A332732.P6828674963817318574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A355837 d * A387298 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332732.P6828674963817318574

namespace A332732

/-- `∑{d}[n+1, A355837(#)*A387298((n+1)/#)]` -/
def P6828674963817318574.Spec : Prop :=
  ∀ n, P6828674963817318574.a n = A332732 (n + 1)

end A332732

/-! ## A332732.P12501318087961956285

`A008836(n+1)*A210826(A003557(n+1))`
-/

namespace A332732.P12501318087961956285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (n + 1) * A210826 (A003557 (n + 1)).toNat

end

end A332732.P12501318087961956285

namespace A332732

/-- `A008836(n+1)*A210826(A003557(n+1))` -/
def P12501318087961956285.Spec : Prop :=
  ∀ n, P12501318087961956285.a n = A332732 (n + 1)

end A332732

/-! ## A332732.P13970360962762883022

`∏{e}[n+1, A010892(A296906(A296906(#+1)+1))]`
-/

namespace A332732.P13970360962762883022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A010892 (A296906 (A296906 (Nat.factorization (f1 n) p + 1) + 1).toNat).toNat

end

end A332732.P13970360962762883022

namespace A332732

/-- `∏{e}[n+1, A010892(A296906(A296906(#+1)+1))]` -/
def P13970360962762883022.Spec : Prop :=
  ∀ n, P13970360962762883022.a n = A332732 (n + 1)

end A332732

/-! ## A332732.P17809771759404186833

`∏{e}[(n+1)², A280261(#)]`
-/

namespace A332732.P17809771759404186833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A280261 (Nat.factorization (f1 n) p)

end

end A332732.P17809771759404186833

namespace A332732

/-- `∏{e}[(n+1)², A280261(#)]` -/
def P17809771759404186833.Spec : Prop :=
  ∀ n, P17809771759404186833.a n = A332732 (n + 1)

end A332732

/-!
# A332735: Numbers of graphs which are double triangle descendants of K_5 with four more vertices than triangles.

The programs for A332735, the canonical program `A332735.P13956116092235961794` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332735 has offset 9).

The definition of A332735 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332735.P13956116092235961794

`ogf((1+4x+3x^2+6x^3+3x^4+4x^5+4x^7-3x^8+3x^9-x^10+x^11)/(1-2x+2x^3-2x^4+2x^5-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332735

/-- `ogf((1+4x+3x^2+6x^3+3x^4+4x^5+4x^7-3x^8+3x^9-x^10+x^11)/(1-2x+2x^3-2x^4+2x^5-2x^7+x^8))` -/
def P13956116092235961794.Spec : Prop :=
  ∀ n, P13956116092235961794.a n = A332735 (n + 9)

theorem P13956116092235961794.correct : P13956116092235961794.Spec := by
  intro n
  simp only [A332735, Nat.add_sub_cancel]

end A332735

/-! ## A332735.P15313726121681744025

`A104739(A317186(n+1))-1`
-/

namespace A332735.P15313726121681744025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104739 (A317186 (n + 1)).toNat - 1

end

end A332735.P15313726121681744025

namespace A332735

/-- `A104739(A317186(n+1))-1` -/
def P15313726121681744025.Spec : Prop :=
  ∀ n, P15313726121681744025.a n = A332735 (n + 9)

end A332735

/-! ## A332735.P15557880878727220554

`A064412(n+1)+A001221(A309056(2*n+1))`
-/

namespace A332735.P15557880878727220554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064412 (n + 1) + A001221 (A309056 (2 * n + 1)).toNat

end

end A332735.P15557880878727220554

namespace A332735

/-- `A064412(n+1)+A001221(A309056(2*n+1))` -/
def P15557880878727220554.Spec : Prop :=
  ∀ n, P15557880878727220554.a n = A332735 (n + 9)

end A332735

/-!
# A332737: Composite terms of A181659, where the sum of the iterated totient function attains a record.

The programs for A332737, there is no canonical definition to state claims against.
-/

/-! ## A332737.P11424642119502440138

`∩[A181659(n+1), A286322(n+1)]`
-/

namespace A332737.P11424642119502440138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181659 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286322 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332737.P11424642119502440138

/-! ## A332737.P7659088935308888086

`filter[A181659(n+2), A373481(#)]`
-/

namespace A332737.P7659088935308888086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181659 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A332737.P7659088935308888086

/-! ## A332737.P13857521816863222623

`filter[A181659(n+1), A066247(#)]`
-/

namespace A332737.P13857521816863222623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181659 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A332737.P13857521816863222623

/-!
# A332739: Numbers k such that usigma(x) = k has a unique solution, where usigma(k) is the sum of unitary divisors of k (A034448).

The programs for A332739, there is no canonical definition to state claims against.
-/

/-! ## A332739.P8317839097327948034

`eq[1, A063974(n+1)]+1`
-/

namespace A332739.P8317839097327948034
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063974 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A332739.P8317839097327948034

/-! ## A332739.P18290819100397000884

`filter[A063977(n+1), A063974(#)]`
-/

namespace A332739.P18290819100397000884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063977 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A063974 (f1 j).toNat = 1) n)

end

end A332739.P18290819100397000884

/-! ## A332739.P1217958114546434705

`eq[1, A063974(A000038(n)+n)]`
-/

namespace A332739.P1217958114546434705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063974 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A332739.P1217958114546434705

/-! ## A332739.P18038346850773320353

`eq[A057427(n), A063974(A028310(n))]`
-/

namespace A332739.P18038346850773320353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063974 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A332739.P18038346850773320353

/-! ## A332739.P9348236884013359466

`record[A000027(n+1)/A000032(A063974(n+1))]`
-/

namespace A332739.P9348236884013359466
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (A000032 (A063974 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332739.P9348236884013359466

/-! ## A332739.P16883371974908731768

`eq[A057427(n), A063974(A065033(2*n))]`
-/

namespace A332739.P16883371974908731768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063974 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A332739.P16883371974908731768

/-!
# A332741: Number of unimodal negated permutations of a multiset whose multiplicities are the prime indices of n.

The programs for A332741, the canonical program `A332741.P2852046075847775525` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332741 has offset 1).

The definition of A332741 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332741.P2852046075847775525

`A064553(A052126(1+n))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A332741

/-- `A064553(A052126(1+n))` -/
def P2852046075847775525.Spec : Prop :=
  ∀ n, P2852046075847775525.a n = A332741 (n + 1)

theorem P2852046075847775525.correct : P2852046075847775525.Spec := by
  intro n
  simp only [A332741, Nat.add_sub_cancel]

end A332741

/-! ## A332741.P3370691703056100284

`A332294(A130065(n+1))`
-/

namespace A332741.P3370691703056100284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332294 (A130065 (n + 1)).toNat

end

end A332741.P3370691703056100284

namespace A332741

/-- `A332294(A130065(n+1))` -/
def P3370691703056100284.Spec : Prop :=
  ∀ n, P3370691703056100284.a n = A332741 (n + 1)

end A332741

/-! ## A332741.P2541754045036442691

`A318762(n+1)-A332742(n+1)`
-/

namespace A332741.P2541754045036442691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (n + 1) - A332742 (n + 1)

end

end A332741.P2541754045036442691

namespace A332741

/-- `A318762(n+1)-A332742(n+1)` -/
def P2541754045036442691.Spec : Prop :=
  ∀ n, P2541754045036442691.a n = A332741 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2541754045036442691.correct : P2541754045036442691.Spec := by
  sequence_tactic Tactics.unfold_references [A332741] [A332741.P2541754045036442691.a, A332741.P2852046075847775525.a] [A052126, A052126.P1944428405920482243.a, A064553, A064553.P13324500715989758241.a, A318762, A318762.P1577526234185032386.a, A332742, A332742.P393402574281145277.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A003963, A003963.P6853423646423809573.a, A006530, A006530.P7497384957521200611.a, A008480, A008480.P11368251790691963799.a, A181821, A181821.P11277667539367847379.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A108951, A108951.P1294613322156543690.a, A122111, A122111.P18124015185857335041.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A355939, A355939.P3567040578845444235.f1, A355939.P3567040578845444235.f2, A355939.P3567040578845444235.f3, A355939.P3567040578845444235.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023416, A023416.P8124303482289229133.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A105560, A105560.P10934841406439867276.a] {features := ["choose"]}

end A332741

/-! ## A332741.P15353847009343339569

`A064553(n+1)/A159081(n+1)`
-/

namespace A332741.P15353847009343339569
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064553 (n + 1) : ℚ) / (A159081 (n + 1) : ℚ)

end

end A332741.P15353847009343339569

namespace A332741

/-- `A064553(n+1)/A159081(n+1)` -/
def P15353847009343339569.Spec : Prop :=
  ∀ n, P15353847009343339569.a n = (A332741 (n + 1) : ℚ)

end A332741

/-! ## A332741.P1649046838400880349

`A064553(n+1)/(A061395(n+1)+1)`
-/

namespace A332741.P1649046838400880349
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064553 (n + 1) : ℚ) / (A061395 (n + 1) + 1 : ℚ)

end

end A332741.P1649046838400880349

namespace A332741

/-- `A064553(n+1)/(A061395(n+1)+1)` -/
def P1649046838400880349.Spec : Prop :=
  ∀ n, P1649046838400880349.a n = (A332741 (n + 1) : ℚ)

end A332741

/-! ## A332741.P7643440907472216653

`A000005(A124859(A331188(n+1)))`
-/

namespace A332741.P7643440907472216653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A124859 (A331188 (n + 1)).toNat).toNat

end

end A332741.P7643440907472216653

namespace A332741

/-- `A000005(A124859(A331188(n+1)))` -/
def P7643440907472216653.Spec : Prop :=
  ∀ n, P7643440907472216653.a n = A332741 (n + 1)

end A332741

/-! ## A332741.P4629780580359366326

`A322813(A358137(n+1))`
-/

namespace A332741.P4629780580359366326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322813 (A358137 (n + 1)).toNat

end

end A332741.P4629780580359366326

namespace A332741

/-- `A322813(A358137(n+1))` -/
def P4629780580359366326.Spec : Prop :=
  ∀ n, P4629780580359366326.a n = A332741 (n + 1)

end A332741

/-!
# A332742: Number of non-unimodal negated permutations of a multiset whose multiplicities are the prime indices of n.

The programs for A332742, the canonical program `A332742.P393402574281145277` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332742 has offset 1).

The definition of A332742 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332742.P393402574281145277

`A318762(n+1)-A332741(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A332742

/-- `A318762(n+1)-A332741(n+1)` -/
def P393402574281145277.Spec : Prop :=
  ∀ n, P393402574281145277.a n = A332742 (n + 1)

theorem P393402574281145277.correct : P393402574281145277.Spec := by
  intro n
  simp only [A332742, Nat.add_sub_cancel]

end A332742

/-! ## A332742.P6117768116954095778

`A318762(n+1)-A064553(A052126(n+1))`
-/

namespace A332742.P6117768116954095778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (n + 1) - A064553 (A052126 (n + 1)).toNat

end

end A332742.P6117768116954095778

namespace A332742

/-- `A318762(n+1)-A064553(A052126(n+1))` -/
def P6117768116954095778.Spec : Prop :=
  ∀ n, P6117768116954095778.a n = A332742 (n + 1)

end A332742

/-! ## A332742.P17945019154312204605

`A112624(n+1)*A124794(n+1)-A332294(2*A052126(n+1))`
-/

namespace A332742.P17945019154312204605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112624 (n + 1) * A124794 (n + 1) - A332294 (2 * A052126 (n + 1)).toNat

end

end A332742.P17945019154312204605

namespace A332742

/-- `A112624(n+1)*A124794(n+1)-A332294(2*A052126(n+1))` -/
def P17945019154312204605.Spec : Prop :=
  ∀ n, P17945019154312204605.a n = A332742 (n + 1)

end A332742

/-! ## A332742.P2834833070988501972

`A333146(A181821(n+1))`
-/

namespace A332742.P2834833070988501972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333146 (A181821 (n + 1)).toNat

end

end A332742.P2834833070988501972

namespace A332742

/-- `A333146(A181821(n+1))` -/
def P2834833070988501972.Spec : Prop :=
  ∀ n, P2834833070988501972.a n = A332742 (n + 1)

end A332742

/-! ## A332742.P1089780924132600653

`A318762(n+1)-A333145(A181821(n+1))`
-/

namespace A332742.P1089780924132600653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (n + 1) - A333145 (A181821 (n + 1)).toNat

end

end A332742.P1089780924132600653

namespace A332742

/-- `A318762(n+1)-A333145(A181821(n+1))` -/
def P1089780924132600653.Spec : Prop :=
  ∀ n, P1089780924132600653.a n = A332742 (n + 1)

end A332742

/-!
# A332743: Number of non-unimodal compositions of n covering an initial interval of positive integers.

The programs for A332743, there is no canonical definition to state claims against.
-/

/-! ## A332743.P9228842307152950597

`A107429(A233583(n+1))-A227038(n)`
-/

namespace A332743.P9228842307152950597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107429 (A233583 (n + 1)).toNat - A227038 n

end

end A332743.P9228842307152950597

/-! ## A332743.P244691723787167742

`∑[A341839(A147114(n+1))-1]`
-/

namespace A332743.P244691723787167742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341839 (A147114 (n + 1)).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332743.P244691723787167742

/-! ## A332743.P132100138148345971

`A338430(or(A000111(n), A322280(n)))`
-/

namespace A332743.P132100138148345971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338430 (Int.lor (A000111 n) (A322280 n)).toNat

end

end A332743.P132100138148345971

/-! ## A332743.P18258620956859098501

`A010423(A068034(n))`
-/

namespace A332743.P18258620956859098501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010423 (A068034 n).toNat

end

end A332743.P18258620956859098501

/-! ## A332743.P17790778779142964826

`A335599(A036635(n))`
-/

namespace A332743.P17790778779142964826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335599 (A036635 n).toNat

end

end A332743.P17790778779142964826

/-!
# A332744: Number of integer partitions of n whose negated first differences (assuming the last part is zero) are not unimodal.

The programs for A332744, there is no canonical definition to state claims against.
-/

/-! ## A332744.P1331472397266635886

`A000041(n)-A332728(n)`
-/

namespace A332744.P1331472397266635886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A332728 n

end

end A332744.P1331472397266635886

/-! ## A332744.P362841453529205323

`∑[A002865(n)]-A332728(n)`
-/

namespace A332744.P362841453529205323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A332728 n

end

end A332744.P362841453529205323

/-! ## A332744.P13815733876580637893

`A000065(n)+1-A332728(n)`
-/

namespace A332744.P13815733876580637893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 n + (1 - A332728 n)

end

end A332744.P13815733876580637893

/-! ## A332744.P11158690778444246701

`A035363(2*n)-A332728(n)`
-/

namespace A332744.P11158690778444246701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * n) - A332728 n

end

end A332744.P11158690778444246701

/-! ## A332744.P16544697673610734998

`A119620(2*n)-A332728(n)`
-/

namespace A332744.P16544697673610734998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119620 (2 * n) - A332728 n

end

end A332744.P16544697673610734998

/-! ## A332744.P9202520674658849917

`A027187(n)+A027193(n)-A332728(n)`
-/

namespace A332744.P9202520674658849917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027187 n + (A027193 n - A332728 n)

end

end A332744.P9202520674658849917

/-! ## A332744.P11690132757584130357

`A102425(n)+A102437(n)-A332728(n)`
-/

namespace A332744.P11690132757584130357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102425 n + (A102437 n - A332728 n)

end

end A332744.P11690132757584130357

/-! ## A332744.P11942743658274508727

`A124227(n)+A124228(n)-A332728(n)`
-/

namespace A332744.P11942743658274508727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124227 n + (A124228 n - A332728 n)

end

end A332744.P11942743658274508727

/-! ## A332744.P15257751168480351722

`A171979(n)+A240302(n)-A332728(n)`
-/

namespace A332744.P15257751168480351722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171979 n + (A240302 n - A332728 n)

end

end A332744.P15257751168480351722

/-! ## A332744.P9998780245604505573

`A183011(n)/A183010(n)-A332728(n)`
-/

namespace A332744.P9998780245604505573
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183011 n : ℚ) / (A183010 n : ℚ) - (A332728 n : ℚ)

end

end A332744.P9998780245604505573

/-! ## A332744.P11113161043819672937

`A182713(n+1)+A240056(n+1)-A332728(n)`
-/

namespace A332744.P11113161043819672937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182713 (n + 1) + (A240056 (n + 1) - A332728 n)

end

end A332744.P11113161043819672937

/-! ## A332744.P11788327116023483470

`A369696(n)-(A369697(n)+A332728(n))`
-/

namespace A332744.P11788327116023483470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369696 n - (A369697 n + A332728 n)

end

end A332744.P11788327116023483470

/-! ## A332744.P3623754043572284577

`A332283(n)+A332284(n)-A332728(n)`
-/

namespace A332744.P3623754043572284577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332283 n + (A332284 n - A332728 n)

end

end A332744.P3623754043572284577

/-! ## A332744.P13776540229102993821

`A000079(n)-(A332728(n)+A208739(n))`
-/

namespace A332744.P13776540229102993821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - (A332728 n + A208739 n)

end

end A332744.P13776540229102993821

/-! ## A332744.P13544577893875361573

`A208738(n)-(A332728(n)+A208740(n+1))`
-/

namespace A332744.P13544577893875361573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208738 n - (A332728 n + A208740 (n + 1))

end

end A332744.P13544577893875361573

/-! ## A332744.P15614193495728258981

`A284592(A000096(n))-A332728(n)`
-/

namespace A332744.P15614193495728258981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284592 (A000096 n).toNat - A332728 n

end

end A332744.P15614193495728258981

/-! ## A332744.P7820547059638855852

`A284592(A000217(n))-A332728(n)`
-/

namespace A332744.P7820547059638855852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284592 (A000217 n).toNat - A332728 n

end

end A332744.P7820547059638855852

/-! ## A332744.P9744208705983881101

`A299769(A000124(n))-A332728(n)`
-/

namespace A332744.P9744208705983881101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299769 (A000124 n).toNat - A332728 n

end

end A332744.P9744208705983881101

/-!
# A332745: Number of integer partitions of n whose run-lengths are either weakly increasing or weakly decreasing.

The programs for A332745, there is no canonical definition to state claims against.
-/

/-! ## A332745.P6818556138715444552

`A000041(n)-A332641(n)`
-/

namespace A332745.P6818556138715444552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A332641 n

end

end A332745.P6818556138715444552

/-! ## A332745.P2873109034932438113

`sqrt(A001255(n))-A332641(n)`
-/

namespace A332745.P2873109034932438113
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) - (A332641 n : ℝ)

end

end A332745.P2873109034932438113

/-! ## A332745.P770668036289785809

`∑[A002865(n)]-A332641(n)`
-/

namespace A332745.P770668036289785809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A332641 n

end

end A332745.P770668036289785809

/-! ## A332745.P13976904828346797196

`A194543(∑[n])-A332641(n)`
-/

namespace A332745.P13976904828346797196
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194543 (∑ j ∈ Finset.range (n + 1), f1 j) - A332641 n

end

end A332745.P13976904828346797196

/-! ## A332745.P11479850790513403379

`A332638(n)+A332280(n)-A332746(n)`
-/

namespace A332745.P11479850790513403379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332638 n + A332280 n - A332746 n

end

end A332745.P11479850790513403379

/-!
# A332746: Number of integer partitions of n such that either the run-lengths or the negated run-lengths are unimodal.

The programs for A332746, there is no canonical definition to state claims against.
-/

/-! ## A332746.P16347292395100941108

`A000041(n)-A332640(n)`
-/

namespace A332746.P16347292395100941108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A332640 n

end

end A332746.P16347292395100941108

/-! ## A332746.P14628973776800856023

`sqrt(A001255(n))-A332640(n)`
-/

namespace A332746.P14628973776800856023
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) - (A332640 n : ℝ)

end

end A332746.P14628973776800856023

/-! ## A332746.P9933458896176937482

`∑[A002865(n)]-A332640(n)`
-/

namespace A332746.P9933458896176937482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A332640 n

end

end A332746.P9933458896176937482

/-! ## A332746.P2574637711683202638

`A054225(∑[n])-A332640(n)`
-/

namespace A332746.P2574637711683202638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054225 (∑ j ∈ Finset.range (n + 1), f1 j) - A332640 n

end

end A332746.P2574637711683202638

/-!
# A332747: Number of compositions of n^2, such that each element of [n] is used at least once as a part.

The programs for A332747, there is no canonical definition to state claims against.
-/

/-! ## A332747.P8777618899578413702

`A000203(A175772((1-2*n)²))`
-/

namespace A332747.P8777618899578413702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A175772 ((1 - (2 * n : ℤ)) ^ 2).toNat).toNat

end

end A332747.P8777618899578413702

/-!
# A332748: The number of permutations of {1,1,1,2,2,2,...,n,n,n} such that each triple of k's (k=1..n) is equally spaced with b(k) other elements in between and b(1) >= b(2) >= ... >= b(n).

The programs for A332748, there is no canonical definition to state claims against.
-/

/-! ## A332748.P533502712087194764

`A332762(∑[n+2]-1)`
-/

namespace A332748.P533502712087194764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332762 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A332748.P533502712087194764

/-!
# A332752: The number of permutations of {1,1,1,1,2,2,2,2,...,n,n,n,n} such that each quadruple of k's (k=1..n) is equally spaced with b(k) other elements in between, and b(1) >= b(2) >= ... >= b(n).

The programs for A332752, there is no canonical definition to state claims against.
-/

/-! ## A332752.P14054944927537061358

`A332762(∑[n+3])`
-/

namespace A332752.P14054944927537061358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332762 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A332752.P14054944927537061358

/-!
# A332754: a(n) = Sum_{k=1..n-1} ((-1)^(k+n+1)*binomial(k,floor(k/2))).

The programs for A332754, the canonical program `A332754.P3513506641856712829` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332754 has offset 1).

The definition of A332754 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n-1, (-1)^(#+1+n+1+1)*C(#+1, floor((#+1)/2))]` (program `A332754.P3513506641856712829`, by `A332754.P3513506641856712829.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332754.P3513506641856712829

`∑{#}[n-1, (-1)^(#+1+n+1+1)*C(#+1, floor((#+1)/2))]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332754

/-- `∑{#}[n-1, (-1)^(#+1+n+1+1)*C(#+1, floor((#+1)/2))]` -/
def P3513506641856712829.Spec : Prop :=
  ∀ n, P3513506641856712829.a n = A332754 (n + 1)

theorem P3513506641856712829.correct : P3513506641856712829.Spec := by
  intro n
  simp only [A332754, Nat.add_sub_cancel]

end A332754

/-! ## A332754.P13812366647564851096

`A191790(n)+n%2`
-/

namespace A332754.P13812366647564851096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191790 n + ((n % 2 : ℕ) : ℤ)

end

end A332754.P13812366647564851096

namespace A332754

/-- `A191790(n)+n%2` -/
def P13812366647564851096.Spec : Prop :=
  ∀ n, P13812366647564851096.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P10825314309462176498

`A191790(n)+A000035(n)`
-/

namespace A332754.P10825314309462176498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191790 n + A000035 n

end

end A332754.P10825314309462176498

namespace A332754

/-- `A191790(n)+A000035(n)` -/
def P10825314309462176498.Spec : Prop :=
  ∀ n, P10825314309462176498.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P12407230786861271677

`A086905(n)-A033999(n)`
-/

namespace A332754.P12407230786861271677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086905 n - A033999 n

end

end A332754.P12407230786861271677

namespace A332754

/-- `A086905(n)-A033999(n)` -/
def P12407230786861271677.Spec : Prop :=
  ∀ n, P12407230786861271677.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P14582325371971146081

`A191790(n)+A059841(n+1)`
-/

namespace A332754.P14582325371971146081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191790 n + A059841 (n + 1)

end

end A332754.P14582325371971146081

namespace A332754

/-- `A191790(n)+A059841(n+1)` -/
def P14582325371971146081.Spec : Prop :=
  ∀ n, P14582325371971146081.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P2573053388936840214

`A191790(n)-(A059841(n)-1)`
-/

namespace A332754.P2573053388936840214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191790 n - (A059841 n - 1)

end

end A332754.P2573053388936840214

namespace A332754

/-- `A191790(n)-(A059841(n)-1)` -/
def P2573053388936840214.Spec : Prop :=
  ∀ n, P2573053388936840214.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P79946089077751886

`Δ[A124642(n)]`
-/

namespace A332754.P79946089077751886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124642 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332754.P79946089077751886

namespace A332754

/-- `Δ[A124642(n)]` -/
def P79946089077751886.Spec : Prop :=
  ∀ n, P79946089077751886.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P15990911101716433394

`abs(1-∑[A126930(n)])`
-/

namespace A332754.P15990911101716433394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126930 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - ∑ j ∈ Finset.range (n + 1), f1 j|

end

end A332754.P15990911101716433394

namespace A332754

/-- `abs(1-∑[A126930(n)])` -/
def P15990911101716433394.Spec : Prop :=
  ∀ n, P15990911101716433394.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P9584706881807647815

`A001405(n)-a(n-1)` with `a(0)=0`
-/

namespace A332754.P9584706881807647815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A001405 n - a (n - 1)

end

end A332754.P9584706881807647815

namespace A332754

/-- `A001405(n)-a(n-1)` -/
def P9584706881807647815.Spec : Prop :=
  ∀ n, P9584706881807647815.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P16216892573268581265

`A014495(n)+1-a(n-1)` with `a(0)=0`
-/

namespace A332754.P16216892573268581265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A014495 n + (1 - a (n - 1))

end

end A332754.P16216892573268581265

namespace A332754

/-- `A014495(n)+1-a(n-1)` -/
def P16216892573268581265.Spec : Prop :=
  ∀ n, P16216892573268581265.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P11007203014743573209

`A051920(n)-1-a(n-1)` with `a(0)=0`
-/

namespace A332754.P11007203014743573209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A051920 n - 1 - a (n - 1)

end

end A332754.P11007203014743573209

namespace A332754

/-- `A051920(n)-1-a(n-1)` -/
def P11007203014743573209.Spec : Prop :=
  ∀ n, P11007203014743573209.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P2289110204233890379

`Δ[A174783(n)+A059841(n)]`
-/

namespace A332754.P2289110204233890379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174783 n + A059841 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332754.P2289110204233890379

namespace A332754

/-- `Δ[A174783(n)+A059841(n)]` -/
def P2289110204233890379.Spec : Prop :=
  ∀ n, P2289110204233890379.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P3625047865445636172

`Δ[A174783(n)-A000035(n)]`
-/

namespace A332754.P3625047865445636172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174783 n - A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332754.P3625047865445636172

namespace A332754

/-- `Δ[A174783(n)-A000035(n)]` -/
def P3625047865445636172.Spec : Prop :=
  ∀ n, P3625047865445636172.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P16116868167872955058

`A124642(n+1)-A124642(n)`
-/

namespace A332754.P16116868167872955058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124642 (n + 1) - A124642 n

end

end A332754.P16116868167872955058

namespace A332754

/-- `A124642(n+1)-A124642(n)` -/
def P16116868167872955058.Spec : Prop :=
  ∀ n, P16116868167872955058.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P1807691774445203656

`A138364(n)+A126869(n)-a(n-1)` with `a(0)=0`
-/

namespace A332754.P1807691774445203656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A138364 n + A126869 n - a (n - 1)

end

end A332754.P1807691774445203656

namespace A332754

/-- `A138364(n)+A126869(n)-a(n-1)` -/
def P1807691774445203656.Spec : Prop :=
  ∀ n, P1807691774445203656.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P869391721183230780

`Δ[A072100(n+1)-a(n-1)]` with `a(0)=1`
-/

namespace A332754.P869391721183230780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A072100 (n + 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332754.P869391721183230780

namespace A332754

/-- `Δ[A072100(n+1)-a(n-1)]` -/
def P869391721183230780.Spec : Prop :=
  ∀ n, P869391721183230780.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P13194488178045339302

`Δ[a(n-2)+A063886(n)/2]` with `a(0)=1, a(1)=1`
-/

namespace A332754.P13194488178045339302
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) + (A063886 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332754.P13194488178045339302

namespace A332754

/-- `Δ[a(n-2)+A063886(n)/2]` -/
def P13194488178045339302.Spec : Prop :=
  ∀ n, P13194488178045339302.a n = (A332754 (n + 1) : ℚ)

end A332754

/-! ## A332754.P6472157466969507755

`Δ[Δ[A000975(n)]-A191394(n)]`
-/

namespace A332754.P6472157466969507755
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000975 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A191394 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332754.P6472157466969507755

namespace A332754

/-- `Δ[Δ[A000975(n)]-A191394(n)]` -/
def P6472157466969507755.Spec : Prop :=
  ∀ n, P6472157466969507755.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P5082913555261915049

`C(n, floor(n/2))-a(n-1)` with `a(0)=0`
-/

namespace A332754.P5082913555261915049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (Nat.choose n ⌊(n : ℚ) / 2⌋.toNat : ℤ) - a (n - 1)

end

end A332754.P5082913555261915049

namespace A332754

/-- `C(n, floor(n/2))-a(n-1)` -/
def P5082913555261915049.Spec : Prop :=
  ∀ n, P5082913555261915049.a n = A332754 (n + 1)

end A332754

/-! ## A332754.P4532732084432671826

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A005773(#)]`
-/

namespace A332754.P4532732084432671826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 1) k : ℚ) * (A005773 k : ℚ)

end

end A332754.P4532732084432671826

namespace A332754

/-- `∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A005773(#)]` -/
def P4532732084432671826.Spec : Prop :=
  ∀ n, P4532732084432671826.a n = (A332754 (n + 1) : ℚ)

end A332754

/-!
# A332755: Lapidary numbers.

The programs for A332755, there is no canonical definition to state claims against.
-/

/-! ## A332755.P17243242193577218389

`A000196(floor(sqrt(A148582(n))))`
-/

namespace A332755.P17243242193577218389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (Int.sqrt (A148582 n)).toNat

end

end A332755.P17243242193577218389

/-! ## A332755.P5115645832162248479

`or(A100617(A092483(n+1)), A165656(n))`
-/

namespace A332755.P5115645832162248479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A100617 (A092483 (n + 1)).toNat) (A165656 n)

end

end A332755.P5115645832162248479

/-! ## A332755.P975597793626178742

`A300287(A000050(n))`
-/

namespace A332755.P975597793626178742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300287 (A000050 n).toNat

end

end A332755.P975597793626178742

/-!
# A332756: A loop sequence within Pi. Let a(1) = 19. For n > 1, a(n+1) is the position of the first occurrence of a(n) after the decimal point in the decimal expansion of Pi.

The programs for A332756, the canonical program `A332756.P6828203272200601922` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332756 has offset 1).

The definition of A332756 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332756.P6828203272200601922

`a(n-3)` with `a(0)=19, a(1)=37, a(2)=46`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332756

/-- `a(n-3)` -/
def P6828203272200601922.Spec : Prop :=
  ∀ n, (P6828203272200601922.a n : ℤ) = A332756 (n + 1)

theorem P6828203272200601922.correct : P6828203272200601922.Spec := by
  intro n
  simp only [A332756, Nat.add_sub_cancel]

end A332756

/-!
# A332757: Number of involutions (plus identity) in the n-fold iterated wreath product of C_2.

The programs for A332757, the canonical program `A332757.P8668049927164071442` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332757 has offset 0).

The definition of A332757 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332757.P8668049927164071442

`a(n-1)²+2^(2^(n-1)-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332757

/-- `a(n-1)²+2^(2^(n-1)-1)` -/
def P8668049927164071442.Spec : Prop :=
  ∀ n, P8668049927164071442.a n = (A332757 n : ℝ)

end A332757

/-! ## A332757.P10002844956920050465

`A332868(Δ[2*a(n-1)])` with `a(0)=1, a(1)=1`
-/

namespace A332757.P10002844956920050465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332868 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A332757.P10002844956920050465

namespace A332757

/-- `A332868(Δ[2*a(n-1)])` -/
def P10002844956920050465.Spec : Prop :=
  ∀ n, P10002844956920050465.a n = A332757 n

end A332757

/-! ## A332757.P13134585444401486422

`A058891(n)+a(n-1)*a(n-1)` with `a(0)=1`
-/

namespace A332757.P13134585444401486422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A058891 n + a (n - 1) * a (n - 1)

end

end A332757.P13134585444401486422

namespace A332757

/-- `A058891(n)+a(n-1)*a(n-1)` -/
def P13134585444401486422.Spec : Prop :=
  ∀ n, P13134585444401486422.a n = A332757 n

end A332757

/-!
# A332758: Number of fixed-point free involutions in the n-fold iterated wreath product of C_2.

The programs for A332758, the canonical program `A332758.P17966372168693364990` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332758 has offset 0).

The definition of A332758 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332758.P17966372168693364990

`a(n-1)²+2^(2^(n-1)-1)` with `a(0)=0`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332758

/-- `a(n-1)²+2^(2^(n-1)-1)` -/
def P17966372168693364990.Spec : Prop :=
  ∀ n, P17966372168693364990.a n = (A332758 n : ℝ)

end A332758

/-! ## A332758.P12280256766009222989

`A058891(n)+a(n-1)²` with `a(0)=0`
-/

namespace A332758.P12280256766009222989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A058891 n + a (n - 1) ^ 2

end

end A332758.P12280256766009222989

namespace A332758

/-- `A058891(n)+a(n-1)²` -/
def P12280256766009222989.Spec : Prop :=
  ∀ n, P12280256766009222989.a n = A332758 n

end A332758

/-! ## A332758.P7769016639753199180

`A303837(n+1)*A332869(A034008(n))`
-/

namespace A332758.P7769016639753199180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303837 (n + 1) * A332869 (A034008 n).toNat

end

end A332758.P7769016639753199180

namespace A332758

/-- `A303837(n+1)*A332869(A034008(n))` -/
def P7769016639753199180.Spec : Prop :=
  ∀ n, P7769016639753199180.a n = A332758 n

end A332758

/-! ## A332758.P10898494528208489344

`char[A125121(n+1)]*A332840(A011782(n))`
-/

namespace A332758.P10898494528208489344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125121 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A332840 (A011782 n).toNat

end

end A332758.P10898494528208489344

namespace A332758

/-- `char[A125121(n+1)]*A332840(A011782(n))` -/
def P10898494528208489344.Spec : Prop :=
  ∀ n, P10898494528208489344.a n = A332758 n

end A332758

/-! ## A332758.P8770331153913175372

`char[A125121(n+1)]*A332840(A243088(n))`
-/

namespace A332758.P8770331153913175372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125121 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A332840 (A243088 n).toNat

end

end A332758.P8770331153913175372

namespace A332758

/-- `char[A125121(n+1)]*A332840(A243088(n))` -/
def P8770331153913175372.Spec : Prop :=
  ∀ n, P8770331153913175372.a n = A332758 n

end A332758

/-!
# A332759: Number of involutions (plus identity) in a fixed Sylow 2-subgroup of the symmetric group of degree n.

The programs for A332759, there is no canonical definition to state claims against.
-/

/-! ## A332759.P11560872840816877460

`A332868(floor(n/2))`
-/

namespace A332759.P11560872840816877460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332868 ⌊(n : ℚ) / 2⌋.toNat

end

end A332759.P11560872840816877460

/-! ## A332759.P3116889683833818192

`∏{e}[A016116(n), A332868(#)]`
-/

namespace A332759.P3116889683833818192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A332868 (Nat.factorization (f1 n).natAbs p)

end

end A332759.P3116889683833818192

/-! ## A332759.P13669486593855583365

`A064764(A098507(n))`
-/

namespace A332759.P13669486593855583365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064764 (A098507 n).toNat

end

end A332759.P13669486593855583365

/-! ## A332759.P16446090741939007663

`A088458(A110199(n))`
-/

namespace A332759.P16446090741939007663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088458 (A110199 n).toNat

end

end A332759.P16446090741939007663

/-! ## A332759.P16829674641611629619

`A003960(A332868(n))`
-/

namespace A332759.P16829674641611629619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003960 (A332868 n).toNat

end

end A332759.P16829674641611629619

/-!
# A332760: Triangle of number of connected graphs with n>=2 nodes and maximum degree 1<=k<n.

The programs for A332760, there is no canonical definition to state claims against.
-/

/-! ## A332760.P492470930711012751

`A220527(A269948(n))+A079520(n)`
-/

namespace A332760.P492470930711012751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220527 (A269948 n).toNat + A079520 n

end

end A332760.P492470930711012751

/-!
# A332761: Exponents m such that the number of nonnegative k <= n, possessing the property that n + n*k - k is a square, is equal to 2^m.

The programs for A332761, there is no canonical definition to state claims against.
-/

/-! ## A332761.P7989299265279009047

`A072273((2*n)%(n+2)+1)`
-/

namespace A332761.P7989299265279009047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072273 (2 * n % (n + 2) + 1)

end

end A332761.P7989299265279009047

/-! ## A332761.P3790510627751858327

`A072273(n-1)+a(C(n, n²))` with `a(0)=0, a(1)=1`
-/

namespace A332761.P3790510627751858327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A072273 (n - 1) + a (Nat.choose n (n ^ 2))

end

end A332761.P3790510627751858327

/-! ## A332761.P17568564816934460365

`and(A072273(n-1), A267437(a(n-2)+2))` with `a(0)=0, a(1)=1`
-/

namespace A332761.P17568564816934460365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  Int.land (A072273 (n - 1)) (A267437 (a (n - 2) + 2).toNat)

end

end A332761.P17568564816934460365

/-! ## A332761.P8498164390554388063

`A072273(n-1)+A104763(a(n-1)+1)-1` with `a(0)=0, a(1)=1`
-/

namespace A332761.P8498164390554388063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A072273 (n - 1) + (A104763 (a (n - 1) + 1).toNat - 1)

end

end A332761.P8498164390554388063

/-!
# A332762: Square array T(n,k), n >= 0, k >= 2, read by antidiagonals, where T(n,k) is the number of permutations of {k 1's, k 2's, ..., k n's} with the property that j's are equally spaced for j=1..n and the interval of j+1 is less than or equal to the interval of j for j=1..n-1.

The programs for A332762, there is no canonical definition to state claims against.
-/

/-! ## A332762.P12817090245804999148

`and(37, A084618(A120400(n)))`
-/

namespace A332762.P12817090245804999148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 37 (A084618 (A120400 n).toNat)

end

end A332762.P12817090245804999148

/-! ## A332762.P867805383430705960

`A336096(C(n, A071055(n)))`
-/

namespace A332762.P867805383430705960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336096 (Nat.choose n (A071055 n).toNat)

end

end A332762.P867805383430705960

/-! ## A332762.P10160150211503155969

`gcd(A028385(n)-1, A162415(n+1))`
-/

namespace A332762.P10160150211503155969
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A028385 n - 1) (A162415 (n + 1))

end

end A332762.P10160150211503155969

/-!
# A332763: Numbers k such that 6*17^k + 1 is prime.

The programs for A332763, there is no canonical definition to state claims against.
-/

/-! ## A332763.P11569310047686400248

`A253053(A385587(n+1))%A006368(A000079(n))`
-/

namespace A332763.P11569310047686400248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A253053 (A385587 (n + 1)).toNat) (A006368 (A000079 n).toNat)

end

end A332763.P11569310047686400248

/-!
# A332764: 7-smooth numbers of the form (ab+1)*(ac+1), a > b > c > 0.

The programs for A332764, there is no canonical definition to state claims against.
-/

/-! ## A332764.P15070408722152304405

`∪[A320884(n+1), A320885(n+1)]`
-/

namespace A332764.P15070408722152304405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320884 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320885 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A332764.P15070408722152304405

/-! ## A332764.P15123973672729351479

`∩[A002473(n+1), A180045(n+1)]`
-/

namespace A332764.P15123973672729351479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180045 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332764.P15123973672729351479

/-! ## A332764.P991847635154188661

`record[A071785(A180045(n+1))]`
-/

namespace A332764.P991847635154188661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071785 (A180045 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332764.P991847635154188661

/-! ## A332764.P17799013857554303310

`filter[A180045(n+1), A086299(#)]`
-/

namespace A332764.P17799013857554303310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A086299 (f1 j).toNat = 1) n)

end

end A332764.P17799013857554303310

/-! ## A332764.P11274418947365564782

`record[A262401(A180045(n+1))%A044305(n+1)]`
-/

namespace A332764.P11274418947365564782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A262401 (A180045 (n + 1)).toNat) (A044305 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332764.P11274418947365564782

/-! ## A332764.P18019396081709485685

`record[A262401(A180045(n+1))]%A320884(n+1)`
-/

namespace A332764.P18019396081709485685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262401 (A180045 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A320884 (n + 1))

end

end A332764.P18019396081709485685

/-!
# A332765: Consider all permutations p_i of the first n primes; a(n) is the minimum over p_i of the maximal product of two adjacent primes in the permutation.

The programs for A332765, there is no canonical definition to state claims against.
-/

/-! ## A332765.P911659409252335097

`A338905(A290743(n+2))`
-/

namespace A332765.P911659409252335097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338905 (A290743 (n + 2)).toNat

end

end A332765.P911659409252335097

/-! ## A332765.P7512701996252289116

`A274608(∑[n+1]+2)`
-/

namespace A332765.P7512701996252289116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274608 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A332765.P7512701996252289116

/-!
# A332766: Numbers k for which there exists a group of order k that cannot be generated by A051903(k) elements.

The programs for A332766, there is no canonical definition to state claims against.
-/

/-! ## A332766.P7795011886771282328

`eq[A059829(2*(n+1)), A059829(n+1)]+1`
-/

namespace A332766.P7795011886771282328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059829 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059829 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A332766.P7795011886771282328

/-! ## A332766.P7681178599842127881

`∩[A051234(n+1), A230766(n+1)]`
-/

namespace A332766.P7681178599842127881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051234 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230766 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332766.P7681178599842127881

/-! ## A332766.P540053072629636343

`eq[A194525(n+1), A258383(n+1)]`
-/

namespace A332766.P540053072629636343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194525 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258383 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A332766.P540053072629636343

/-!
# A332768: a(n) is the greatest prime factor of A180045(n).

The programs for A332768, there is no canonical definition to state claims against.
-/

/-! ## A332768.P12642975235617197045

`A006530(A180045(n+1))`
-/

namespace A332768.P12642975235617197045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A180045 (n + 1)).toNat

end

end A332768.P12642975235617197045

/-! ## A332768.P1677841684895893895

`A034699(∏{p}[A180045(n+1), #])`
-/

namespace A332768.P1677841684895893895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A332768.P1677841684895893895

/-! ## A332768.P18033622465765882014

`A025492(∏{p}[A180045(1+n), #])`
-/

namespace A332768.P18033622465765882014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180045 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025492 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A332768.P18033622465765882014

/-! ## A332768.P878149151271156584

`A111089(2*A180045(n+1))`
-/

namespace A332768.P878149151271156584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111089 (2 * A180045 (n + 1)).toNat

end

end A332768.P878149151271156584

/-! ## A332768.P14269704608376467253

`A299766(2*A180045(n+1))`
-/

namespace A332768.P14269704608376467253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299766 (2 * A180045 (n + 1)).toNat

end

end A332768.P14269704608376467253

/-!
# A332769: Permutation of the positive integers: a(n) = A258996(A054429(n)) = A054429(A258996(n)).

The programs for A332769, the canonical program `A332769.P9976973925860660972` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332769 has offset 1).

The definition of A332769 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A054429, A258996, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A332769.P9976973925860660972

`A258996(A054429(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A332769

/-- `A258996(A054429(n+1))` -/
def P9976973925860660972.Spec : Prop :=
  ∀ n, P9976973925860660972.a n = A332769 (n + 1)

theorem P9976973925860660972.correct : P9976973925860660972.Spec := by
  intro n
  simp only [A332769, Nat.add_sub_cancel]

end A332769

/-! ## A332769.P6932546899070080070

`A054429(A258996(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A332769.P6932546899070080070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054429 (A258996 (n + 1)).toNat

end

end A332769.P6932546899070080070

namespace A332769

/-- `A054429(A258996(n+1))` -/
def P6932546899070080070.Spec : Prop :=
  ∀ n, P6932546899070080070.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P18186361640812638408

`A284447(A065190(n+1))`
-/

namespace A332769.P18186361640812638408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284447 (A065190 (n + 1)).toNat

end

end A332769.P18186361640812638408

namespace A332769

/-- `A284447(A065190(n+1))` -/
def P18186361640812638408.Spec : Prop :=
  ∀ n, P18186361640812638408.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P15915528186214345250

`A258996(2*(n+1))/2`
-/

namespace A332769.P15915528186214345250
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258996 (2 * (n + 1)) : ℚ) / 2

end

end A332769.P15915528186214345250

namespace A332769

/-- `A258996(2*(n+1))/2` -/
def P15915528186214345250.Spec : Prop :=
  ∀ n, P15915528186214345250.a n = (A332769 (n + 1) : ℚ)

end A332769

/-! ## A332769.P16402310088424160503

`A284447(A014681(n)+1)`
-/

namespace A332769.P16402310088424160503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284447 (A014681 n + 1).toNat

end

end A332769.P16402310088424160503

namespace A332769

/-- `A284447(A014681(n)+1)` -/
def P16402310088424160503.Spec : Prop :=
  ∀ n, P16402310088424160503.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P3576213376303828657

`A154437(A231550(n+1))`
-/

namespace A332769.P3576213376303828657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154437 (A231550 (n + 1)).toNat

end

end A332769.P3576213376303828657

namespace A332769

/-- `A154437(A231550(n+1))` -/
def P3576213376303828657.Spec : Prop :=
  ∀ n, P3576213376303828657.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P8406420913602360334

`A284447(n+1)+A062157(n)`
-/

namespace A332769.P8406420913602360334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284447 (n + 1) + A062157 n

end

end A332769.P8406420913602360334

namespace A332769

/-- `A284447(n+1)+A062157(n)` -/
def P8406420913602360334.Spec : Prop :=
  ∀ n, P8406420913602360334.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P15446877893887330841

`xor(A057427(n), A284447(n+1))`
-/

namespace A332769.P15446877893887330841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A057427 n) (A284447 (n + 1))

end

end A332769.P15446877893887330841

namespace A332769

/-- `xor(A057427(n), A284447(n+1))` -/
def P15446877893887330841.Spec : Prop :=
  ∀ n, P15446877893887330841.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P31078039000399633

`A284447(2*A054429(n+1))/2`
-/

namespace A332769.P31078039000399633
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A284447 (2 * A054429 (n + 1)).toNat : ℚ) / 2

end

end A332769.P31078039000399633

namespace A332769

/-- `A284447(2*A054429(n+1))/2` -/
def P31078039000399633.Spec : Prop :=
  ∀ n, P31078039000399633.a n = (A332769 (n + 1) : ℚ)

end A332769

/-! ## A332769.P2921129746590156140

`A231551(A284460(2*(n+1))/2)`
-/

namespace A332769.P2921129746590156140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231551 (SequenceMachineLib.roundAway ((A284460 (2 * (n + 1)) : ℚ) / 2)).toNat

end

end A332769.P2921129746590156140

namespace A332769

/-- `A231551(A284460(2*(n+1))/2)` -/
def P2921129746590156140.Spec : Prop :=
  ∀ n, P2921129746590156140.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P5371093406480163364

`xor(A092323(n+1), A258996(n+1))`
-/

namespace A332769.P5371093406480163364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A092323 (n + 1)) (A258996 (n + 1))

end

end A332769.P5371093406480163364

namespace A332769

/-- `xor(A092323(n+1), A258996(n+1))` -/
def P5371093406480163364.Spec : Prop :=
  ∀ n, P5371093406480163364.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P2306604489456353259

`xor(n-A053645(n+1), A258996(n+1))`
-/

namespace A332769.P2306604489456353259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((n : ℤ) - A053645 (n + 1)) (A258996 (n + 1))

end

end A332769.P2306604489456353259

namespace A332769

/-- `xor(n-A053645(n+1), A258996(n+1))` -/
def P2306604489456353259.Spec : Prop :=
  ∀ n, P2306604489456353259.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P17149177906666574650

`A065190(A258996(A092569(n+1)))`
-/

namespace A332769.P17149177906666574650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065190 (A258996 (A092569 (n + 1)).toNat).toNat

end

end A332769.P17149177906666574650

namespace A332769

/-- `A065190(A258996(A092569(n+1)))` -/
def P17149177906666574650.Spec : Prop :=
  ∀ n, P17149177906666574650.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P11176271776535801836

`A092569(A054429(A284447(n+1)))`
-/

namespace A332769.P11176271776535801836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092569 (A054429 (A284447 (n + 1)).toNat).toNat

end

end A332769.P11176271776535801836

namespace A332769

/-- `A092569(A054429(A284447(n+1)))` -/
def P11176271776535801836.Spec : Prop :=
  ∀ n, P11176271776535801836.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P1490467153003409491

`A117120(A258996(A063946(n+1)))`
-/

namespace A332769.P1490467153003409491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117120 (A258996 (A063946 (n + 1)).toNat).toNat

end

end A332769.P1490467153003409491

namespace A332769

/-- `A117120(A258996(A063946(n+1)))` -/
def P1490467153003409491.Spec : Prop :=
  ∀ n, P1490467153003409491.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P15575745849322167276

`A258746(A258996(A165199(n+1)))`
-/

namespace A332769.P15575745849322167276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258746 (A258996 (A165199 (n + 1)).toNat).toNat

end

end A332769.P15575745849322167276

namespace A332769

/-- `A258746(A258996(A165199(n+1)))` -/
def P15575745849322167276.Spec : Prop :=
  ∀ n, P15575745849322167276.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P6309481814397090592

`A154437(n+1)+A284459(n+1)-A258996(n+1)`
-/

namespace A332769.P6309481814397090592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154437 (n + 1) + (A284459 (n + 1) - A258996 (n + 1))

end

end A332769.P6309481814397090592

namespace A332769

/-- `A154437(n+1)+A284459(n+1)-A258996(n+1)` -/
def P6309481814397090592.Spec : Prop :=
  ∀ n, P6309481814397090592.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P10635362189062325588

`A059893(A258746(A054429(A059893(n+1))))`
-/

namespace A332769.P10635362189062325588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059893 (A258746 (A054429 (A059893 (n + 1)).toNat).toNat).toNat

end

end A332769.P10635362189062325588

namespace A332769

/-- `A059893(A258746(A054429(A059893(n+1))))` -/
def P10635362189062325588.Spec : Prop :=
  ∀ n, P10635362189062325588.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P9008876339974447227

`A231551(A154438(n+1))`
-/

namespace A332769.P9008876339974447227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231551 (A154438 (n + 1)).toNat

end

end A332769.P9008876339974447227

namespace A332769

/-- `A231551(A154438(n+1))` -/
def P9008876339974447227.Spec : Prop :=
  ∀ n, P9008876339974447227.a n = A332769 (n + 1)

end A332769

/-! ## A332769.P10081344118959904749

`A284459(A153153(n+1))`
-/

namespace A332769.P10081344118959904749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284459 (A153153 (n + 1)).toNat

end

end A332769.P10081344118959904749

namespace A332769

/-- `A284459(A153153(n+1))` -/
def P10081344118959904749.Spec : Prop :=
  ∀ n, P10081344118959904749.a n = A332769 (n + 1)

end A332769

/-!
# A332770: a(n) is the number of ways to write A180045(n) as (x*y+1)*(x*z+1) with x > y > z > 1.

The programs for A332770, there is no canonical definition to state claims against.
-/

/-! ## A332770.P2628917062690710549

`A025142(gcd(A236679(n+5), A362142(2*n+1)))`
-/

namespace A332770.P2628917062690710549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025142 (Int.gcd (A236679 (n + 5)) (A362142 (2 * n + 1)))

end

end A332770.P2628917062690710549

/-! ## A332770.P10760087937703310784

`A256067(and(A101048(2*(n+1)), A118514(2*n+5)))`
-/

namespace A332770.P10760087937703310784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256067 (Int.land (A101048 (2 * (n + 1))) (A118514 (2 * n + 5))).toNat

end

end A332770.P10760087937703310784

/-! ## A332770.P4659861001079856060

`gcd(A135010(A055922(n)), A279071(3*n+5))`
-/

namespace A332770.P4659861001079856060
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A135010 (A055922 n).toNat) (A279071 (3 * n + 5))

end

end A332770.P4659861001079856060

/-! ## A332770.P9122739110117926333

`A357181(A199530(n+1))`
-/

namespace A332770.P9122739110117926333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357181 (A199530 (n + 1)).toNat

end

end A332770.P9122739110117926333

/-! ## A332770.P1388359267473067522

`A022931(A385484(n+1))`
-/

namespace A332770.P1388359267473067522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022931 (A385484 (n + 1)).toNat

end

end A332770.P1388359267473067522

/-!
# A332771: Positions of the Dirichlet inverse of the Euler totient function expansion of the partial sums of the Möbius inverse of the Harmonic numbers in the set of the sorted tuples that have upper and lower bounds -(k-1) and +(k-1).

The programs for A332771, there is no canonical definition to state claims against.
-/

/-! ## A332771.P3748040338003392031

`A300833(ceil((n+1)*∏{p}[n+1, #/(n+3)])*A005640(n))`
-/

namespace A332771.P3748040338003392031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300833 (⌈(n + 1 : ℚ) * (∏ p ∈ Nat.primeFactors (f1 n), (p : ℚ) / (n + 3 : ℚ))⌉ * A005640 n).toNat

end

end A332771.P3748040338003392031

/-!
# A332772: Numbers k > 0 such that 30k +- 7 is prime.

The programs for A332772, there is no canonical definition to state claims against.
-/

/-! ## A332772.P8005329351254154385

`∩[A158573(n+1), A158791(n+1)+1]`
-/

namespace A332772.P8005329351254154385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158573 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158791 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332772.P8005329351254154385

/-!
# A332773: The number of permutations of {1,1,1,1,1,2,2,2,2,2,...,n,n,n,n,n} with the property that b(1) >= b(2) >= ... >= b(n), where five k's are skipped by b(k) for k=1..n.

The programs for A332773, there is no canonical definition to state claims against.
-/

/-! ## A332773.P11834461919011186301

`A332762(∑[n+4]+2)`
-/

namespace A332773.P11834461919011186301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332762 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A332773.P11834461919011186301

/-! ## A332773.P1970916981450589208

`A154448(A325557(n²))`
-/

namespace A332773.P1970916981450589208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154448 (A325557 (n ^ 2)).toNat

end

end A332773.P1970916981450589208

/-!
# A332774: Given n line segments, the k-th of which is drawn from (k,0) to (x_k,1) where {x_1,x_2,...,x_n} is a permutation of {1,2,...,n}, a(n) is the maximum number of distinct points at which line segments intersect.

The programs for A332774, there is no canonical definition to state claims against.
-/

/-! ## A332774.P14417865173107035609

`A122248(n)-A030300(A083686(n))`
-/

namespace A332774.P14417865173107035609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122248 n - A030300 (A083686 n).toNat

end

end A332774.P14417865173107035609

/-! ## A332774.P10812265864711372960

`A122248(n)-A244413(A008414(n))`
-/

namespace A332774.P10812265864711372960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122248 n - A244413 (A008414 n).toNat

end

end A332774.P10812265864711372960

/-! ## A332774.P2898583630724992099

`∑[abs(1-n)]+A001221(A105849(n))-1`
-/

namespace A332774.P2898583630724992099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (A001221 (A105849 n).toNat - 1)

end

end A332774.P2898583630724992099

/-! ## A332774.P16747836616762098197

`floor((A365306(n+1)+A320628(n+1))/3)`
-/

namespace A332774.P16747836616762098197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A365306 (n + 1) + A320628 (n + 1) : ℚ) / 3⌋

end

end A332774.P16747836616762098197

/-! ## A332774.P12488320578550464319

`A161680(n)+A001221(A055580(n))`
-/

namespace A332774.P12488320578550464319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 n + A001221 (A055580 n).toNat

end

end A332774.P12488320578550464319

/-!
# A332775: a(n) = n + sopf(n) - omega(n).

The programs for A332775, the canonical program `A332775.P17459528584474244674` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332775 has offset 1).

The definition of A332775 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+1+A008472(n+1)-A001221(n+1)` (program `A332775.P17459528584474244674`, by `A332775.P17459528584474244674.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332775.P9237626693656516043

`n+1+A055631(n+1)`
-/

namespace A332775.P9237626693656516043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A055631 (n + 1)

end

end A332775.P9237626693656516043

namespace A332775

/-- `n+1+A055631(n+1)` -/
def P9237626693656516043.Spec : Prop :=
  ∀ n, P9237626693656516043.a n = A332775 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9237626693656516043.correct : P9237626693656516043.Spec := by
  sequence_tactic Tactics.unfold_references [A332775] [A332775.P9237626693656516043.a, A332775.P17459528584474244674.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A055631, A055631.P8885936990558110793.a] {features := []}

end A332775

/-! ## A332775.P17459528584474244674

`n+1+A008472(n+1)-A001221(n+1)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A332775

/-- `n+1+A008472(n+1)-A001221(n+1)` -/
def P17459528584474244674.Spec : Prop :=
  ∀ n, P17459528584474244674.a n = A332775 (n + 1)

theorem P17459528584474244674.correct : P17459528584474244674.Spec := by
  intro n
  simp only [A332775, Nat.add_sub_cancel]

end A332775

/-! ## A332775.P6163190256860700322

`n+1+∑{p}[n+1, #-1]`
-/

namespace A332775.P6163190256860700322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + ∑ p ∈ Nat.primeFactors (f1 n), ((p : ℤ) - 1)

end

end A332775.P6163190256860700322

namespace A332775

/-- `n+1+∑{p}[n+1, #-1]` -/
def P6163190256860700322.Spec : Prop :=
  ∀ n, P6163190256860700322.a n = A332775 (n + 1)

end A332775

/-! ## A332775.P1439915704854858941

`xor(1, ∑{p}[n+1, xor(1, #)])+n`
-/

namespace A332775.P1439915704854858941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ p ∈ Nat.primeFactors (f1 n), Nat.xor 1 p) + n

end

end A332775.P1439915704854858941

namespace A332775

/-- `xor(1, ∑{p}[n+1, xor(1, #)])+n` -/
def P1439915704854858941.Spec : Prop :=
  ∀ n, (P1439915704854858941.a n : ℤ) = A332775 (n + 1)

end A332775

/-! ## A332775.P2299800004508639041

`∑{p}[n+1, n%#]+n+1`
-/

namespace A332775.P2299800004508639041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), n % p + (n + 1)

end

end A332775.P2299800004508639041

namespace A332775

/-- `∑{p}[n+1, n%#]+n+1` -/
def P2299800004508639041.Spec : Prop :=
  ∀ n, (P2299800004508639041.a n : ℤ) = A332775 (n + 1)

end A332775

/-! ## A332775.P4895309101974070752

`∑{p}[xor(n, -1), #-1]-xor(n, -1)`
-/

namespace A332775.P4895309101974070752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, ((p : ℤ) - 1) - Int.xor (n : ℤ) (-1)

end

end A332775.P4895309101974070752

namespace A332775

/-- `∑{p}[xor(n, -1), #-1]-xor(n, -1)` -/
def P4895309101974070752.Spec : Prop :=
  ∀ n, P4895309101974070752.a n = A332775 (n + 1)

end A332775

/-! ## A332775.P8846136587053804483

`∑{p}[n+1, A008683(#)]+∑{p}[n+1, #]+1+n`
-/

namespace A332775.P8846136587053804483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A008683 p + ((∑ p ∈ Nat.primeFactors (f2 n), p + 1 + n : ℕ) : ℤ)

end

end A332775.P8846136587053804483

namespace A332775

/-- `∑{p}[n+1, A008683(#)]+∑{p}[n+1, #]+1+n` -/
def P8846136587053804483.Spec : Prop :=
  ∀ n, P8846136587053804483.a n = A332775 (n + 1)

end A332775

/-! ## A332775.P3945676659744539873

`A075653(n+1)-A001221(n+1)`
-/

namespace A332775.P3945676659744539873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075653 (n + 1) - A001221 (n + 1)

end

end A332775.P3945676659744539873

namespace A332775

/-- `A075653(n+1)-A001221(n+1)` -/
def P3945676659744539873.Spec : Prop :=
  ∀ n, P3945676659744539873.a n = A332775 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3945676659744539873.correct : P3945676659744539873.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332775] [A332775.P3945676659744539873.a, A332775.P17459528584474244674.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A075653, A075653.P2659253384492111030.a]

end A332775

/-! ## A332775.P12686174993795904941

`A074372(n+1)-A001221(n+1)+n`
-/

namespace A332775.P12686174993795904941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074372 (n + 1) - A001221 (n + 1) + (n : ℤ)

end

end A332775.P12686174993795904941

namespace A332775

/-- `A074372(n+1)-A001221(n+1)+n` -/
def P12686174993795904941.Spec : Prop :=
  ∀ n, P12686174993795904941.a n = A332775 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12686174993795904941.correct : P12686174993795904941.Spec := by
  sequence_tactic Tactics.unfold_references [A332775] [A332775.P12686174993795904941.a, A332775.P17459528584474244674.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A074372, A074372.P4137528993984796168.a] {features := []}

end A332775

/-! ## A332775.P4803564752532275886

`A240086((n+1)²)+n+1`
-/

namespace A332775.P4803564752532275886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240086 ((n + 1) ^ 2) + (n + 1 : ℤ)

end

end A332775.P4803564752532275886

namespace A332775

/-- `A240086((n+1)²)+n+1` -/
def P4803564752532275886.Spec : Prop :=
  ∀ n, P4803564752532275886.a n = A332775 (n + 1)

end A332775

/-!
# A332776: a(n) = 1 + Sum_{k=1..n-1} binomial(n-1,k) * a(k) * a(n-k-1).

The programs for A332776, there is no canonical definition to state claims against.
-/

/-! ## A332776.P9202202597797467386

`A195120(A131178(n+1))`
-/

namespace A332776.P9202202597797467386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195120 (A131178 (n + 1)).toNat

end

end A332776.P9202202597797467386

/-!
# A332777: a(n) = k^2 mod p where p is the n-th prime and of the form 6k-1 or 6k+1.

The programs for A332777, the canonical program `A332777.P10868914460865967001` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332777 has offset 3).

The definition of A332777 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9998 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332777.P10868914460865967001

`round(p?[2*n+5]/6)²%A215848(n+1)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A332777

/-- `round(p?[2*n+5]/6)²%A215848(n+1)` -/
def P10868914460865967001.Spec : Prop :=
  ∀ n, P10868914460865967001.a n = A332777 (n + 3)

theorem P10868914460865967001.correct : P10868914460865967001.Spec := by
  intro n
  simp only [A332777, Nat.add_sub_cancel]

end A332777

/-! ## A332777.P13808097588377091046

`A024699(1+n)²%A215848(n+1)`
-/

namespace A332777.P13808097588377091046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A024699 (1 + n) ^ 2) (A215848 (n + 1))

end

end A332777.P13808097588377091046

namespace A332777

/-- `A024699(1+n)²%A215848(n+1)` -/
def P13808097588377091046.Spec : Prop :=
  ∀ n, P13808097588377091046.a n = A332777 (n + 3)

end A332777

/-! ## A332777.P1313011724399593993

`(A024700(n+1)*A081115(n+3))%A004139(n+1)`
-/

namespace A332777.P1313011724399593993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A024700 (n + 1) * A081115 (n + 3)) (A004139 (n + 1))

end

end A332777.P1313011724399593993

namespace A332777

/-- `(A024700(n+1)*A081115(n+3))%A004139(n+1)` -/
def P1313011724399593993.Spec : Prop :=
  ∀ n, P1313011724399593993.a n = A332777 (n + 3)

end A332777

/-! ## A332777.P2119298564460202816

`A084922(n+3)²%p?[A267872(n)]`
-/

namespace A332777.P2119298564460202816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267872 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A084922 (n + 3) ^ 2) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A332777.P2119298564460202816

namespace A332777

/-- `A084922(n+3)²%p?[A267872(n)]` -/
def P2119298564460202816.Spec : Prop :=
  ∀ n, P2119298564460202816.a n = A332777 (n + 3)

end A332777

/-! ## A332777.P17759837613053013342

`A062717(A181709(n+1))²%p?[A267872(n)]`
-/

namespace A332777.P17759837613053013342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267872 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062717 (A181709 (n + 1)).toNat ^ 2) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A332777.P17759837613053013342

namespace A332777

/-- `A062717(A181709(n+1))²%p?[A267872(n)]` -/
def P17759837613053013342.Spec : Prop :=
  ∀ n, P17759837613053013342.a n = A332777 (n + 3)

end A332777

/-! ## A332777.P9900705652060275725

`A143978(A005097(n+2))²%A000040(n+3)`
-/

namespace A332777.P9900705652060275725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A143978 (A005097 (n + 2)).toNat ^ 2) (A000040 (n + 3))

end

end A332777.P9900705652060275725

namespace A332777

/-- `A143978(A005097(n+2))²%A000040(n+3)` -/
def P9900705652060275725.Spec : Prop :=
  ∀ n, P9900705652060275725.a n = A332777 (n + 3)

end A332777

/-! ## A332777.P5982863566159234176

`A307018(A000040(n+3))%A000040(n+3)`
-/

namespace A332777.P5982863566159234176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A307018 (A000040 (n + 3)).toNat) (A000040 (n + 3))

end

end A332777.P5982863566159234176

namespace A332777

/-- `A307018(A000040(n+3))%A000040(n+3)` -/
def P5982863566159234176.Spec : Prop :=
  ∀ n, P5982863566159234176.a n = A332777 (n + 3)

end A332777

/-! ## A332777.P1064300452075984043

`A056827(A045344(n+2))²%p?[A091685(n)]`
-/

namespace A332777.P1064300452075984043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091685 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056827 (A045344 (n + 2)).toNat ^ 2) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A332777.P1064300452075984043

namespace A332777

/-- `A056827(A045344(n+2))²%p?[A091685(n)]` -/
def P1064300452075984043.Spec : Prop :=
  ∀ n, P1064300452075984043.a n = A332777 (n + 3)

end A332777

/-!
# A332779: Number of simple labeled graphs on n nodes with at most one nontrivial acyclic component.

The programs for A332779, there is no canonical definition to state claims against.
-/

/-! ## A332779.P8290141787438155973

`A000174(or(2, A175900(n)))`
-/

namespace A332779.P8290141787438155973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000174 (Int.lor 2 (A175900 n)).toNat

end

end A332779.P8290141787438155973

/-!
# A332780: a(n) = (a(n-1) XOR a(n-3)) + 1, a(0) = a(1) = a(2) = 0.

The programs for A332780, the canonical program `A332780.P11770360183713831210` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332780 has offset 0).

The definition of A332780 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332780.P11770360183713831210

`xor(a(n-1), a(n-3))+1` with `a(0)=0, a(1)=0, a(2)=0`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332780

/-- `xor(a(n-1), a(n-3))+1` -/
def P11770360183713831210.Spec : Prop :=
  ∀ n, (P11770360183713831210.a n : ℤ) = A332780 n

theorem P11770360183713831210.correct : P11770360183713831210.Spec := by
  intro n
  simp only [A332780]

end A332780

/-!
# A332781: a(n) = (a(n-1) XOR a(n-4)) + 1, a(0) = a(1) = a(2) = a(3) = 0.

The programs for A332781, the canonical program `A332781.P5639024451482953447` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332781 has offset 0).

The definition of A332781 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332781.P5639024451482953447

`xor(a(n-1), a(n-4))+1` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332781

/-- `xor(a(n-1), a(n-4))+1` -/
def P5639024451482953447.Spec : Prop :=
  ∀ n, (P5639024451482953447.a n : ℤ) = A332781 n

theorem P5639024451482953447.correct : P5639024451482953447.Spec := by
  intro n
  simp only [A332781]

end A332781

/-!
# A332782: a(n) = (a(n-1) XOR a(n-5)) + 1, a(0) = a(1) = a(2) = a(3) = a(4) = 0.

The programs for A332782, the canonical program `A332782.P15949199650055066195` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332782 has offset 0).

The definition of A332782 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332782.P15949199650055066195

`xor(a(n-1), a(n-5))+1` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=1`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332782

/-- `xor(a(n-1), a(n-5))+1` -/
def P15949199650055066195.Spec : Prop :=
  ∀ n, (P15949199650055066195.a n : ℤ) = A332782 n

theorem P15949199650055066195.correct : P15949199650055066195.Spec := by
  intro n
  simp only [A332782]

end A332782

/-!
# A332783: The number of permutations of {(n+1) 1's, (n+1) 2's, ..., (n+1) n's} with the property that k's are equally spaced for k=1..n and the interval of k+1 is less than or equal to the interval of k for k=1..n-1.

The programs for A332783, there is no canonical definition to state claims against.
-/

/-! ## A332783.P11352954716276334931

`A332762(2*(n+1)²)`
-/

namespace A332783.P11352954716276334931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332762 (2 * (n + 1) ^ 2)

end

end A332783.P11352954716276334931

/-!
# A332784: The number of permutations of {n 1's, n 2's,...,n n's} with the property that b(1) >= b(2) >= ... >= b(n), where n k's are skipped by b(k) for k=1..n.

The programs for A332784, there is no canonical definition to state claims against.
-/

/-! ## A332784.P14792522954006852096

`A332783(n+2)+(n+1)!`
-/

namespace A332784.P14792522954006852096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332783 (n + 2) + (Nat.factorial (n + 1) : ℤ)

end

end A332784.P14792522954006852096

/-! ## A332784.P16745707011029496859

`A332783(n+2)+record[A084938(n)]`
-/

namespace A332784.P16745707011029496859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084938 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332783 (n + 2) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332784.P16745707011029496859

/-! ## A332784.P13062192410484295251

`A332783(n+2)+A000142(n+1)`
-/

namespace A332784.P13062192410484295251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332783 (n + 2) + A000142 (n + 1)

end

end A332784.P13062192410484295251

/-!
# A332785: Nonsquarefree numbers that are not squareful.

The programs for A332785, the canonical program `A332785.P15938896357927830426` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332785 has offset 1).

The definition of A332785 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7574 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332785.P9878751466493876780

`sqrt(A389947(n+1))`
-/

namespace A332785.P9878751466493876780
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A389947 (n + 1) : ℝ)

end

end A332785.P9878751466493876780

namespace A332785

/-- `sqrt(A389947(n+1))` -/
def P9878751466493876780.Spec : Prop :=
  ∀ n, P9878751466493876780.a n = (A332785 (n + 1) : ℝ)

end A332785

/-! ## A332785.P9663939679656701918

`root(A392564(n+1), 3)`
-/

namespace A332785.P9663939679656701918
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A392564 (n + 1) : ℝ) ^ (1 / (3 : ℝ))

end

end A332785.P9663939679656701918

namespace A332785

/-- `root(A392564(n+1), 3)` -/
def P9663939679656701918.Spec : Prop :=
  ∀ n, P9663939679656701918.a n = (A332785 (n + 1) : ℝ)

end A332785

/-! ## A332785.P8861716889264888617

`A392564(1+n)^(1/3)`
-/

namespace A332785.P8861716889264888617
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A392564 (1 + n) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A332785.P8861716889264888617

namespace A332785

/-- `A392564(1+n)^(1/3)` -/
def P8861716889264888617.Spec : Prop :=
  ∀ n, P8861716889264888617.a n = (A332785 (n + 1) : ℝ)

end A332785

/-! ## A332785.P17242396583789592805

`lt[0, A389905(1+n)]+1`
-/

namespace A332785.P17242396583789592805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389905 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A332785.P17242396583789592805

namespace A332785

/-- `lt[0, A389905(1+n)]+1` -/
def P17242396583789592805.Spec : Prop :=
  ∀ n, (P17242396583789592805.a n : ℤ) = A332785 (n + 1)

end A332785

/-! ## A332785.P3218882317728406962

`filter[root(n+1, 2)², A389905(#)]`
-/

namespace A332785.P3218882317728406962
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℝ) ^ (1 / (2 : ℝ))) ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A389905 (SequenceMachineLib.roundAway (f1 j)).toNat = 1) n)

end

end A332785.P3218882317728406962

namespace A332785

/-- `filter[root(n+1, 2)², A389905(#)]` -/
def P3218882317728406962.Spec : Prop :=
  ∀ n, P3218882317728406962.a n = (A332785 (n + 1) : ℝ)

end A332785

/-! ## A332785.P10936710916134954490

`A392564(n+1)/A389947(n+1)`
-/

namespace A332785.P10936710916134954490
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A392564 (n + 1) : ℚ) / (A389947 (n + 1) : ℚ)

end

end A332785.P10936710916134954490

namespace A332785

/-- `A392564(n+1)/A389947(n+1)` -/
def P10936710916134954490.Spec : Prop :=
  ∀ n, P10936710916134954490.a n = (A332785 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P10936710916134954490.correct : P10936710916134954490.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A332785] [A332785.P10936710916134954490.a, A332785.P15938896357927830426.f1, A332785.P15938896357927830426.f2, A332785.P15938896357927830426.a] [A326186, A326186.P460460233906349811.a, A389947, A389947.P487126535237801923.a, A392564, A392564.P9319350472348829098.a, A057521, A057521.P7284310941140114823.a, A003557, A003557.P6364735403900941810.a, A064549, A064549.P18019400484953624932.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A332785

/-! ## A332785.P11041536686096599947

`∪[A364702(n+1), A364996(n+1)]`
-/

namespace A332785.P11041536686096599947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364702 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364996 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A332785.P11041536686096599947

namespace A332785

/-- `∪[A364702(n+1), A364996(n+1)]` -/
def P11041536686096599947.Spec : Prop :=
  ∀ n, (P11041536686096599947.a n : ℤ) = A332785 (n + 1)

end A332785

/-! ## A332785.P16801580713516286646

`∪[A345381(n+1), A390949(n+1)]`
-/

namespace A332785.P16801580713516286646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345381 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390949 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A332785.P16801580713516286646

namespace A332785

/-- `∪[A345381(n+1), A390949(n+1)]` -/
def P16801580713516286646.Spec : Prop :=
  ∀ n, (P16801580713516286646.a n : ℤ) = A332785 (n + 1)

end A332785

/-! ## A332785.P13279223985414928549

`∩[A303946(n+1), A390055(n+1)]`
-/

namespace A332785.P13279223985414928549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390055 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332785.P13279223985414928549

namespace A332785

/-- `∩[A303946(n+1), A390055(n+1)]` -/
def P13279223985414928549.Spec : Prop :=
  ∀ n, (P13279223985414928549.a n : ℤ) = A332785 (n + 1)

end A332785

/-! ## A332785.P15938896357927830426

`lt[gcd(n, A326186(n+1)), n]+1`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A332785

/-- `lt[gcd(n, A326186(n+1)), n]+1` -/
def P15938896357927830426.Spec : Prop :=
  ∀ n, (P15938896357927830426.a n : ℤ) = A332785 (n + 1)

theorem P15938896357927830426.correct : P15938896357927830426.Spec := by
  intro n
  simp only [A332785, Nat.add_sub_cancel]

end A332785

/-! ## A332785.P17358367019392498488

`lt[1, A055231(n+1)%(n+1)]+1`
-/

namespace A332785.P17358367019392498488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055231 (n + 1)) (n + 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A332785.P17358367019392498488

namespace A332785

/-- `lt[1, A055231(n+1)%(n+1)]+1` -/
def P17358367019392498488.Spec : Prop :=
  ∀ n, (P17358367019392498488.a n : ℤ) = A332785 (n + 1)

end A332785

/-! ## A332785.P12460994945718462529

`comp[A393924(n+1)-1]+1`
-/

namespace A332785.P12460994945718462529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393924 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A332785.P12460994945718462529

namespace A332785

/-- `comp[A393924(n+1)-1]+1` -/
def P12460994945718462529.Spec : Prop :=
  ∀ n, (P12460994945718462529.a n : ℤ) = A332785 (n + 1)

end A332785

/-! ## A332785.P5759758905850973032

`filter[A052485(n+1), A087049(#)]`
-/

namespace A332785.P5759758905850973032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A332785.P5759758905850973032

namespace A332785

/-- `filter[A052485(n+1), A087049(#)]` -/
def P5759758905850973032.Spec : Prop :=
  ∀ n, P5759758905850973032.a n = A332785 (n + 1)

end A332785

/-! ## A332785.P9401353051076248059

`∩[A013929(n+1), A052485(n+1)]`
-/

namespace A332785.P9401353051076248059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332785.P9401353051076248059

namespace A332785

/-- `∩[A013929(n+1), A052485(n+1)]` -/
def P9401353051076248059.Spec : Prop :=
  ∀ n, (P9401353051076248059.a n : ℤ) = A332785 (n + 1)

end A332785

/-! ## A332785.P10246640604897277038

`∩[A051144(n+1), A052485(n+1)]`
-/

namespace A332785.P10246640604897277038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332785.P10246640604897277038

namespace A332785

/-- `∩[A051144(n+1), A052485(n+1)]` -/
def P10246640604897277038.Spec : Prop :=
  ∀ n, (P10246640604897277038.a n : ℤ) = A332785 (n + 1)

end A332785

/-! ## A332785.P1555952351099436532

`∩[A052485(n+1), A059404(n+1)]`
-/

namespace A332785.P1555952351099436532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059404 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332785.P1555952351099436532

namespace A332785

/-- `∩[A052485(n+1), A059404(n+1)]` -/
def P1555952351099436532.Spec : Prop :=
  ∀ n, (P1555952351099436532.a n : ℤ) = A332785 (n + 1)

end A332785

/-! ## A332785.P13009040244118748490

`∩[A052485(n+1), A080756(n+1)]`
-/

namespace A332785.P13009040244118748490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080756 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332785.P13009040244118748490

namespace A332785

/-- `∩[A052485(n+1), A080756(n+1)]` -/
def P13009040244118748490.Spec : Prop :=
  ∀ n, (P13009040244118748490.a n : ℤ) = A332785 (n + 1)

end A332785

/-! ## A332785.P8456355756602795134

`∩[A052485(n+1), A126706(n+1)]`
-/

namespace A332785.P8456355756602795134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332785.P8456355756602795134

namespace A332785

/-- `∩[A052485(n+1), A126706(n+1)]` -/
def P8456355756602795134.Spec : Prop :=
  ∀ n, (P8456355756602795134.a n : ℤ) = A332785 (n + 1)

end A332785

/-! ## A332785.P6606993956290028033

`∩[A052485(n+1), A162966(n+1)]`
-/

namespace A332785.P6606993956290028033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332785.P6606993956290028033

namespace A332785

/-- `∩[A052485(n+1), A162966(n+1)]` -/
def P6606993956290028033.Spec : Prop :=
  ∀ n, (P6606993956290028033.a n : ℤ) = A332785 (n + 1)

end A332785

/-! ## A332785.P16489307880808217843

`∩[A052485(n+1), A303946(n+1)]`
-/

namespace A332785.P16489307880808217843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332785.P16489307880808217843

namespace A332785

/-- `∩[A052485(n+1), A303946(n+1)]` -/
def P16489307880808217843.Spec : Prop :=
  ∀ n, (P16489307880808217843.a n : ℤ) = A332785 (n + 1)

end A332785

/-!
# A332786: a(n) = numerator(-1/n + Sum_{k=1..n} 2^(k-1)/k).

The programs for A332786, there is no canonical definition to state claims against.
-/

/-! ## A332786.P4908133345189836394

`A178334(n)*A212045(A179865(n+1)+n)`
-/

namespace A332786.P4908133345189836394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n * A212045 (A179865 (n + 1) + (n : ℤ)).toNat

end

end A332786.P4908133345189836394

/-!
# A332787: Negative-pan primes (see Comments).

The programs for A332787, there is no canonical definition to state claims against.
-/

/-! ## A332787.P18371464132848270652

`record[-A332341(1+n)]`
-/

namespace A332787.P18371464132848270652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A332341 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332787.P18371464132848270652

/-! ## A332787.P12300508623160718680

`p?[-A332341(n+1)]`
-/

namespace A332787.P12300508623160718680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A332341 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A332787.P12300508623160718680

/-! ## A332787.P11397801802437293733

`A216455(A333364(n+1))`
-/

namespace A332787.P11397801802437293733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216455 (A333364 (n + 1)).toNat

end

end A332787.P11397801802437293733

/-! ## A332787.P15622860559030507253

`A000720(A328878(A333364(n+1)²))`
-/

namespace A332787.P15622860559030507253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A328878 (A333364 (n + 1) ^ 2).toNat).toNat

end

end A332787.P15622860559030507253

/-! ## A332787.P2549889752010768278

`∩[A129989(n+1), A233393(n+1)]`
-/

namespace A332787.P2549889752010768278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332787.P2549889752010768278

/-!
# A332788: Positive-pan primes (see Comments).

The programs for A332788, there is no canonical definition to state claims against.
-/

/-! ## A332788.P5405371812225047792

`p?[A332341(n+1)]`
-/

namespace A332788.P5405371812225047792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332341 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A332788.P5405371812225047792

/-!
# A332789: First differences of the iterated Beatty sequence A007069.

The programs for A332789, the canonical program `A332789.P17753521080806002246` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332789 has offset 1).

The definition of A332789 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332789.P12374599570985663524

`A189687(n+1)+Δ[floor((n+1)*sqrt(2))]`
-/

namespace A332789.P12374599570985663524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189687 (n + 1) + (f1 (n + 1) - f1 n)

end

end A332789.P12374599570985663524

namespace A332789

/-- `A189687(n+1)+Δ[floor((n+1)*sqrt(2))]` -/
def P12374599570985663524.Spec : Prop :=
  ∀ n, P12374599570985663524.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P16395888128841995904

`A159684(n)+3-runs[round((n+1)/sqrt(2))]`
-/

namespace A332789.P16395888128841995904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 1 : ℝ) / Real.sqrt (2 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159684 n + (3 - ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ))

end

end A332789.P16395888128841995904

namespace A332789

/-- `A159684(n)+3-runs[round((n+1)/sqrt(2))]` -/
def P16395888128841995904.Spec : Prop :=
  ∀ n, P16395888128841995904.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P8983794930443546528

`A279620(n+1)+char[floor((n+1)*sqrt(2)+n)]`
-/

namespace A332789.P8983794930443546528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.sqrt (2 : ℝ) + (n : ℝ)⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279620 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A332789.P8983794930443546528

namespace A332789

/-- `A279620(n+1)+char[floor((n+1)*sqrt(2)+n)]` -/
def P8983794930443546528.Spec : Prop :=
  ∀ n, P8983794930443546528.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P11669304628466530790

`A159684(n)+A279620(n+1)`
-/

namespace A332789.P11669304628466530790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159684 n + A279620 (n + 1)

end

end A332789.P11669304628466530790

namespace A332789

/-- `A159684(n)+A279620(n+1)` -/
def P11669304628466530790.Spec : Prop :=
  ∀ n, P11669304628466530790.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P18193548844239317067

`A097509(n+1)-A004641(n+1)`
-/

namespace A332789.P18193548844239317067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097509 (n + 1) - A004641 (n + 1)

end

end A332789.P18193548844239317067

namespace A332789

/-- `A097509(n+1)-A004641(n+1)` -/
def P18193548844239317067.Spec : Prop :=
  ∀ n, P18193548844239317067.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P17753521080806002246

`A276862(n+1)-A004641(n+1)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A332789

/-- `A276862(n+1)-A004641(n+1)` -/
def P17753521080806002246.Spec : Prop :=
  ∀ n, P17753521080806002246.a n = A332789 (n + 1)

theorem P17753521080806002246.correct : P17753521080806002246.Spec := by
  intro n
  simp only [A332789, Nat.add_sub_cancel]

end A332789

/-! ## A332789.P13963272259606729210

`A159684(n)+2-A004641(n+1)`
-/

namespace A332789.P13963272259606729210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159684 n + (2 - A004641 (n + 1))

end

end A332789.P13963272259606729210

namespace A332789

/-- `A159684(n)+2-A004641(n+1)` -/
def P13963272259606729210.Spec : Prop :=
  ∀ n, P13963272259606729210.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P4154700160859859395

`A159684(n)+3-A001030(n+1)`
-/

namespace A332789.P4154700160859859395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159684 n + (3 - A001030 (n + 1))

end

end A332789.P4154700160859859395

namespace A332789

/-- `A159684(n)+3-A001030(n+1)` -/
def P4154700160859859395.Spec : Prop :=
  ∀ n, P4154700160859859395.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P11245859064268627965

`A006337(n+1)+1-A004641(n+1)`
-/

namespace A332789.P11245859064268627965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006337 (n + 1) + (1 - A004641 (n + 1))

end

end A332789.P11245859064268627965

namespace A332789

/-- `A006337(n+1)+1-A004641(n+1)` -/
def P11245859064268627965.Spec : Prop :=
  ∀ n, P11245859064268627965.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P10150198423930948443

`A006337(n+1)+2-A001030(n+1)`
-/

namespace A332789.P10150198423930948443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006337 (n + 1) + (2 - A001030 (n + 1))

end

end A332789.P10150198423930948443

namespace A332789

/-- `A006337(n+1)+2-A001030(n+1)` -/
def P10150198423930948443.Spec : Prop :=
  ∀ n, P10150198423930948443.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P303760929336486047

`Δ[A007069(1+n)]`
-/

namespace A332789.P303760929336486047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007069 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332789.P303760929336486047

namespace A332789

/-- `Δ[A007069(1+n)]` -/
def P303760929336486047.Spec : Prop :=
  ∀ n, P303760929336486047.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P12504479682627186295

`2-Δ[A059648(n+1)]`
-/

namespace A332789.P12504479682627186295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059648 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f1 (n + 1) - f1 n)

end

end A332789.P12504479682627186295

namespace A332789

/-- `2-Δ[A059648(n+1)]` -/
def P12504479682627186295.Spec : Prop :=
  ∀ n, P12504479682627186295.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P498533050611631395

`2-Δ[A138330(n+1)]`
-/

namespace A332789.P498533050611631395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138330 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f1 (n + 1) - f1 n)

end

end A332789.P498533050611631395

namespace A332789

/-- `2-Δ[A138330(n+1)]` -/
def P498533050611631395.Spec : Prop :=
  ∀ n, P498533050611631395.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P12611167726852350981

`Δ[A001952(n+1)-A001953(n)]`
-/

namespace A332789.P12611167726852350981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001952 (n + 1) - A001953 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332789.P12611167726852350981

namespace A332789

/-- `Δ[A001952(n+1)-A001953(n)]` -/
def P12611167726852350981.Spec : Prop :=
  ∀ n, P12611167726852350981.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P1624988903470056695

`A007069(n+2)-A007069(n+1)`
-/

namespace A332789.P1624988903470056695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007069 (n + 2) - A007069 (n + 1)

end

end A332789.P1624988903470056695

namespace A332789

/-- `A007069(n+2)-A007069(n+1)` -/
def P1624988903470056695.Spec : Prop :=
  ∀ n, P1624988903470056695.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P428102422245343086

`Δ[A001952(n+1)]-A001030(n+1)`
-/

namespace A332789.P428102422245343086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001952 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A001030 (n + 1)

end

end A332789.P428102422245343086

namespace A332789

/-- `Δ[A001952(n+1)]-A001030(n+1)` -/
def P428102422245343086.Spec : Prop :=
  ∀ n, P428102422245343086.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P1020986409280621123

`A003151(n+2)-(A004641(n+1)+A003151(n+1))`
-/

namespace A332789.P1020986409280621123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003151 (n + 2) - (A004641 (n + 1) + A003151 (n + 1))

end

end A332789.P1020986409280621123

namespace A332789

/-- `A003151(n+2)-(A004641(n+1)+A003151(n+1))` -/
def P1020986409280621123.Spec : Prop :=
  ∀ n, P1020986409280621123.a n = A332789 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1020986409280621123.correct : P1020986409280621123.Spec := by
  sequence_tactic Tactics.unfold_references [A332789] [A332789.P1020986409280621123.a, A332789.P17753521080806002246.a] [A003151, A003151.P5230567170801236160.a, A004641, A004641.P10259241811400143337.a, A276862, A276862.P8562040950423449081.a] {features := ["sqrt"]}

end A332789

/-! ## A332789.P3646993140085907883

`2-Δ[A159684(A001951(n))]`
-/

namespace A332789.P3646993140085907883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159684 (A001951 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f1 (n + 1) - f1 n)

end

end A332789.P3646993140085907883

namespace A332789

/-- `2-Δ[A159684(A001951(n))]` -/
def P3646993140085907883.Spec : Prop :=
  ∀ n, P3646993140085907883.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P17907194810740335138

`A159684(n)+A006337(A001951(n+1))`
-/

namespace A332789.P17907194810740335138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159684 n + A006337 (A001951 (n + 1)).toNat

end

end A332789.P17907194810740335138

namespace A332789

/-- `A159684(n)+A006337(A001951(n+1))` -/
def P17907194810740335138.Spec : Prop :=
  ∀ n, P17907194810740335138.a n = A332789 (n + 1)

end A332789

/-! ## A332789.P14327325805398218840

`A104521(A001951(n+1))+A006337(n+1)`
-/

namespace A332789.P14327325805398218840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104521 (A001951 (n + 1)).toNat + A006337 (n + 1)

end

end A332789.P14327325805398218840

namespace A332789

/-- `A104521(A001951(n+1))+A006337(n+1)` -/
def P14327325805398218840.Spec : Prop :=
  ∀ n, P14327325805398218840.a n = A332789 (n + 1)

end A332789

/-!
# A332790: Triangle read by rows: T(n,k) = 1 + 2*n + k + 5*k(n-k) for n >= 0, 0 <= k <= n.

The programs for A332790, the canonical program `A332790.P5329249181625158832` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332790 has offset 0).

The definition of A332790 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1+2*row(n)+col(n)+5*col(n)*(row(n)-col(n))` (program `A332790.P5329249181625158832`, by `A332790.P5329249181625158832.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332790.P5329249181625158832

`1+2*row(n)+col(n)+5*col(n)*(row(n)-col(n))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332790

/-- `1+2*row(n)+col(n)+5*col(n)*(row(n)-col(n))` -/
def P5329249181625158832.Spec : Prop :=
  ∀ n, P5329249181625158832.a n = A332790 n

theorem P5329249181625158832.correct : P5329249181625158832.Spec := by
  intro n
  simp only [A332790]

end A332790

/-! ## A332790.P8415048500789957359

`A101447(n)+A083381(n)`
-/

namespace A332790.P8415048500789957359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101447 n + A083381 n

end

end A332790.P8415048500789957359

namespace A332790

/-- `A101447(n)+A083381(n)` -/
def P8415048500789957359.Spec : Prop :=
  ∀ n, P8415048500789957359.a n = A332790 n

/-- Found by the tactic `unfold_references`. -/
theorem P8415048500789957359.correct : P8415048500789957359.Spec := by
  sequence_tactic Tactics.unfold_references [A332790] [A332790.P8415048500789957359.a, A332790.P5329249181625158832.a] [A083381, A083381.P10137055261221379271.a, A101447, A101447.P4489853314784773764.a] {features := []}

end A332790

/-! ## A332790.P6259085672130416423

`3*A141387(n)+1-A094053(n+1)`
-/

namespace A332790.P6259085672130416423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A141387 n + (1 - A094053 (n + 1))

end

end A332790.P6259085672130416423

namespace A332790

/-- `3*A141387(n)+1-A094053(n+1)` -/
def P6259085672130416423.Spec : Prop :=
  ∀ n, P6259085672130416423.a n = A332790 n

/-- Found by the tactic `unfold_references`. -/
theorem P6259085672130416423.correct : P6259085672130416423.Spec := by
  sequence_tactic Tactics.unfold_references [A332790] [A332790.P6259085672130416423.a, A332790.P5329249181625158832.a] [A094053, A094053.P7632435431613033853.a, A141387, A141387.P5238259369822402056.a] {features := []}

end A332790

/-! ## A332790.P12649449458834379609

`A098353(n+1)-A144216(n+1)+n`
-/

namespace A332790.P12649449458834379609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098353 (n + 1) - A144216 (n + 1) + (n : ℤ)

end

end A332790.P12649449458834379609

namespace A332790

/-- `A098353(n+1)-A144216(n+1)+n` -/
def P12649449458834379609.Spec : Prop :=
  ∀ n, P12649449458834379609.a n = A332790 n

end A332790

/-! ## A332790.P3864062262020757684

`A004247(n)+A114327(n)+A101492(n)`
-/

namespace A332790.P3864062262020757684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004247 n + (A114327 n + A101492 n)

end

end A332790.P3864062262020757684

namespace A332790

/-- `A004247(n)+A114327(n)+A101492(n)` -/
def P3864062262020757684.Spec : Prop :=
  ∀ n, P3864062262020757684.a n = A332790 n

/-- Found by the tactic `unfold_references`. -/
theorem P3864062262020757684.correct : P3864062262020757684.Spec := by
  sequence_tactic Tactics.unfold_references [A332790] [A332790.P3864062262020757684.a, A332790.P5329249181625158832.a] [A004247, A004247.P2751605162508615148.a, A101492, A101492.P4383159737431497936.a, A114327, A114327.P12930942860764139837.a] {features := []}

end A332790

/-! ## A332790.P18109051392634466314

`A094053(n+1)+A098353(n+1)-A114327(n)`
-/

namespace A332790.P18109051392634466314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094053 (n + 1) + (A098353 (n + 1) - A114327 n)

end

end A332790.P18109051392634466314

namespace A332790

/-- `A094053(n+1)+A098353(n+1)-A114327(n)` -/
def P18109051392634466314.Spec : Prop :=
  ∀ n, P18109051392634466314.a n = A332790 n

/-- Found by the tactic `unfold_references`. -/
theorem P18109051392634466314.correct : P18109051392634466314.Spec := by
  sequence_tactic Tactics.unfold_references [A332790] [A332790.P18109051392634466314.a, A332790.P5329249181625158832.a] [A094053, A094053.P7632435431613033853.a, A098353, A098353.P9158864954245503816.a, A114327, A114327.P12930942860764139837.a, A003991, A003991.P6365127437582401781.a, A083381, A083381.P10137055261221379271.a] {features := []}

end A332790

/-! ## A332790.P2568697917050705292

`A098353(n+1)+A141387(n)-A094053(n+1)`
-/

namespace A332790.P2568697917050705292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098353 (n + 1) + (A141387 n - A094053 (n + 1))

end

end A332790.P2568697917050705292

namespace A332790

/-- `A098353(n+1)+A141387(n)-A094053(n+1)` -/
def P2568697917050705292.Spec : Prop :=
  ∀ n, P2568697917050705292.a n = A332790 n

/-- Found by the tactic `unfold_references`. -/
theorem P2568697917050705292.correct : P2568697917050705292.Spec := by
  sequence_tactic Tactics.unfold_references [A332790] [A332790.P2568697917050705292.a, A332790.P5329249181625158832.a] [A094053, A094053.P7632435431613033853.a, A098353, A098353.P9158864954245503816.a, A141387, A141387.P5238259369822402056.a, A003991, A003991.P6365127437582401781.a, A083381, A083381.P10137055261221379271.a] {features := []}

end A332790

/-! ## A332790.P12529481452638491687

`A003991(n+1)+A098353(n+1)-A004736(n+1)`
-/

namespace A332790.P12529481452638491687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) + (A098353 (n + 1) - A004736 (n + 1))

end

end A332790.P12529481452638491687

namespace A332790

/-- `A003991(n+1)+A098353(n+1)-A004736(n+1)` -/
def P12529481452638491687.Spec : Prop :=
  ∀ n, P12529481452638491687.a n = A332790 n

end A332790

/-! ## A332790.P16013546914454376426

`A098353(n+1)+A004247(A007401(n+1))`
-/

namespace A332790.P16013546914454376426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098353 (n + 1) + A004247 (A007401 (n + 1)).toNat

end

end A332790.P16013546914454376426

namespace A332790

/-- `A098353(n+1)+A004247(A007401(n+1))` -/
def P16013546914454376426.Spec : Prop :=
  ∀ n, P16013546914454376426.a n = A332790 n

end A332790

/-! ## A332790.P9289878161670699067

`A334923(A185868(n+1))+A002262(n)`
-/

namespace A332790.P9289878161670699067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334923 (A185868 (n + 1)).toNat + A002262 n

end

end A332790.P9289878161670699067

namespace A332790

/-- `A334923(A185868(n+1))+A002262(n)` -/
def P9289878161670699067.Spec : Prop :=
  ∀ n, P9289878161670699067.a n = A332790 n

end A332790

/-!
# A332791: a(1) = 1; a(n+1) = Sum_{d|n} phi(d) * a(d).

The programs for A332791, there is no canonical definition to state claims against.
-/

/-! ## A332791.P16067192723050811773

`A093110(A072979(n+1))`
-/

namespace A332791.P16067192723050811773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093110 (A072979 (n + 1)).toNat

end

end A332791.P16067192723050811773

/-! ## A332791.P2151021415424641768

`filter[A306318(2*n+1), A050073(#)]`
-/

namespace A332791.P2151021415424641768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306318 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A050073 (f1 j).toNat = 1) n)

end

end A332791.P2151021415424641768

/-! ## A332791.P3180542829317929655

`filter[A306318(2*n+1), A118009(#)]`
-/

namespace A332791.P3180542829317929655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306318 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A118009 (f1 j).toNat = 1) n)

end

end A332791.P3180542829317929655

/-!
# A332792: a(1) = 1; a(n) = Sum_{d|n, d < n} phi(d) * a(d).

The programs for A332792, there is no canonical definition to state claims against.
-/

/-! ## A332792.P17942936798173087293

`A048766(A000009(4*A095112(n+1)))`
-/

namespace A332792.P17942936798173087293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A000009 (4 * A095112 (n + 1)).toNat).toNat

end

end A332792.P17942936798173087293

/-! ## A332792.P8816701950392044802

`A001313(A043545(A018081(n))*A095112(n+1))`
-/

namespace A332792.P8816701950392044802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001313 (A043545 (A018081 n).toNat * A095112 (n + 1)).toNat

end

end A332792.P8816701950392044802

/-! ## A332792.P12689810430649001813

`A126246(A318325(n+1)+A151936(n))`
-/

namespace A332792.P12689810430649001813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126246 (A318325 (n + 1) + A151936 n).toNat

end

end A332792.P12689810430649001813

/-!
# A332793: a(1) = 1; a(n) = n * Sum_{d|n, d < n} (-1)^(n/d) * a(d) / d.

The programs for A332793, the canonical program `A332793.P13739609290132365145` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332793 has offset 1).

The definition of A332793 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332793.P9290575628852726635

`∑{d}[n+1, A327268(#)]`
-/

namespace A332793.P9290575628852726635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A327268 d

end

end A332793.P9290575628852726635

namespace A332793

/-- `∑{d}[n+1, A327268(#)]` -/
def P9290575628852726635.Spec : Prop :=
  ∀ n, P9290575628852726635.a n = A332793 (n + 1)

end A332793

/-! ## A332793.P13739609290132365145

`(1+n)*A067856(1+n)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A332793

/-- `(1+n)*A067856(1+n)` -/
def P13739609290132365145.Spec : Prop :=
  ∀ n, P13739609290132365145.a n = A332793 (n + 1)

theorem P13739609290132365145.correct : P13739609290132365145.Spec := by
  intro n
  simp only [A332793, Nat.add_sub_cancel]

end A332793

/-! ## A332793.P13710676715514818064

`A361987(1+n)/(1+n)`
-/

namespace A332793.P13710676715514818064
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A361987 (1 + n) : ℚ) / (1 + n : ℚ)

end

end A332793.P13710676715514818064

namespace A332793

/-- `A361987(1+n)/(1+n)` -/
def P13710676715514818064.Spec : Prop :=
  ∀ n, P13710676715514818064.a n = (A332793 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P13710676715514818064.correct : P13710676715514818064.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A332793] [A332793.P13710676715514818064.a, A332793.P13739609290132365145.a] [A067856, A067856.P11218736261645060229.f1, A067856.P11218736261645060229.a, A361987, A361987.P7806764670259422939.a, A007427, A007427.P16363569186413612215.f1, A007427.P16363569186413612215.a, A038712, A038712.P3404197303190209645.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a]

end A332793

/-! ## A332793.P6312744102433507128

`∑{d}[1+n, A327274(#)]*(n+1)`
-/

namespace A332793.P6312744102433507128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), A327274 d) * (n + 1 : ℤ)

end

end A332793.P6312744102433507128

namespace A332793

/-- `∑{d}[1+n, A327274(#)]*(n+1)` -/
def P6312744102433507128.Spec : Prop :=
  ∀ n, P6312744102433507128.a n = A332793 (n + 1)

end A332793

/-! ## A332793.P9113109418727619755

`(1+n)²/∏{p}[n+1, #]*A008683((n+1)/2^val(n+1, 2))`
-/

namespace A332793.P9113109418727619755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ 2 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * (A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat : ℚ)

end

end A332793.P9113109418727619755

namespace A332793

/-- `(1+n)²/∏{p}[n+1, #]*A008683((n+1)/2^val(n+1, 2))` -/
def P9113109418727619755.Spec : Prop :=
  ∀ n, P9113109418727619755.a n = (A332793 (n + 1) : ℚ)

end A332793

/-! ## A332793.P4298487488508987414

`A102631(n+1)*A209635(n+1)`
-/

namespace A332793.P4298487488508987414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102631 (n + 1) * A209635 (n + 1)

end

end A332793.P4298487488508987414

namespace A332793

/-- `A102631(n+1)*A209635(n+1)` -/
def P4298487488508987414.Spec : Prop :=
  ∀ n, P4298487488508987414.a n = A332793 (n + 1)

end A332793

/-! ## A332793.P13149896700397013285

`∑{d}[n+1, A046692(#)*A296306((n+1)/#)]`
-/

namespace A332793.P13149896700397013285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046692 d * A296306 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332793.P13149896700397013285

namespace A332793

/-- `∑{d}[n+1, A046692(#)*A296306((n+1)/#)]` -/
def P13149896700397013285.Spec : Prop :=
  ∀ n, P13149896700397013285.a n = A332793 (n + 1)

end A332793

/-! ## A332793.P5210603275405458654

`∑{d}[n+1, A276391(#)*A327278((n+1)/#)]`
-/

namespace A332793.P5210603275405458654
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A276391 d * A327278 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332793.P5210603275405458654

namespace A332793

/-- `∑{d}[n+1, A276391(#)*A327278((n+1)/#)]` -/
def P5210603275405458654.Spec : Prop :=
  ∀ n, P5210603275405458654.a n = A332793 (n + 1)

end A332793

/-! ## A332793.P532922548050881426

`∑{d}[n+1, A036987(#-1)*A361985((n+1)/#)]`
-/

namespace A332793.P532922548050881426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A036987 (d - 1) * A361985 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332793.P532922548050881426

namespace A332793

/-- `∑{d}[n+1, A036987(#-1)*A361985((n+1)/#)]` -/
def P532922548050881426.Spec : Prop :=
  ∀ n, P532922548050881426.a n = A332793 (n + 1)

end A332793

/-! ## A332793.P10265909347534152989

`(n+1)*∑{d}[n+1, A008683(#)*A099894((n+1)/#-1)]`
-/

namespace A332793.P10265909347534152989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ d ∈ Nat.divisors (f1 n), A008683 d * A099894 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat)

end

end A332793.P10265909347534152989

namespace A332793

/-- `(n+1)*∑{d}[n+1, A008683(#)*A099894((n+1)/#-1)]` -/
def P10265909347534152989.Spec : Prop :=
  ∀ n, P10265909347534152989.a n = A332793 (n + 1)

end A332793

/-! ## A332793.P17459283804726464239

`(n+1)*A008683(A000265(n+1))*A162510(n+1)`
-/

namespace A332793.P17459283804726464239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A008683 (A000265 (n + 1)).toNat * A162510 (n + 1))

end

end A332793.P17459283804726464239

namespace A332793

/-- `(n+1)*A008683(A000265(n+1))*A162510(n+1)` -/
def P17459283804726464239.Spec : Prop :=
  ∀ n, P17459283804726464239.a n = A332793 (n + 1)

end A332793

/-!
# A332794: a(n) = Sum_{d|n} (-1)^(d + 1) * d * phi(n/d).

The programs for A332794, the canonical program `A332794.P2255401682946985287` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332794 has offset 1).

The definition of A332794 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, (-1)^(#+1)*#*A000010((n+1)/#)]` (program `A332794.P2255401682946985287`, by `A332794.P2255401682946985287.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332794.P2255401682946985287

`∑{d}[n+1, (-1)^(#+1)*#*A000010((n+1)/#)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A332794

/-- `∑{d}[n+1, (-1)^(#+1)*#*A000010((n+1)/#)]` -/
def P2255401682946985287.Spec : Prop :=
  ∀ n, P2255401682946985287.a n = A332794 (n + 1)

theorem P2255401682946985287.correct : P2255401682946985287.Spec := by
  intro n
  simp only [A332794, Nat.add_sub_cancel]

end A332794

/-! ## A332794.P6583187561858395956

`∑{#}[n, (-1)^(1+gcd(#+1, n+1))*gcd(#+1, n+1)]`
-/

namespace A332794.P6583187561858395956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ (1 + Nat.gcd (k + 1) (n + 1)) * (Nat.gcd (k + 1) (n + 1) : ℤ)

end

end A332794.P6583187561858395956

namespace A332794

/-- `∑{#}[n, (-1)^(1+gcd(#+1, n+1))*gcd(#+1, n+1)]` -/
def P6583187561858395956.Spec : Prop :=
  ∀ n, P6583187561858395956.a n = A332794 (n + 1)

end A332794

/-! ## A332794.P3936885099577191796

`A062803(n+1)/(-2)^(n%2)`
-/

namespace A332794.P3936885099577191796
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062803 (n + 1) : ℚ) / ((-2) ^ (n % 2) : ℚ)

end

end A332794.P3936885099577191796

namespace A332794

/-- `A062803(n+1)/(-2)^(n%2)` -/
def P3936885099577191796.Spec : Prop :=
  ∀ n, P3936885099577191796.a n = (A332794 (n + 1) : ℚ)

end A332794

/-! ## A332794.P3772373410754253863

`∑{d}[n+1, #*A325596((n+1)/#)]`
-/

namespace A332794.P3772373410754253863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A325596 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332794.P3772373410754253863

namespace A332794

/-- `∑{d}[n+1, #*A325596((n+1)/#)]` -/
def P3772373410754253863.Spec : Prop :=
  ∀ n, P3772373410754253863.a n = A332794 (n + 1)

end A332794

/-! ## A332794.P3300668909575163428

`A062803(n+1)/A327767(n+1)`
-/

namespace A332794.P3300668909575163428
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062803 (n + 1) : ℚ) / (A327767 (n + 1) : ℚ)

end

end A332794.P3300668909575163428

namespace A332794

/-- `A062803(n+1)/A327767(n+1)` -/
def P3300668909575163428.Spec : Prop :=
  ∀ n, P3300668909575163428.a n = (A332794 (n + 1) : ℚ)

end A332794

/-! ## A332794.P344464151084610744

`2*A255655(n+1)-A018804(n+1)`
-/

namespace A332794.P344464151084610744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A255655 (n + 1) - A018804 (n + 1)

end

end A332794.P344464151084610744

namespace A332794

/-- `2*A255655(n+1)-A018804(n+1)` -/
def P344464151084610744.Spec : Prop :=
  ∀ n, P344464151084610744.a n = A332794 (n + 1)

end A332794

/-! ## A332794.P6019538041914783562

`∑{d}[n+1, A002129(#)*A007431((n+1)/#)]`
-/

namespace A332794.P6019538041914783562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A002129 d * A007431 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332794.P6019538041914783562

namespace A332794

/-- `∑{d}[n+1, A002129(#)*A007431((n+1)/#)]` -/
def P6019538041914783562.Spec : Prop :=
  ∀ n, P6019538041914783562.a n = A332794 (n + 1)

end A332794

/-! ## A332794.P16748795359267585063

`∑{d}[n+1, A062570(#)*A186111((n+1)/#)]`
-/

namespace A332794.P16748795359267585063
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A062570 d * A186111 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332794.P16748795359267585063

namespace A332794

/-- `∑{d}[n+1, A062570(#)*A186111((n+1)/#)]` -/
def P16748795359267585063.Spec : Prop :=
  ∀ n, P16748795359267585063.a n = A332794 (n + 1)

end A332794

/-! ## A332794.P9808395822658265911

`∑{d}[n+1, A007432(#)*A327242((n+1)/#)]`
-/

namespace A332794.P9808395822658265911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007432 d * A327242 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332794.P9808395822658265911

namespace A332794

/-- `∑{d}[n+1, A007432(#)*A327242((n+1)/#)]` -/
def P9808395822658265911.Spec : Prop :=
  ∀ n, P9808395822658265911.a n = A332794 (n + 1)

end A332794

/-! ## A332794.P14725381675332143586

`∑{d}[n+1, A326305(#)*A328154((n+1)/#)]`
-/

namespace A332794.P14725381675332143586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A326305 d * A328154 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332794.P14725381675332143586

namespace A332794

/-- `∑{d}[n+1, A326305(#)*A328154((n+1)/#)]` -/
def P14725381675332143586.Spec : Prop :=
  ∀ n, P14725381675332143586.a n = A332794 (n + 1)

end A332794

/-! ## A332794.P8194598747000843538

`∑{d}[n+1, A326125(#)*A328502((n+1)/#)]`
-/

namespace A332794.P8194598747000843538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A326125 d * A328502 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332794.P8194598747000843538

namespace A332794

/-- `∑{d}[n+1, A326125(#)*A328502((n+1)/#)]` -/
def P8194598747000843538.Spec : Prop :=
  ∀ n, P8194598747000843538.a n = A332794 (n + 1)

end A332794

/-! ## A332794.P1403463209170703521

`A018804(n+1)-A000035(n)*A344372(n+1)`
-/

namespace A332794.P1403463209170703521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018804 (n + 1) - A000035 n * A344372 (n + 1)

end

end A332794.P1403463209170703521

namespace A332794

/-- `A018804(n+1)-A000035(n)*A344372(n+1)` -/
def P1403463209170703521.Spec : Prop :=
  ∀ n, P1403463209170703521.a n = A332794 (n + 1)

end A332794

/-! ## A332794.P12415152941723312732

`A368736(n+1)-A000035(n)*A018804(n+1)`
-/

namespace A332794.P12415152941723312732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368736 (n + 1) - A000035 n * A018804 (n + 1)

end

end A332794.P12415152941723312732

namespace A332794

/-- `A368736(n+1)-A000035(n)*A018804(n+1)` -/
def P12415152941723312732.Spec : Prop :=
  ∀ n, P12415152941723312732.a n = A332794 (n + 1)

end A332794

/-! ## A332794.P11057458288744545960

`(-1)^n*A344371(A066043(n+1))`
-/

namespace A332794.P11057458288744545960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A344371 (A066043 (n + 1)).toNat

end

end A332794.P11057458288744545960

namespace A332794

/-- `(-1)^n*A344371(A066043(n+1))` -/
def P11057458288744545960.Spec : Prop :=
  ∀ n, P11057458288744545960.a n = A332794 (n + 1)

end A332794

/-! ## A332794.P10730035540099891613

`A176447(A062803(n+1))`
-/

namespace A332794.P10730035540099891613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176447 (A062803 (n + 1)).toNat

end

end A332794.P10730035540099891613

namespace A332794

/-- `A176447(A062803(n+1))` -/
def P10730035540099891613.Spec : Prop :=
  ∀ n, P10730035540099891613.a n = A332794 (n + 1)

end A332794

/-!
# A332795: Lexicographically earliest sequence of distinct positive terms such that a(n) and a(n+1) are substrings of their product.

The programs for A332795, there is no canonical definition to state claims against.
-/

/-! ## A332795.P9877102700237008811

`A178569(A051118(n)+1+n)`
-/

namespace A332795.P9877102700237008811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178569 (A051118 n + 1 + (n : ℤ)).toNat

end

end A332795.P9877102700237008811

/-! ## A332795.P10169024141011228145

`A049345(A051117(n)+A019565(n))`
-/

namespace A332795.P10169024141011228145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049345 (A051117 n + A019565 n).toNat

end

end A332795.P10169024141011228145

/-!
# A332796: Number of compositions of n^2 into parts >= n.

The programs for A332796, there is no canonical definition to state claims against.
-/

/-! ## A332796.P9186119598685716288

`∑{#}[n, C((1-n)*(#-n), #)]`
-/

namespace A332796.P9186119598685716288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose ((1 - (n : ℤ)) * ((k : ℤ) - (n : ℤ))).toNat k

end

end A332796.P9186119598685716288

/-! ## A332796.P3250171298694093454

`A099233(2*n²)`
-/

namespace A332796.P3250171298694093454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099233 (2 * n ^ 2)

end

end A332796.P3250171298694093454

/-!
# A332797: Numbers whose smallest prime factor is 23.

The programs for A332797, there is no canonical definition to state claims against.
-/

/-! ## A332797.P16202585435477466475

`23*A166063(n+1)`
-/

namespace A332797.P16202585435477466475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  23 * A166063 (n + 1)

end

end A332797.P16202585435477466475

/-! ## A332797.P17948244421393341324

`A008605(A166063(n+1))`
-/

namespace A332797.P17948244421393341324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008605 (A166063 (n + 1)).toNat

end

end A332797.P17948244421393341324

/-! ## A332797.P1470192603413743553

`A317323(lcm(2, A166063(n+1)))`
-/

namespace A332797.P1470192603413743553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317323 (Int.lcm 2 (A166063 (n + 1)))

end

end A332797.P1470192603413743553

/-! ## A332797.P16380399885355246578

`record[23*A052125(A332798(n+1))]`
-/

namespace A332797.P16380399885355246578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  23 * A052125 (A332798 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332797.P16380399885355246578

/-! ## A332797.P5750285436171468699

`A269360(A332798(n+1))-1`
-/

namespace A332797.P5750285436171468699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269360 (A332798 (n + 1)).toNat - 1

end

end A332797.P5750285436171468699

/-! ## A332797.P6672127890455517469

`A083140(C(n+9, 2)+n+2)`
-/

namespace A332797.P6672127890455517469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083140 (Nat.choose (n + 9) 2 + n + 2)

end

end A332797.P6672127890455517469

/-! ## A332797.P2946453652999635102

`A255408(A255419(n+1))`
-/

namespace A332797.P2946453652999635102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255408 (A255419 (n + 1)).toNat

end

end A332797.P2946453652999635102

/-!
# A332798: Numbers whose smallest prime factor is 19.

The programs for A332798, there is no canonical definition to state claims against.
-/

/-! ## A332798.P10911018744368294634

`19*A166061(n+1)`
-/

namespace A332798.P10911018744368294634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  19 * A166061 (n + 1)

end

end A332798.P10911018744368294634

/-! ## A332798.P12525823831381280951

`A008601(A166061(n+1))`
-/

namespace A332798.P12525823831381280951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008601 (A166061 (n + 1)).toNat

end

end A332798.P12525823831381280951

/-! ## A332798.P18107915326214137623

`19*record[A052125(A008367(n+1))]`
-/

namespace A332798.P18107915326214137623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052125 (A008367 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  19 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332798.P18107915326214137623

/-! ## A332798.P3899178691515385475

`A268674(A332797(n+1))`
-/

namespace A332798.P3899178691515385475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268674 (A332797 (n + 1)).toNat

end

end A332798.P3899178691515385475

/-! ## A332798.P4214059614814699145

`A269360(A332799(n+1))-1`
-/

namespace A332798.P4214059614814699145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269360 (A332799 (n + 1)).toNat - 1

end

end A332798.P4214059614814699145

/-! ## A332798.P12702234817967598065

`A083140(A055999(n+5))`
-/

namespace A332798.P12702234817967598065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083140 (A055999 (n + 5)).toNat

end

end A332798.P12702234817967598065

/-! ## A332798.P12427316895215377257

`A250469(A332799(n+1))`
-/

namespace A332798.P12427316895215377257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250469 (A332799 (n + 1)).toNat

end

end A332798.P12427316895215377257

/-! ## A332798.P10705370667951651003

`A255408(A255418(n+1))`
-/

namespace A332798.P10705370667951651003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255408 (A255418 (n + 1)).toNat

end

end A332798.P10705370667951651003

/-!
# A332799: Numbers whose smallest prime factor is 17.

The programs for A332799, there is no canonical definition to state claims against.
-/

/-! ## A332799.P4620929770745415607

`17*A008366(n+1)`
-/

namespace A332799.P4620929770745415607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  17 * A008366 (n + 1)

end

end A332799.P4620929770745415607

/-! ## A332799.P13163151951602288378

`A008599(A008366(n+1))`
-/

namespace A332799.P13163151951602288378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008599 (A008366 (n + 1)).toNat

end

end A332799.P13163151951602288378

/-! ## A332799.P13131813766365922649

`A268674(A332798(1+n))`
-/

namespace A332799.P13131813766365922649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268674 (A332798 (1 + n)).toNat

end

end A332799.P13131813766365922649

/-! ## A332799.P16436906609442151771

`A269360(A084970(n+1))-1`
-/

namespace A332799.P16436906609442151771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269360 (A084970 (n + 1)).toNat - 1

end

end A332799.P16436906609442151771

/-! ## A332799.P6573130715147678055

`A269360(13*A008365(n+1))-1`
-/

namespace A332799.P6573130715147678055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269360 (13 * A008365 (n + 1)).toNat - 1

end

end A332799.P6573130715147678055

/-! ## A332799.P6063628392982531950

`A250469(A084970(n+1))`
-/

namespace A332799.P6063628392982531950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250469 (A084970 (n + 1)).toNat

end

end A332799.P6063628392982531950

/-! ## A332799.P10133952153364992191

`A315711(lcm(3, A008366(n+1)))`
-/

namespace A332799.P10133952153364992191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315711 (Int.lcm 3 (A008366 (n + 1)))

end

end A332799.P10133952153364992191

/-! ## A332799.P9781070081687638746

`A083140(A052905(n+4))`
-/

namespace A332799.P9781070081687638746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083140 (A052905 (n + 4)).toNat

end

end A332799.P9781070081687638746

/-! ## A332799.P11610955207714030991

`A255408(A255417(n+1))`
-/

namespace A332799.P11610955207714030991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255408 (A255417 (n + 1)).toNat

end

end A332799.P11610955207714030991

/-! ## A332799.P2104162502094867643

`A287932(a(n-1))` with `a(0)=17`
-/

namespace A332799.P2104162502094867643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [17] fun n a =>
  A287932 (a (n - 1)).toNat

end

end A332799.P2104162502094867643

