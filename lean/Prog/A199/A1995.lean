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
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C001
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
import Seq.Opaque.C022
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A199502: From Janet helicoidal classification of the periodic table.

The programs for A199502, there is no canonical definition to state claims against.
-/

/-! ## A199502.P2186752134454756679

`∑[record[∏{p}[4*n+1, #]]%A329588(4*n+2)]`
-/

namespace A199502.P2186752134454756679
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), p

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) : ℤ) (A329588 (4 * n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199502.P2186752134454756679

/-! ## A199502.P10116297633032200427

`∑[and(A182469(n+2), A182476(2*(n+1)))]`
-/

namespace A199502.P10116297633032200427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A182469 (n + 2)) (A182476 (2 * (n + 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199502.P10116297633032200427

/-! ## A199502.P4240419616638361559

`∑[A001511(A243608(n)²)]`
-/

namespace A199502.P4240419616638361559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A243608 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199502.P4240419616638361559

/-! ## A199502.P11004788846846119102

`∑[A001511(A243608(n)^2)]`
-/

namespace A199502.P11004788846846119102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A243608 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199502.P11004788846846119102

/-! ## A199502.P10192320060554383812

`∑[A108886(A322865(n+3)²)]`
-/

namespace A199502.P10192320060554383812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108886 (A322865 (n + 3) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199502.P10192320060554383812

/-!
# A199512: Triangle T(n,k) = Fibonacci(n+k+1), related to A000045 (Fibonacci numbers).

The programs for A199512, the canonical program `A199512.P12543111311689207869` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199512 has offset 0).

The definition of A199512 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(col(n)+1+row(n))` (program `A199512.P12543111311689207869`, by `A199512.P12543111311689207869.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199512.P12543111311689207869

`A000045(col(n)+1+row(n))`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A199512

/-- `A000045(col(n)+1+row(n))` -/
def P12543111311689207869.Spec : Prop :=
  ∀ n, P12543111311689207869.a n = A199512 n

theorem P12543111311689207869.correct : P12543111311689207869.Spec := by
  intro n
  simp only [A199512]

end A199512

/-! ## A199512.P14969466626405368507

`A000045(row(n)+1+col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A199512.P14969466626405368507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.triRow n + 1 + SequenceMachineLib.triCol n)

end

end A199512.P14969466626405368507

namespace A199512

/-- `A000045(row(n)+1+col(n))` -/
def P14969466626405368507.Spec : Prop :=
  ∀ n, P14969466626405368507.a n = A199512 n

/-- Found by the tactic `unfold_ring`. -/
theorem P14969466626405368507.correct : P14969466626405368507.Spec := by
  intro n
  simp only [A199512, Nat.add_sub_cancel, A199512.P14969466626405368507.a, A199512.P12543111311689207869.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A199512

/-! ## A199512.P2205507989509316483

`A000045(row(n)+col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A199512.P2205507989509316483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n + 1)

end

end A199512.P2205507989509316483

namespace A199512

/-- `A000045(row(n)+col(n)+1)` -/
def P2205507989509316483.Spec : Prop :=
  ∀ n, P2205507989509316483.a n = A199512 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2205507989509316483.correct : P2205507989509316483.Spec := by
  intro n
  simp only [A199512, Nat.add_sub_cancel, A199512.P2205507989509316483.a, A199512.P12543111311689207869.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A199512

/-! ## A199512.P13370818468942876922

`A212804(2+col(n)+row(n))`
-/

namespace A199512.P13370818468942876922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (2 + (SequenceMachineLib.triCol n + SequenceMachineLib.triRow n))

end

end A199512.P13370818468942876922

namespace A199512

/-- `A212804(2+col(n)+row(n))` -/
def P13370818468942876922.Spec : Prop :=
  ∀ n, P13370818468942876922.a n = A199512 n

end A199512

/-! ## A199512.P16684108270799927020

`A324969(row(n)+col(n)+2)`
-/

namespace A199512.P16684108270799927020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324969 (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n + 2)

end

end A199512.P16684108270799927020

namespace A199512

/-- `A324969(row(n)+col(n)+2)` -/
def P16684108270799927020.Spec : Prop :=
  ∀ n, P16684108270799927020.a n = A199512 n

end A199512

/-! ## A199512.P4997122197607516832

`A000071(col(n)+1+row(n))+1`
-/

namespace A199512.P4997122197607516832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (SequenceMachineLib.triCol n + 1 + SequenceMachineLib.triRow n) + 1

end

end A199512.P4997122197607516832

namespace A199512

/-- `A000071(col(n)+1+row(n))+1` -/
def P4997122197607516832.Spec : Prop :=
  ∀ n, P4997122197607516832.a n = A199512 n

end A199512

/-! ## A199512.P3979213051773754842

`A327035(A131432(n))`
-/

namespace A199512.P3979213051773754842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327035 (A131432 n).toNat

end

end A199512.P3979213051773754842

namespace A199512

/-- `A327035(A131432(n))` -/
def P3979213051773754842.Spec : Prop :=
  ∀ n, P3979213051773754842.a n = A199512 n

end A199512

/-! ## A199512.P13255784826972951309

`A123231(A131421(n+1))`
-/

namespace A199512.P13255784826972951309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123231 (A131421 (n + 1)).toNat

end

end A199512.P13255784826972951309

namespace A199512

/-- `A123231(A131421(n+1))` -/
def P13255784826972951309.Spec : Prop :=
  ∀ n, P13255784826972951309.a n = A199512 n

end A199512

/-! ## A199512.P12116575993582974617

`A122070(n)/A007318(n)`
-/

namespace A199512.P12116575993582974617
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122070 n : ℚ) / (A007318 n : ℚ)

end

end A199512.P12116575993582974617

namespace A199512

/-- `A122070(n)/A007318(n)` -/
def P12116575993582974617.Spec : Prop :=
  ∀ n, P12116575993582974617.a n = (A199512 n : ℚ)

end A199512

/-! ## A199512.P7674049677065845615

`A103609(A131421(n+1)+1)`
-/

namespace A199512.P7674049677065845615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (A131421 (n + 1) + 1).toNat

end

end A199512.P7674049677065845615

namespace A199512

/-- `A103609(A131421(n+1)+1)` -/
def P7674049677065845615.Spec : Prop :=
  ∀ n, P7674049677065845615.a n = A199512 n

end A199512

/-! ## A199512.P9653469114507077320

`A199334(A007401(n+1))`
-/

namespace A199512.P9653469114507077320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199334 (A007401 (n + 1)).toNat

end

end A199512.P9653469114507077320

namespace A199512

/-- `A199334(A007401(n+1))` -/
def P9653469114507077320.Spec : Prop :=
  ∀ n, P9653469114507077320.a n = A199512 n

end A199512

/-! ## A199512.P16547547356679175439

`A104726(A245300(n))`
-/

namespace A199512.P16547547356679175439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104726 (A245300 n).toNat

end

end A199512.P16547547356679175439

namespace A199512

/-- `A104726(A245300(n))` -/
def P16547547356679175439.Spec : Prop :=
  ∀ n, P16547547356679175439.a n = A199512 n

end A199512

/-! ## A199512.P12580676874635545325

`A115338(A214604(n+1))`
-/

namespace A199512.P12580676874635545325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115338 (A214604 (n + 1)).toNat

end

end A199512.P12580676874635545325

namespace A199512

/-- `A115338(A214604(n+1))` -/
def P12580676874635545325.Spec : Prop :=
  ∀ n, P12580676874635545325.a n = A199512 n

end A199512

/-!
# A199514: Numerators of zeros to a symmetric polynomial. Numerators of mu(n)^2*(n/(n - phi(n))).

The programs for A199514, the canonical program `A199514.P11177618966910493986` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199514 has offset 2).

The definition of A199514 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199514.P2731767677465992923

`A008966(n+2)*A109395(n+2)`
-/

namespace A199514.P2731767677465992923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 2) * A109395 (n + 2)

end

end A199514.P2731767677465992923

namespace A199514

/-- `A008966(n+2)*A109395(n+2)` -/
def P2731767677465992923.Spec : Prop :=
  ∀ n, P2731767677465992923.a n = A199514 (n + 2)

end A199514

/-! ## A199514.P16391617759457353555

`A008966(n+2)*A319677(n+2)`
-/

namespace A199514.P16391617759457353555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 2) * A319677 (n + 2)

end

end A199514.P16391617759457353555

namespace A199514

/-- `A008966(n+2)*A319677(n+2)` -/
def P16391617759457353555.Spec : Prop :=
  ∀ n, P16391617759457353555.a n = A199514 (n + 2)

end A199514

/-! ## A199514.P18106237288046151056

`A008683(n+2)²*A109395(n+2)`
-/

namespace A199514.P18106237288046151056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 2) ^ 2 * A109395 (n + 2)

end

end A199514.P18106237288046151056

namespace A199514

/-- `A008683(n+2)²*A109395(n+2)` -/
def P18106237288046151056.Spec : Prop :=
  ∀ n, P18106237288046151056.a n = A199514 (n + 2)

end A199514

/-! ## A199514.P7754841859543395761

`lcm(A000010(n+2), A055615(n+2))/A000010(n+2)`
-/

namespace A199514.P7754841859543395761
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A000010 (n + 2)) (A055615 (n + 2)) : ℚ) / (A000010 (n + 2) : ℚ)

end

end A199514.P7754841859543395761

namespace A199514

/-- `lcm(A000010(n+2), A055615(n+2))/A000010(n+2)` -/
def P7754841859543395761.Spec : Prop :=
  ∀ n, P7754841859543395761.a n = (A199514 (n + 2) : ℚ)

end A199514

/-! ## A199514.P13834697604970196780

`A008966(n+2)*A295126(n+2)`
-/

namespace A199514.P13834697604970196780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 2) * A295126 (n + 2)

end

end A199514.P13834697604970196780

namespace A199514

/-- `A008966(n+2)*A295126(n+2)` -/
def P13834697604970196780.Spec : Prop :=
  ∀ n, P13834697604970196780.a n = A199514 (n + 2)

end A199514

/-! ## A199514.P16025594566853763430

`lcm(A008683(n+2), A295126(n+2))`
-/

namespace A199514.P16025594566853763430
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008683 (n + 2)) (A295126 (n + 2))

end

end A199514.P16025594566853763430

namespace A199514

/-- `lcm(A008683(n+2), A295126(n+2))` -/
def P16025594566853763430.Spec : Prop :=
  ∀ n, (P16025594566853763430.a n : ℤ) = A199514 (n + 2)

end A199514

/-! ## A199514.P1251051374727023509

`A000010(A003557(n+2)+1)%2*A109395(n+2)`
-/

namespace A199514.P1251051374727023509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000010 (A003557 (n + 2) + 1).toNat) 2 * A109395 (n + 2)

end

end A199514.P1251051374727023509

namespace A199514

/-- `A000010(A003557(n+2)+1)%2*A109395(n+2)` -/
def P1251051374727023509.Spec : Prop :=
  ∀ n, P1251051374727023509.a n = A199514 (n + 2)

end A199514

/-! ## A199514.P11177618966910493986

`(A066779(n+2)-A066779(n+1))/A009195(n+2)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A199514

/-- `(A066779(n+2)-A066779(n+1))/A009195(n+2)` -/
def P11177618966910493986.Spec : Prop :=
  ∀ n, P11177618966910493986.a n = (A199514 (n + 2) : ℚ)

end A199514

/-! ## A199514.P7388845055532843755

`A008683(n+2)*A009262(n+2)/A023900(n+2)`
-/

namespace A199514.P7388845055532843755
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008683 (n + 2) * A009262 (n + 2) : ℚ) / (A023900 (n + 2) : ℚ)

end

end A199514.P7388845055532843755

namespace A199514

/-- `A008683(n+2)*A009262(n+2)/A023900(n+2)` -/
def P7388845055532843755.Spec : Prop :=
  ∀ n, P7388845055532843755.a n = (A199514 (n + 2) : ℚ)

end A199514

/-!
# A199515: Denominators of: MoebiusMu(n)^2*(n/(n - EulerPhi(n))).

The programs for A199515, the canonical program `A199515.P17592746396209562418` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199515 has offset 2).

The definition of A199515 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199515.P17592746396209562418

`A076511(lcm(n, A008683(n+2))+2)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A199515

/-- `A076511(lcm(n, A008683(n+2))+2)` -/
def P17592746396209562418.Spec : Prop :=
  ∀ n, P17592746396209562418.a n = A199515 (n + 2)

theorem P17592746396209562418.correct : P17592746396209562418.Spec := by
  intro n
  simp only [A199515, Nat.add_sub_cancel]

end A199515

/-!
# A199516: Number of nX1 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to two or fewer horizontal or vertical neighbors.

The programs for A199516, there is no canonical definition to state claims against.
-/

/-! ## A199516.P8438547847516926226

`A199523(∑[n]+1)`
-/

namespace A199516.P8438547847516926226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199523 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A199516.P8438547847516926226

/-!
# A199517: Number of nX2 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to two or fewer horizontal or vertical neighbors.

The programs for A199517, there is no canonical definition to state claims against.
-/

/-! ## A199517.P16484736279612883116

`A199523(∑[n+1]+2)`
-/

namespace A199517.P16484736279612883116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199523 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A199517.P16484736279612883116

/-!
# A199518: Number of nX3 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to two or fewer horizontal or vertical neighbors.

The programs for A199518, there is no canonical definition to state claims against.
-/

/-! ## A199518.P6987574233374192481

`A199523(∑[n+2]+4)`
-/

namespace A199518.P6987574233374192481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199523 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A199518.P6987574233374192481

/-! ## A199518.P4266897715406414618

`record[A010054(n)*A199523(n+3)]`
-/

namespace A199518.P4266897715406414618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A199523 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199518.P4266897715406414618

/-! ## A199518.P11178878700160612535

`record[A023531(n)*A199523(n+4)]`
-/

namespace A199518.P11178878700160612535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A199523 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199518.P11178878700160612535

/-!
# A199519: Number of nX4 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to two or fewer horizontal or vertical neighbors.

The programs for A199519, there is no canonical definition to state claims against.
-/

/-! ## A199519.P12008926052720816787

`A199523(C(n+5, 2)-n)`
-/

namespace A199519.P12008926052720816787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199523 (Nat.choose (n + 5) 2 - n)

end

end A199519.P12008926052720816787

/-!
# A199520: Number of nX5 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to two or fewer horizontal or vertical neighbors.

The programs for A199520, there is no canonical definition to state claims against.
-/

/-! ## A199520.P2519219626589576902

`A199523(A374005(n+1))`
-/

namespace A199520.P2519219626589576902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199523 (A374005 (n + 1)).toNat

end

end A199520.P2519219626589576902

/-!
# A199521: Number of nX6 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to two or fewer horizontal or vertical neighbors.

The programs for A199521, there is no canonical definition to state claims against.
-/

/-! ## A199521.P1830027198145774225

`A199523(A374007(n+1))`
-/

namespace A199521.P1830027198145774225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199523 (A374007 (n + 1)).toNat

end

end A199521.P1830027198145774225

/-!
# A199524: Number of -2..2 arrays x(0..n-1) of n elements with zero sum and no two consecutive zero elements.

The programs for A199524, there is no canonical definition to state claims against.
-/

/-! ## A199524.P9218142629747520238

`A199530(∑[n+2])`
-/

namespace A199524.P9218142629747520238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199530 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199524.P9218142629747520238

/-! ## A199524.P17788642139966392545

`record[gcd(A084938(n+2), A199530(n+1))]`
-/

namespace A199524.P17788642139966392545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A084938 (n + 2)) (A199530 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199524.P17788642139966392545

/-! ## A199524.P13803424375796216156

`record[A199530(A000096(A065648(n)))]`
-/

namespace A199524.P13803424375796216156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199530 (A000096 (A065648 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199524.P13803424375796216156

/-! ## A199524.P15171491811903633517

`record[A199530(A000096(A126759(n)))]`
-/

namespace A199524.P15171491811903633517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199530 (A000096 (A126759 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199524.P15171491811903633517

/-! ## A199524.P5553864425872196210

`record[A199530(A101881(A029579(n)))]`
-/

namespace A199524.P5553864425872196210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199530 (A101881 (A029579 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199524.P5553864425872196210

/-!
# A199525: Number of -3..3 arrays x(0..n-1) of n elements with zero sum and no two consecutive zero elements.

The programs for A199525, there is no canonical definition to state claims against.
-/

/-! ## A199525.P7086691844964392803

`A199530(∑[n+3]+1)`
-/

namespace A199525.P7086691844964392803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199530 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A199525.P7086691844964392803

/-! ## A199525.P10947867004289631186

`record[A199530(n+1)/A199530(n+4)]`
-/

namespace A199525.P10947867004289631186
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199530 (n + 1) : ℚ) / (A199530 (n + 4) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199525.P10947867004289631186

/-!
# A199526: Number of -4..4 arrays x(0..n-1) of n elements with zero sum and no two consecutive zero elements.

The programs for A199526, there is no canonical definition to state claims against.
-/

/-! ## A199526.P8988780459378966443

`A199530(A027379(n+2))`
-/

namespace A199526.P8988780459378966443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199530 (A027379 (n + 2)).toNat

end

end A199526.P8988780459378966443

/-!
# A199527: Number of -5..5 arrays x(0..n-1) of n elements with zero sum and no two consecutive zero elements.

The programs for A199527, there is no canonical definition to state claims against.
-/

/-! ## A199527.P10360912909525803119

`A199530(∑[n+5]+6)`
-/

namespace A199527.P10360912909525803119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199530 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A199527.P10360912909525803119

/-!
# A199528: Number of -6..6 arrays x(0..n-1) of n elements with zero sum and no two consecutive zero elements.

The programs for A199528, there is no canonical definition to state claims against.
-/

/-! ## A199528.P11605526149235736795

`A199530(A052905(n+3))`
-/

namespace A199528.P11605526149235736795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199530 (A052905 (n + 3)).toNat

end

end A199528.P11605526149235736795

/-!
# A199529: Number of -7..7 arrays x(0..n-1) of n elements with zero sum and no two consecutive zero elements.

The programs for A199529, there is no canonical definition to state claims against.
-/

/-! ## A199529.P12644095621567495255

`A199530(A055999(n+4))`
-/

namespace A199529.P12644095621567495255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199530 (A055999 (n + 4)).toNat

end

end A199529.P12644095621567495255

/-!
# A199530: T(n,k)=Number of -k..k arrays x(0..n-1) of n elements with zero sum and no two consecutive zero elements.

The programs for A199530, there is no canonical definition to state claims against.
-/

/-! ## A199530.P5305347597885800149

`A330061(A098473(n))`
-/

namespace A199530.P5305347597885800149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330061 (A098473 n).toNat

end

end A199530.P5305347597885800149

/-! ## A199530.P15049567331972419449

`A330105(A098473(n)^floor(atan(n)))`
-/

namespace A199530.P15049567331972419449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330105 (SequenceMachineLib.roundAway ((A098473 n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ))).toNat

end

end A199530.P15049567331972419449

/-! ## A199530.P14553985346089893625

`A121757(n)/A020639(A287383(n))`
-/

namespace A199530.P14553985346089893625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A121757 n : ℚ) / (A020639 (A287383 n).toNat : ℚ)

end

end A199530.P14553985346089893625

/-! ## A199530.P17272441532618563561

`A308590(A318390(n+1))`
-/

namespace A199530.P17272441532618563561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308590 (A318390 (n + 1)).toNat

end

end A199530.P17272441532618563561

/-!
# A199531: Number of -n..n arrays x(0..3) of 4 elements with zero sum and no two consecutive zero elements.

The programs for A199531, the canonical program `A199531.P5419283736454593924` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199531 has offset 1).

The definition of A199531 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199531.P10826794399741574040

`ogf((12+24x-4x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A199531.P10826794399741574040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, 24, -4] [1, -4, 6, -4, 1] n

end

end A199531.P10826794399741574040

namespace A199531

/-- `ogf((12+24x-4x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P10826794399741574040.Spec : Prop :=
  ∀ n, P10826794399741574040.a n = A199531 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10826794399741574040.correct : P10826794399741574040.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199531, Nat.add_sub_cancel, A199531.P10826794399741574040.a, A199531.P5419283736454593924.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A199531

/-! ## A199531.P3156276473203519220

`16/3*(n+1)^3+8*(n+1)²-4/3*(n+1)`
-/

namespace A199531.P3156276473203519220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (16 : ℚ) / 3 * ((n + 1) ^ 3 : ℚ) + (8 * (n + 1) ^ 2 : ℚ) - (4 : ℚ) / 3 * (n + 1 : ℚ)

end

end A199531.P3156276473203519220

namespace A199531

/-- `16/3*(n+1)^3+8*(n+1)²-4/3*(n+1)` -/
def P3156276473203519220.Spec : Prop :=
  ∀ n, P3156276473203519220.a n = (A199531 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P3156276473203519220.correct : P3156276473203519220.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A199531, Nat.add_sub_cancel, A199531.P3156276473203519220.a, A199531.P5419283736454593924.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A199531, Nat.add_sub_cancel, A199531.P3156276473203519220.a, A199531.P5419283736454593924.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199531

/-! ## A199531.P5419283736454593924

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=12, a(1)=72, a(2)=212, a(3)=464`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199531

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P5419283736454593924.Spec : Prop :=
  ∀ n, P5419283736454593924.a n = A199531 (n + 1)

theorem P5419283736454593924.correct : P5419283736454593924.Spec := by
  intro n
  simp only [A199531, Nat.add_sub_cancel]

end A199531

/-! ## A199531.P5066333385825208308

`abs(∑[record[xor(n, -4)²-4]])`
-/

namespace A199531.P5066333385825208308
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-4) ^ 2 - 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A199531.P5066333385825208308

namespace A199531

/-- `abs(∑[record[xor(n, -4)²-4]])` -/
def P5066333385825208308.Spec : Prop :=
  ∀ n, P5066333385825208308.a n = A199531 (n + 1)

end A199531

/-! ## A199531.P4013477560199104069

`-∑[or(4, -(4*(n+1))²)]`
-/

namespace A199531.P4013477560199104069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 4 (-((4 * (n + 1)) ^ 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199531.P4013477560199104069

namespace A199531

/-- `-∑[or(4, -(4*(n+1))²)]` -/
def P4013477560199104069.Spec : Prop :=
  ∀ n, P4013477560199104069.a n = A199531 (n + 1)

end A199531

/-! ## A199531.P14100960377340215881

`-∑[xor(4, -(4*(n+1))²)]`
-/

namespace A199531.P14100960377340215881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (-((4 * (n + 1)) ^ 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199531.P14100960377340215881

namespace A199531

/-- `-∑[xor(4, -(4*(n+1))²)]` -/
def P14100960377340215881.Spec : Prop :=
  ∀ n, P14100960377340215881.a n = A199531 (n + 1)

end A199531

/-! ## A199531.P8760380833272567270

`-∑[-record[xor(n, -4)²-4]]`
-/

namespace A199531.P8760380833272567270
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-4) ^ 2 - 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199531.P8760380833272567270

namespace A199531

/-- `-∑[-record[xor(n, -4)²-4]]` -/
def P8760380833272567270.Spec : Prop :=
  ∀ n, P8760380833272567270.a n = A199531 (n + 1)

end A199531

/-! ## A199531.P10083327724091542128

`lcm(2, ∑[4-(4*(n+1))^2])`
-/

namespace A199531.P10083327724091542128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - ((4 * (n + 1)) ^ 2 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199531.P10083327724091542128

namespace A199531

/-- `lcm(2, ∑[4-(4*(n+1))^2])` -/
def P10083327724091542128.Spec : Prop :=
  ∀ n, (P10083327724091542128.a n : ℤ) = A199531 (n + 1)

end A199531

/-! ## A199531.P6933487414747364815

`4*∑[∑[record[lcm(4, n+1)]]-1]`
-/

namespace A199531.P6933487414747364815
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199531.P6933487414747364815

namespace A199531

/-- `4*∑[∑[record[lcm(4, n+1)]]-1]` -/
def P6933487414747364815.Spec : Prop :=
  ∀ n, P6933487414747364815.a n = A199531 (n + 1)

end A199531

/-! ## A199531.P1666905112614912334

`4*∑[lcm(2*n+1, 2*n+3)]`
-/

namespace A199531.P1666905112614912334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 * n + 1) (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199531.P1666905112614912334

namespace A199531

/-- `4*∑[lcm(2*n+1, 2*n+3)]` -/
def P1666905112614912334.Spec : Prop :=
  ∀ n, (P1666905112614912334.a n : ℤ) = A199531 (n + 1)

end A199531

/-! ## A199531.P9723259886659737961

`4*(C(2*(n+1)+2, 3)-(n+1))`
-/

namespace A199531.P9723259886659737961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((Nat.choose (2 * (n + 1) + 2) 3 : ℤ) - (n + 1 : ℤ))

end

end A199531.P9723259886659737961

namespace A199531

/-- `4*(C(2*(n+1)+2, 3)-(n+1))` -/
def P9723259886659737961.Spec : Prop :=
  ∀ n, P9723259886659737961.a n = A199531 (n + 1)

end A199531

/-! ## A199531.P6286576488886549988

`4*A268484(n)`
-/

namespace A199531.P6286576488886549988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A268484 n

end

end A199531.P6286576488886549988

namespace A199531

/-- `4*A268484(n)` -/
def P6286576488886549988.Spec : Prop :=
  ∀ n, P6286576488886549988.a n = A199531 (n + 1)

end A199531

/-! ## A199531.P2142491355726005105

`2*(A162540(n)+1)`
-/

namespace A199531.P2142491355726005105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A162540 n + 1)

end

end A199531.P2142491355726005105

namespace A199531

/-- `2*(A162540(n)+1)` -/
def P2142491355726005105.Spec : Prop :=
  ∀ n, P2142491355726005105.a n = A199531 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2142491355726005105.correct : P2142491355726005105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199531] [A199531.P2142491355726005105.a, A199531.P5419283736454593924.a] [A162540, A162540.P13395131758421197773.a]

end A199531

/-! ## A199531.P11740289840364679924

`∑[A157913(n+1)]/4`
-/

namespace A199531.P11740289840364679924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157913 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4

end

end A199531.P11740289840364679924

namespace A199531

/-- `∑[A157913(n+1)]/4` -/
def P11740289840364679924.Spec : Prop :=
  ∀ n, P11740289840364679924.a n = (A199531 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11740289840364679924.correct : P11740289840364679924.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199531] [A199531.P11740289840364679924.f1, A199531.P11740289840364679924.a, A199531.P5419283736454593924.a] [A157913, A157913.P9302126423739827390.a]

end A199531

/-! ## A199531.P10904746655064629074

`4*∑[A000466(n+1)]`
-/

namespace A199531.P10904746655064629074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000466 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199531.P10904746655064629074

namespace A199531

/-- `4*∑[A000466(n+1)]` -/
def P10904746655064629074.Spec : Prop :=
  ∀ n, P10904746655064629074.a n = A199531 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10904746655064629074.correct : P10904746655064629074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199531] [A199531.P10904746655064629074.f1, A199531.P10904746655064629074.a, A199531.P5419283736454593924.a] [A000466, A000466.P5626493666969552810.a]

end A199531

/-!
# A199532: Number of -n..n arrays x(0..4) of 5 elements with zero sum and no two consecutive zero elements.

The programs for A199532, the canonical program `A199532.P16004006473095793087` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199532 has offset 1).

The definition of A199532 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199532.P10197811637070199626

`ogf((32+160x+44x^2-6x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A199532.P10197811637070199626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [32, 160, 44, -6] [1, -5, 10, -10, 5, -1] n

end

end A199532.P10197811637070199626

namespace A199532

/-- `ogf((32+160x+44x^2-6x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P10197811637070199626.Spec : Prop :=
  ∀ n, P10197811637070199626.a n = A199532 (n + 1)

end A199532

/-! ## A199532.P16004006473095793087

`115/12*(n+1)^4+115/6*(n+1)^3+41/12*(n+1)²-1/6*(n+1)`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199532

/-- `115/12*(n+1)^4+115/6*(n+1)^3+41/12*(n+1)²-1/6*(n+1)` -/
def P16004006473095793087.Spec : Prop :=
  ∀ n, P16004006473095793087.a n = (A199532 (n + 1) : ℚ)

end A199532

/-! ## A199532.P4770609229290524316

`A199530(A167499(n+3))`
-/

namespace A199532.P4770609229290524316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199530 (A167499 (n + 3)).toNat

end

end A199532.P4770609229290524316

namespace A199532

/-- `A199530(A167499(n+3))` -/
def P4770609229290524316.Spec : Prop :=
  ∀ n, P4770609229290524316.a n = A199532 (n + 1)

end A199532

/-!
# A199533: Number of -n..n arrays x(0..5) of 6 elements with zero sum and no two consecutive zero elements.

The programs for A199533, the canonical program `A199533.P511113404706279730` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199533 has offset 1).

The definition of A199533 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199533.P511113404706279730

`88/5*(n+1)^5+44*(n+1)^4+58/3*(n+1)^3-3*(n+1)²+31/15*(n+1)`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199533

/-- `88/5*(n+1)^5+44*(n+1)^4+58/3*(n+1)^3-3*(n+1)²+31/15*(n+1)` -/
def P511113404706279730.Spec : Prop :=
  ∀ n, P511113404706279730.a n = (A199533 (n + 1) : ℚ)

end A199533

/-! ## A199533.P17839595419510265943

`A199530(A167499(n+4)+1)`
-/

namespace A199533.P17839595419510265943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199530 (A167499 (n + 4) + 1).toNat

end

end A199533.P17839595419510265943

namespace A199533

/-- `A199530(A167499(n+4)+1)` -/
def P17839595419510265943.Spec : Prop :=
  ∀ n, P17839595419510265943.a n = A199533 (n + 1)

end A199533

/-!
# A199534: Number of -n..n arrays x(0..6) of 7 elements with zero sum and no two consecutive zero elements.

The programs for A199534, there is no canonical definition to state claims against.
-/

/-! ## A199534.P10568607535663322214

`A199530(A167499(n+5)+2)`
-/

namespace A199534.P10568607535663322214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199530 (A167499 (n + 5) + 2).toNat

end

end A199534.P10568607535663322214

/-!
# A199535: Clark Kimberling's even first column Stolarsky array read by antidiagonals.

The programs for A199535, there is no canonical definition to state claims against.
-/

/-! ## A199535.P11441282025692390931

`A178798(A305551(n))+A035513(n+1)`
-/

namespace A199535.P11441282025692390931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178798 (A305551 n).toNat + A035513 (n + 1)

end

end A199535.P11441282025692390931

/-! ## A199535.P14238739465024836810

`xor(A035513(n+1), A046268(A046268(n)))`
-/

namespace A199535.P14238739465024836810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A035513 (n + 1)) (A046268 (A046268 n).toNat)

end

end A199535.P14238739465024836810

/-! ## A199535.P10797783894037256172

`A113428(A323655(n+2))+A035513(n+1)`
-/

namespace A199535.P10797783894037256172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113428 (A323655 (n + 2)).toNat + A035513 (n + 1)

end

end A199535.P10797783894037256172

/-! ## A199535.P1402302191143444065

`xor(A035513(n+1), A096994(A046739(n+1)))`
-/

namespace A199535.P1402302191143444065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A035513 (n + 1)) (A096994 (A046739 (n + 1)).toNat)

end

end A199535.P1402302191143444065

/-!
# A199536: The first column in Clark Kimberling's even first column Stolarsky array (beginning column count at 1).

The programs for A199536, the canonical program `A199536.P8153872408465699561` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199536 has offset 1).

The definition of A199536 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199536.P1982578423605405794

`A004275(ceil(∑[ϕ^(n%2)]))`
-/

namespace A199536.P1982578423605405794
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉.toNat

end

end A199536.P1982578423605405794

namespace A199536

/-- `A004275(ceil(∑[ϕ^(n%2)]))` -/
def P1982578423605405794.Spec : Prop :=
  ∀ n, P1982578423605405794.a n = A199536 (n + 1)

end A199536

/-! ## A199536.P7369974859744599839

`A004277(ceil(∑[ϕ^and(1, n)])-1)`
-/

namespace A199536.P7369974859744599839
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio ^ Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (⌈∑ j ∈ Finset.range (n + 1), f1 j⌉ - 1).toNat

end

end A199536.P7369974859744599839

namespace A199536

/-- `A004277(ceil(∑[ϕ^and(1, n)])-1)` -/
def P7369974859744599839.Spec : Prop :=
  ∀ n, P7369974859744599839.a n = A199536 (n + 1)

end A199536

/-! ## A199536.P8153872408465699561

`eq[1, A214211((2*n)%(n+2))]+n+1`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A199536

/-- `eq[1, A214211((2*n)%(n+2))]+n+1` -/
def P8153872408465699561.Spec : Prop :=
  ∀ n, (P8153872408465699561.a n : ℤ) = A199536 (n + 1)

theorem P8153872408465699561.correct : P8153872408465699561.Spec := by
  intro n
  simp only [A199536, Nat.add_sub_cancel]

end A199536

/-! ## A199536.P9870062303256517561

`record[A103517(n)%A022414(n)]`
-/

namespace A199536.P9870062303256517561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A103517 n) (A022414 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199536.P9870062303256517561

namespace A199536

/-- `record[A103517(n)%A022414(n)]` -/
def P9870062303256517561.Spec : Prop :=
  ∀ n, P9870062303256517561.a n = A199536 (n + 1)

end A199536

/-! ## A199536.P860881350612727258

`A103517(record[lcm(n, A014677(n))])`
-/

namespace A199536.P860881350612727258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A014677 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A199536.P860881350612727258

namespace A199536

/-- `A103517(record[lcm(n, A014677(n))])` -/
def P860881350612727258.Spec : Prop :=
  ∀ n, P860881350612727258.a n = A199536 (n + 1)

end A199536

/-! ## A199536.P598208901320531257

`comp[A003623(n+1)]+comp[A047924(n)-2]+1`
-/

namespace A199536.P598208901320531257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003623 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047924 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + 1)

end

end A199536.P598208901320531257

namespace A199536

/-- `comp[A003623(n+1)]+comp[A047924(n)-2]+1` -/
def P598208901320531257.Spec : Prop :=
  ∀ n, (P598208901320531257.a n : ℤ) = A199536 (n + 1)

end A199536

/-! ## A199536.P15115914058292045678

`A065033(n)+A022342(A188435(n+1))`
-/

namespace A199536.P15115914058292045678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 n + A022342 (A188435 (n + 1)).toNat

end

end A199536.P15115914058292045678

namespace A199536

/-- `A065033(n)+A022342(A188435(n+1))` -/
def P15115914058292045678.Spec : Prop :=
  ∀ n, P15115914058292045678.a n = A199536 (n + 1)

end A199536

/-! ## A199536.P15661270227288222168

`record[A014677(n)*A103517(n)*A014677(n)]`
-/

namespace A199536.P15661270227288222168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014677 n * A103517 n * A014677 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199536.P15661270227288222168

namespace A199536

/-- `record[A014677(n)*A103517(n)*A014677(n)]` -/
def P15661270227288222168.Spec : Prop :=
  ∀ n, P15661270227288222168.a n = A199536 (n + 1)

end A199536

/-! ## A199536.P2098591570619979792

`A028310(2*(A188435(n+1)-1))`
-/

namespace A199536.P2098591570619979792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (2 * (A188435 (n + 1) - 1)).toNat

end

end A199536.P2098591570619979792

namespace A199536

/-- `A028310(2*(A188435(n+1)-1))` -/
def P2098591570619979792.Spec : Prop :=
  ∀ n, P2098591570619979792.a n = A199536 (n + 1)

end A199536

/-! ## A199536.P4249903427540229611

`floor(∑[ϕ^and(1, n)])*A000122(n²)`
-/

namespace A199536.P4249903427540229611
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio ^ Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋ * A000122 (n ^ 2)

end

end A199536.P4249903427540229611

namespace A199536

/-- `floor(∑[ϕ^and(1, n)])*A000122(n²)` -/
def P4249903427540229611.Spec : Prop :=
  ∀ n, P4249903427540229611.a n = A199536 (n + 1)

end A199536

/-!
# A199537: The second column in Clark Kimberling's even first column Stolarsky array (beginning column count at 1).

The programs for A199537, there is no canonical definition to state claims against.
-/

/-! ## A199537.P572701788818630452

`A004276(A285678(n+1)+1-n)`
-/

namespace A199537.P572701788818630452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004276 (A285678 (n + 1) + (1 - (n : ℤ))).toNat

end

end A199537.P572701788818630452

/-! ## A199537.P12023279432421224828

`2*A285678(1+n)-A062545(n)`
-/

namespace A199537.P12023279432421224828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A285678 (1 + n) - A062545 n

end

end A199537.P12023279432421224828

/-! ## A199537.P4483566208330385369

`A004277(A285678(n+1))-A062545(n)`
-/

namespace A199537.P4483566208330385369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A285678 (n + 1)).toNat - A062545 n

end

end A199537.P4483566208330385369

/-! ## A199537.P5237658803344238263

`record[A000201(n+1)*A001468(A005206(n))+1]`
-/

namespace A199537.P5237658803344238263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (n + 1) * A001468 (A005206 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199537.P5237658803344238263

/-! ## A199537.P11343138151240646604

`A004274(record[A099267(n+1)*A188433(n+1)])`
-/

namespace A199537.P11343138151240646604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099267 (n + 1) * A188433 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004274 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A199537.P11343138151240646604

/-! ## A199537.P7387358019809456093

`A026356(A188435(n+1))+A022342(A065033(n))`
-/

namespace A199537.P7387358019809456093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026356 (A188435 (n + 1)).toNat + A022342 (A065033 n).toNat

end

end A199537.P7387358019809456093

/-! ## A199537.P9703200996859740093

`A005843(A285678(n+1))%A005408(A005408(n))+2*n`
-/

namespace A199537.P9703200996859740093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005843 (A285678 (n + 1)).toNat) (A005408 (A005408 n).toNat) + (2 * n : ℤ)

end

end A199537.P9703200996859740093

/-!
# A199538: Beginning row count at 1, the index of the row which contains n in Clark Kimberling's even first column Stolarsky array.

The programs for A199538, there is no canonical definition to state claims against.
-/

/-! ## A199538.P11124427898519194243

`A167404(∑[n]+1)-Δ[A025468(n)]`
-/

namespace A199538.P11124427898519194243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025468 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167404 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - (f2 (n + 1) - f2 n)

end

end A199538.P11124427898519194243

/-! ## A199538.P1555961010608491065

`A167404(∑[n]+1)-Δ[A044940(n+1)]`
-/

namespace A199538.P1555961010608491065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167404 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - (f2 (n + 1) - f2 n)

end

end A199538.P1555961010608491065

/-! ## A199538.P14165339008883989724

`A003603(n+1)-A162782(A003592(n+1))`
-/

namespace A199538.P14165339008883989724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003603 (n + 1) - A162782 (A003592 (n + 1)).toNat

end

end A199538.P14165339008883989724

/-! ## A199538.P14952282698863303676

`A000190(A348976(n+2))*A331953(A344592(n+1))`
-/

namespace A199538.P14952282698863303676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000190 (A348976 (n + 2)).toNat * A331953 (A344592 (n + 1)).toNat

end

end A199538.P14952282698863303676

/-! ## A199538.P7853433926105731970

`A214973(n+1)+A056980(A055403(n))`
-/

namespace A199538.P7853433926105731970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214973 (n + 1) + A056980 (A055403 n).toNat

end

end A199538.P7853433926105731970

/-!
# A199539: Beginning column count at 1, the index of the column which contains n in Clark Kimberling's even first column Stolarsky array.

The programs for A199539, there is no canonical definition to state claims against.
-/

/-! ## A199539.P6098820914136626269

`A374706(2*A244779(n+1))`
-/

namespace A199539.P6098820914136626269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374706 (2 * A244779 (n + 1)).toNat

end

end A199539.P6098820914136626269

/-! ## A199539.P1746355986782510541

`A097944(Δ[A032841(n+1)]²)`
-/

namespace A199539.P1746355986782510541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032841 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097944 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A199539.P1746355986782510541

/-! ## A199539.P18129325651550679962

`gcd(A120947(n+1), A320356(n+1))`
-/

namespace A199539.P18129325651550679962
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A120947 (n + 1)) (A320356 (n + 1))

end

end A199539.P18129325651550679962

/-! ## A199539.P18238117008871069065

`gcd(Δ[A155264(n+4)], A072061(n+1))`
-/

namespace A199539.P18238117008871069065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155264 (n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A072061 (n + 1))

end

end A199539.P18238117008871069065

/-! ## A199539.P10137722285815319733

`A000688(A193641(n+1)+A000045(n))`
-/

namespace A199539.P10137722285815319733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000688 (A193641 (n + 1) + A000045 n).toNat

end

end A199539.P10137722285815319733

/-!
# A199540: Expansion 1/(1-x^2*cotan(x)) = Sum_{n>=0} a(n)*x^n/(n)!^2.

The programs for A199540, there is no canonical definition to state claims against.
-/

/-! ## A199540.P1069017111115936558

`A002866(n)/A274266(A332300(n))`
-/

namespace A199540.P1069017111115936558
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002866 n : ℚ) / (A274266 (A332300 n).toNat : ℚ)

end

end A199540.P1069017111115936558

/-! ## A199540.P9352746713869918255

`A002129(C(A063834(n), A169894(n)))`
-/

namespace A199540.P9352746713869918255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002129 (Nat.choose (A063834 n).toNat (A169894 n).toNat)

end

end A199540.P9352746713869918255

/-!
# A199543: G.f.: A(x) = Sum_{n>=0} x^n * A(x)^(n*(n+1)/2) * (1 - A(x)^(n+1))/(1 - A(x)).

The programs for A199543, there is no canonical definition to state claims against.
-/

/-! ## A199543.P287401512723390849

`A219642(A275912(n))`
-/

namespace A199543.P287401512723390849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219642 (A275912 n).toNat

end

end A199543.P287401512723390849

/-!
# A199544: G.f.: A(x) = Sum_{n>=0} x^n * A(x)^(n^2) * (1 - A(x)^(2*n+1))/(1 - A(x)).

The programs for A199544, there is no canonical definition to state claims against.
-/

/-! ## A199544.P15248703351553486645

`A052414(A120972(n+1))+1`
-/

namespace A199544.P15248703351553486645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052414 (A120972 (n + 1)).toNat + 1

end

end A199544.P15248703351553486645

/-!
# A199545: Sorted number of vertices of distinct solutions in the mix of regular convex polyhedra.

The programs for A199545, there is no canonical definition to state claims against.
-/

/-! ## A199545.P15785489736618112978

`24*A333939(A333960(n+1))`
-/

namespace A199545.P15785489736618112978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  24 * A333939 (A333960 (n + 1)).toNat

end

end A199545.P15785489736618112978

/-! ## A199545.P18376420730520478503

`∑[A335452(A372025(2*(n+3)))]`
-/

namespace A199545.P18376420730520478503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335452 (A372025 (2 * (n + 3))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199545.P18376420730520478503

/-! ## A199545.P17203849454763576082

`12*A073256(A187829(2*n+1))`
-/

namespace A199545.P17203849454763576082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A073256 (A187829 (2 * n + 1)).toNat

end

end A199545.P17203849454763576082

/-!
# A199546: Sorted number of edges of distinct solutions in the mix of regular convex polyhedra.

The programs for A199546, there is no canonical definition to state claims against.
-/

/-! ## A199546.P4285306241361936054

`A199549(1+n)/4`
-/

namespace A199546.P4285306241361936054
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199549 (1 + n) : ℚ) / 4

end

end A199546.P4285306241361936054

/-! ## A199546.P11887534242848480027

`A110962(A199549(n+1))`
-/

namespace A199546.P11887534242848480027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110962 (A199549 (n + 1)).toNat

end

end A199546.P11887534242848480027

/-! ## A199546.P2934408099182723539

`A002265(A199549(n+1))`
-/

namespace A199546.P2934408099182723539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A199549 (n + 1)).toNat

end

end A199546.P2934408099182723539

/-! ## A199546.P11186259584080490653

`A008621(A199549(n+1)-1)`
-/

namespace A199546.P11186259584080490653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A199549 (n + 1) - 1).toNat

end

end A199546.P11186259584080490653

/-!
# A199548: G.f. satisfies: A(x) = Sum_{n>=0} x^n * (1 - A(x)^(2*n+1))/(1 - A(x)).

The programs for A199548, there is no canonical definition to state claims against.
-/

/-! ## A199548.P8580479583522357268

`A256424((n+3)*a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A199548.P8580479583522357268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A256424 ((n + 3 : ℤ) * a (n - 1)).toNat

end

end A199548.P8580479583522357268

/-!
# A199549: Sorted number of sizes of the automorphism groups of distinct solutions in the mix of regular convex polyhedra.

The programs for A199549, there is no canonical definition to state claims against.
-/

/-! ## A199549.P17816530981349630831

`4*A199546(n+1)`
-/

namespace A199549.P17816530981349630831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A199546 (n + 1)

end

end A199549.P17816530981349630831

/-! ## A199549.P13603009817632525465

`A008574(A199546(n+1))`
-/

namespace A199549.P13603009817632525465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A199546 (n + 1)).toNat

end

end A199549.P13603009817632525465

/-! ## A199549.P380793687149645864

`A004277(A199546(n+1)+A199546(n+1))`
-/

namespace A199549.P380793687149645864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A199546 (n + 1) + A199546 (n + 1)).toNat

end

end A199549.P380793687149645864

/-! ## A199549.P13048995469234850026

`A163300(A199546(n+1)+A199546(n+1))`
-/

namespace A199549.P13048995469234850026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163300 (A199546 (n + 1) + A199546 (n + 1)).toNat

end

end A199549.P13048995469234850026

/-! ## A199549.P16732585547306461393

`A315793(A199546(n+1)%A199808(n+1))`
-/

namespace A199549.P16732585547306461393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315793 (Int.tmod (A199546 (n + 1)) (A199808 (n + 1))).toNat

end

end A199549.P16732585547306461393

/-!
# A199552: a(n) = 4*8^n + 1.

The programs for A199552, the canonical program `A199552.P5501455736984969006` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199552 has offset 0).

The definition of A199552 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*8^n+1` (program `A199552.P5501455736984969006`, by `A199552.P5501455736984969006.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199552.P5501455736984969006

`4*8^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199552

/-- `4*8^n+1` -/
def P5501455736984969006.Spec : Prop :=
  ∀ n, (P5501455736984969006.a n : ℤ) = A199552 n

theorem P5501455736984969006.correct : P5501455736984969006.Spec := by
  intro n
  simp only [A199552]

end A199552

/-! ## A199552.P14092903459854601772

`ogf((5-12x)/(1-9x+8x^2))`
-/

namespace A199552.P14092903459854601772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -12] [1, -9, 8] n

end

end A199552.P14092903459854601772

namespace A199552

/-- `ogf((5-12x)/(1-9x+8x^2))` -/
def P14092903459854601772.Spec : Prop :=
  ∀ n, P14092903459854601772.a n = A199552 n

/-- Found by the tactic `generating_function`. -/
theorem P14092903459854601772.correct : P14092903459854601772.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199552, Nat.add_sub_cancel, A199552.P14092903459854601772.a, A199552.P5501455736984969006.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199552

/-! ## A199552.P8056140239123346807

`8*a(n-1)-7` with `a(0)=5`
-/

namespace A199552.P8056140239123346807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  8 * a (n - 1) - 7

end

end A199552.P8056140239123346807

namespace A199552

/-- `8*a(n-1)-7` -/
def P8056140239123346807.Spec : Prop :=
  ∀ n, P8056140239123346807.a n = A199552 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8056140239123346807.correct : P8056140239123346807.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199552, Nat.add_sub_cancel, A199552.P8056140239123346807.a, A199552.P5501455736984969006.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199552, Nat.add_sub_cancel, A199552.P8056140239123346807.a, A199552.P5501455736984969006.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199552

/-! ## A199552.P3674902659540595616

`or(1, 4*8^n)`
-/

namespace A199552.P3674902659540595616
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (4 * 8 ^ n)

end

end A199552.P3674902659540595616

namespace A199552

/-- `or(1, 4*8^n)` -/
def P3674902659540595616.Spec : Prop :=
  ∀ n, (P3674902659540595616.a n : ℤ) = A199552 n

end A199552

/-! ## A199552.P3519218195644714490

`xor(1, 4*8^n)`
-/

namespace A199552.P3519218195644714490
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (4 * 8 ^ n)

end

end A199552.P3519218195644714490

namespace A199552

/-- `xor(1, 4*8^n)` -/
def P3519218195644714490.Spec : Prop :=
  ∀ n, (P3519218195644714490.a n : ℤ) = A199552 n

end A199552

/-! ## A199552.P10960490025743098172

`lcm(8, a(n-1))-7` with `a(0)=5`
-/

namespace A199552.P10960490025743098172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  (Int.lcm 8 (a (n - 1)) : ℤ) - 7

end

end A199552.P10960490025743098172

namespace A199552

/-- `lcm(8, a(n-1))-7` -/
def P10960490025743098172.Spec : Prop :=
  ∀ n, P10960490025743098172.a n = A199552 n

end A199552

/-! ## A199552.P10435070938812012492

`A020737(3*n)`
-/

namespace A199552.P10435070938812012492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020737 (3 * n)

end

end A199552.P10435070938812012492

namespace A199552

/-- `A020737(3*n)` -/
def P10435070938812012492.Spec : Prop :=
  ∀ n, P10435070938812012492.a n = A199552 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10435070938812012492.correct : P10435070938812012492.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199552] [A199552.P10435070938812012492.a, A199552.P5501455736984969006.a] [A020737, A020737.P8756672290686718691.a]

end A199552

/-! ## A199552.P17253164748204765536

`A048578(3*n+1)`
-/

namespace A199552.P17253164748204765536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048578 (3 * n + 1)

end

end A199552.P17253164748204765536

namespace A199552

/-- `A048578(3*n+1)` -/
def P17253164748204765536.Spec : Prop :=
  ∀ n, P17253164748204765536.a n = A199552 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17253164748204765536.correct : P17253164748204765536.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199552] [A199552.P17253164748204765536.a, A199552.P5501455736984969006.a] [A048578, A048578.P13686089786535013419.a]

end A199552

/-! ## A199552.P12788746717583603238

`A094373(3*(n+1))`
-/

namespace A199552.P12788746717583603238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094373 (3 * (n + 1))

end

end A199552.P12788746717583603238

namespace A199552

/-- `A094373(3*(n+1))` -/
def P12788746717583603238.Spec : Prop :=
  ∀ n, P12788746717583603238.a n = A199552 n

end A199552

/-! ## A199552.P18156277048117287705

`A127904(3*(n+1))`
-/

namespace A199552.P18156277048117287705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127904 (3 * (n + 1))

end

end A199552.P18156277048117287705

namespace A199552

/-- `A127904(3*(n+1))` -/
def P18156277048117287705.Spec : Prop :=
  ∀ n, P18156277048117287705.a n = A199552 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18156277048117287705.correct : P18156277048117287705.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199552] [A199552.P18156277048117287705.a, A199552.P5501455736984969006.a] [A127904, A127904.P13798271488026204075.a]

end A199552

/-! ## A199552.P5945590898788993478

`A143096(3*(n+1))`
-/

namespace A199552.P5945590898788993478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143096 (3 * (n + 1))

end

end A199552.P5945590898788993478

namespace A199552

/-- `A143096(3*(n+1))` -/
def P5945590898788993478.Spec : Prop :=
  ∀ n, P5945590898788993478.a n = A199552 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5945590898788993478.correct : P5945590898788993478.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199552] [A199552.P5945590898788993478.a, A199552.P5501455736984969006.a] [A143096, A143096.P18196558353757811506.a]

end A199552

/-! ## A199552.P16398943892783428594

`A000051(3*n+2)`
-/

namespace A199552.P16398943892783428594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (3 * n + 2)

end

end A199552.P16398943892783428594

namespace A199552

/-- `A000051(3*n+2)` -/
def P16398943892783428594.Spec : Prop :=
  ∀ n, P16398943892783428594.a n = A199552 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16398943892783428594.correct : P16398943892783428594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199552] [A199552.P16398943892783428594.a, A199552.P5501455736984969006.a] [A000051, A000051.P14067217022188782580.a]

end A199552

/-! ## A199552.P15211837114373660039

`A083318(3*n+2)`
-/

namespace A199552.P15211837114373660039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083318 (3 * n + 2)

end

end A199552.P15211837114373660039

namespace A199552

/-- `A083318(3*n+2)` -/
def P15211837114373660039.Spec : Prop :=
  ∀ n, P15211837114373660039.a n = A199552 n

end A199552

/-! ## A199552.P6740018019985981753

`A228693(6*(n+1))`
-/

namespace A199552.P6740018019985981753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228693 (6 * (n + 1))

end

end A199552.P6740018019985981753

namespace A199552

/-- `A228693(6*(n+1))` -/
def P6740018019985981753.Spec : Prop :=
  ∀ n, P6740018019985981753.a n = A199552 n

end A199552

/-! ## A199552.P5688063201757491998

`A240277(3*n+4)`
-/

namespace A199552.P5688063201757491998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240277 (3 * n + 4)

end

end A199552.P5688063201757491998

namespace A199552

/-- `A240277(3*n+4)` -/
def P5688063201757491998.Spec : Prop :=
  ∀ n, P5688063201757491998.a n = A199552 n

end A199552

/-! ## A199552.P357191005187142912

`A086341(6*n+3)`
-/

namespace A199552.P357191005187142912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086341 (6 * n + 3)

end

end A199552.P357191005187142912

namespace A199552

/-- `A086341(6*n+3)` -/
def P357191005187142912.Spec : Prop :=
  ∀ n, P357191005187142912.a n = A199552 n

end A199552

/-! ## A199552.P14127768381522020481

`A209721(6*n+3)`
-/

namespace A199552.P14127768381522020481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209721 (6 * n + 3)

end

end A199552.P14127768381522020481

namespace A199552

/-- `A209721(6*n+3)` -/
def P14127768381522020481.Spec : Prop :=
  ∀ n, P14127768381522020481.a n = A199552 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14127768381522020481.correct : P14127768381522020481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199552] [A199552.P14127768381522020481.a, A199552.P5501455736984969006.a] [A209721, A209721.P2895894640332789596.a]

end A199552

/-! ## A199552.P17661782035511245364

`A051032(A016957(n))`
-/

namespace A199552.P17661782035511245364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051032 (A016957 n).toNat

end

end A199552.P17661782035511245364

namespace A199552

/-- `A051032(A016957(n))` -/
def P17661782035511245364.Spec : Prop :=
  ∀ n, P17661782035511245364.a n = A199552 n

end A199552

/-! ## A199552.P14086045558686220678

`A056008(A016933(n))`
-/

namespace A199552.P14086045558686220678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056008 (A016933 n).toNat

end

end A199552.P14086045558686220678

namespace A199552

/-- `A056008(A016933(n))` -/
def P14086045558686220678.Spec : Prop :=
  ∀ n, P14086045558686220678.a n = A199552 n

end A199552

/-! ## A199552.P1324547426743904130

`A107684(A017221(n))`
-/

namespace A199552.P1324547426743904130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107684 (A017221 n).toNat

end

end A199552.P1324547426743904130

namespace A199552

/-- `A107684(A017221(n))` -/
def P1324547426743904130.Spec : Prop :=
  ∀ n, P1324547426743904130.a n = A199552 n

end A199552

/-!
# A199553: a(n) = 5*8^n+1.

The programs for A199553, the canonical program `A199553.P16257106348078318879` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199553 has offset 0).

The definition of A199553 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*8^n+1` (program `A199553.P16257106348078318879`, by `A199553.P16257106348078318879.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199553.P16257106348078318879

`5*8^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199553

/-- `5*8^n+1` -/
def P16257106348078318879.Spec : Prop :=
  ∀ n, (P16257106348078318879.a n : ℤ) = A199553 n

theorem P16257106348078318879.correct : P16257106348078318879.Spec := by
  intro n
  simp only [A199553]

end A199553

/-! ## A199553.P8076945233014042187

`ogf((6-13x)/(1-9x+8x^2))`
-/

namespace A199553.P8076945233014042187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -13] [1, -9, 8] n

end

end A199553.P8076945233014042187

namespace A199553

/-- `ogf((6-13x)/(1-9x+8x^2))` -/
def P8076945233014042187.Spec : Prop :=
  ∀ n, P8076945233014042187.a n = A199553 n

/-- Found by the tactic `generating_function`. -/
theorem P8076945233014042187.correct : P8076945233014042187.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199553, Nat.add_sub_cancel, A199553.P8076945233014042187.a, A199553.P16257106348078318879.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199553

/-! ## A199553.P18143219737453629339

`8*a(n-1)-7` with `a(0)=6`
-/

namespace A199553.P18143219737453629339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  8 * a (n - 1) - 7

end

end A199553.P18143219737453629339

namespace A199553

/-- `8*a(n-1)-7` -/
def P18143219737453629339.Spec : Prop :=
  ∀ n, P18143219737453629339.a n = A199553 n

/-- Found by the tactic `recursion_induction`. -/
theorem P18143219737453629339.correct : P18143219737453629339.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199553, Nat.add_sub_cancel, A199553.P18143219737453629339.a, A199553.P16257106348078318879.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199553, Nat.add_sub_cancel, A199553.P18143219737453629339.a, A199553.P16257106348078318879.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199553

/-! ## A199553.P9095051425676862407

`abs(xor(5*8^n, -1))`
-/

namespace A199553.P9095051425676862407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (5 * 8 ^ n : ℤ) (-1)|

end

end A199553.P9095051425676862407

namespace A199553

/-- `abs(xor(5*8^n, -1))` -/
def P9095051425676862407.Spec : Prop :=
  ∀ n, P9095051425676862407.a n = A199553 n

end A199553

/-! ## A199553.P9071409054618573851

`-xor(5*8^n, -1)`
-/

namespace A199553.P9071409054618573851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (5 * 8 ^ n : ℤ) (-1)

end

end A199553.P9071409054618573851

namespace A199553

/-- `-xor(5*8^n, -1)` -/
def P9071409054618573851.Spec : Prop :=
  ∀ n, P9071409054618573851.a n = A199553 n

end A199553

/-! ## A199553.P3814670790728431468

`A083575(3*n)`
-/

namespace A199553.P3814670790728431468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083575 (3 * n)

end

end A199553.P3814670790728431468

namespace A199553

/-- `A083575(3*n)` -/
def P3814670790728431468.Spec : Prop :=
  ∀ n, P3814670790728431468.a n = A199553 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3814670790728431468.correct : P3814670790728431468.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199553] [A199553.P3814670790728431468.a, A199553.P16257106348078318879.a] [A083575, A083575.P14884547013397812456.a]

end A199553

/-! ## A199553.P5467806084635786847

`(A199557(n)+1)/2`
-/

namespace A199553.P5467806084635786847
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199557 n + 1 : ℚ) / 2

end

end A199553.P5467806084635786847

namespace A199553

/-- `(A199557(n)+1)/2` -/
def P5467806084635786847.Spec : Prop :=
  ∀ n, P5467806084635786847.a n = (A199553 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5467806084635786847.correct : P5467806084635786847.Spec := by
  intro n
  simp only [A199553, Nat.add_sub_cancel, A199553.P5467806084635786847.a, A199553.P16257106348078318879.a, A199557, A199557.P16269042401603288826.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199553

/-! ## A199553.P5214735552666597936

`(A198857(n)+3)/2`
-/

namespace A199553.P5214735552666597936
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A198857 n + 3 : ℚ) / 2

end

end A199553.P5214735552666597936

namespace A199553

/-- `(A198857(n)+3)/2` -/
def P5214735552666597936.Spec : Prop :=
  ∀ n, P5214735552666597936.a n = (A199553 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5214735552666597936.correct : P5214735552666597936.Spec := by
  intro n
  simp only [A199553, Nat.add_sub_cancel, A199553.P5214735552666597936.a, A199553.P16257106348078318879.a, A198857, A198857.P4050123858771107401.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199553

/-! ## A199553.P9369227971942668133

`Δ[A341905(3*n)+n]`
-/

namespace A199553.P9369227971942668133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341905 (3 * n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199553.P9369227971942668133

namespace A199553

/-- `Δ[A341905(3*n)+n]` -/
def P9369227971942668133.Spec : Prop :=
  ∀ n, P9369227971942668133.a n = A199553 n

end A199553

/-! ## A199553.P8347606056063909084

`(A020714(3*n+1)+2)/2`
-/

namespace A199553.P8347606056063909084
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020714 (3 * n + 1) + 2 : ℚ) / 2

end

end A199553.P8347606056063909084

namespace A199553

/-- `(A020714(3*n+1)+2)/2` -/
def P8347606056063909084.Spec : Prop :=
  ∀ n, P8347606056063909084.a n = (A199553 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8347606056063909084.correct : P8347606056063909084.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199553] [A199553.P8347606056063909084.a, A199553.P16257106348078318879.a] [A020714, A020714.P4672987561035728998.a]

end A199553

/-! ## A199553.P7077304259781914925

`or(A013731(n), A062395(n))`
-/

namespace A199553.P7077304259781914925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A013731 n) (A062395 n)

end

end A199553.P7077304259781914925

namespace A199553

/-- `or(A013731(n), A062395(n))` -/
def P7077304259781914925.Spec : Prop :=
  ∀ n, P7077304259781914925.a n = A199553 n

end A199553

/-! ## A199553.P7785302696461672025

`(A029749(A016969(n)+3*n+1)+2)/2`
-/

namespace A199553.P7785302696461672025
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029749 (A016969 n + (3 * n + 1 : ℤ)).toNat + 2 : ℚ) / 2

end

end A199553.P7785302696461672025

namespace A199553

/-- `(A029749(A016969(n)+3*n+1)+2)/2` -/
def P7785302696461672025.Spec : Prop :=
  ∀ n, P7785302696461672025.a n = (A199553 n : ℚ)

end A199553

/-!
# A199554: a(n) = 6*8^n+1.

The programs for A199554, the canonical program `A199554.P8652109811334265959` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199554 has offset 0).

The definition of A199554 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*8^n+1` (program `A199554.P8652109811334265959`, by `A199554.P8652109811334265959.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199554.P8652109811334265959

`6*8^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199554

/-- `6*8^n+1` -/
def P8652109811334265959.Spec : Prop :=
  ∀ n, (P8652109811334265959.a n : ℤ) = A199554 n

theorem P8652109811334265959.correct : P8652109811334265959.Spec := by
  intro n
  simp only [A199554]

end A199554

/-! ## A199554.P583679503464360014

`ogf((7-14x)/(1-9x+8x^2))`
-/

namespace A199554.P583679503464360014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -14] [1, -9, 8] n

end

end A199554.P583679503464360014

namespace A199554

/-- `ogf((7-14x)/(1-9x+8x^2))` -/
def P583679503464360014.Spec : Prop :=
  ∀ n, P583679503464360014.a n = A199554 n

/-- Found by the tactic `generating_function`. -/
theorem P583679503464360014.correct : P583679503464360014.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199554, Nat.add_sub_cancel, A199554.P583679503464360014.a, A199554.P8652109811334265959.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199554

/-! ## A199554.P9920446686999358114

`8*a(n-1)-7` with `a(0)=7`
-/

namespace A199554.P9920446686999358114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  8 * a (n - 1) - 7

end

end A199554.P9920446686999358114

namespace A199554

/-- `8*a(n-1)-7` -/
def P9920446686999358114.Spec : Prop :=
  ∀ n, P9920446686999358114.a n = A199554 n

/-- Found by the tactic `recursion_induction`. -/
theorem P9920446686999358114.correct : P9920446686999358114.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199554, Nat.add_sub_cancel, A199554.P9920446686999358114.a, A199554.P8652109811334265959.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199554, Nat.add_sub_cancel, A199554.P9920446686999358114.a, A199554.P8652109811334265959.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199554

/-! ## A199554.P6615630400110808529

`7*A083068(n)`
-/

namespace A199554.P6615630400110808529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A083068 n

end

end A199554.P6615630400110808529

namespace A199554

/-- `7*A083068(n)` -/
def P6615630400110808529.Spec : Prop :=
  ∀ n, P6615630400110808529.a n = A199554 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6615630400110808529.correct : P6615630400110808529.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199554] [A199554.P6615630400110808529.a, A199554.P8652109811334265959.a] [A083068, A083068.P6305258557678750166.a]

end A199554

/-! ## A199554.P12178154311029931908

`or(1, 6*8^n)`
-/

namespace A199554.P12178154311029931908
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (6 * 8 ^ n)

end

end A199554.P12178154311029931908

namespace A199554

/-- `or(1, 6*8^n)` -/
def P12178154311029931908.Spec : Prop :=
  ∀ n, (P12178154311029931908.a n : ℤ) = A199554 n

end A199554

/-! ## A199554.P80214361684195613

`xor(1, 6*8^n)`
-/

namespace A199554.P80214361684195613
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (6 * 8 ^ n)

end

end A199554.P80214361684195613

namespace A199554

/-- `xor(1, 6*8^n)` -/
def P80214361684195613.Spec : Prop :=
  ∀ n, (P80214361684195613.a n : ℤ) = A199554 n

end A199554

/-! ## A199554.P313860291578285684

`lcm(8, a(n-1))-7` with `a(0)=7`
-/

namespace A199554.P313860291578285684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  (Int.lcm 8 (a (n - 1)) : ℤ) - 7

end

end A199554.P313860291578285684

namespace A199554

/-- `lcm(8, a(n-1))-7` -/
def P313860291578285684.Spec : Prop :=
  ∀ n, P313860291578285684.a n = A199554 n

end A199554

/-! ## A199554.P13140950956588774171

`∑[7*A083233(n)]`
-/

namespace A199554.P13140950956588774171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A083233 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199554.P13140950956588774171

namespace A199554

/-- `∑[7*A083233(n)]` -/
def P13140950956588774171.Spec : Prop :=
  ∀ n, P13140950956588774171.a n = A199554 n

end A199554

/-! ## A199554.P10928343388145775839

`A103204(3*(n+1))`
-/

namespace A199554.P10928343388145775839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103204 (3 * (n + 1))

end

end A199554.P10928343388145775839

namespace A199554

/-- `A103204(3*(n+1))` -/
def P10928343388145775839.Spec : Prop :=
  ∀ n, P10928343388145775839.a n = A199554 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10928343388145775839.correct : P10928343388145775839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199554] [A199554.P10928343388145775839.a, A199554.P8652109811334265959.a] [A103204, A103204.P2797031779180736580.a]

end A199554

/-! ## A199554.P6297253910631341466

`A181565(3*n+1)`
-/

namespace A199554.P6297253910631341466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181565 (3 * n + 1)

end

end A199554.P6297253910631341466

namespace A199554

/-- `A181565(3*n+1)` -/
def P6297253910631341466.Spec : Prop :=
  ∀ n, P6297253910631341466.a n = A199554 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6297253910631341466.correct : P6297253910631341466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199554] [A199554.P6297253910631341466.a, A199554.P8652109811334265959.a] [A181565, A181565.P8755880695475505405.a]

end A199554

/-! ## A199554.P6841364946924425164

`A004119(3*n+2)`
-/

namespace A199554.P6841364946924425164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004119 (3 * n + 2)

end

end A199554.P6841364946924425164

namespace A199554

/-- `A004119(3*n+2)` -/
def P6841364946924425164.Spec : Prop :=
  ∀ n, P6841364946924425164.a n = A199554 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6841364946924425164.correct : P6841364946924425164.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199554] [A199554.P6841364946924425164.a, A199554.P8652109811334265959.a] [A004119, A004119.P13776656003286862494.a]

end A199554

/-! ## A199554.P2983558908762339420

`7*A299913(2*n+1)`
-/

namespace A199554.P2983558908762339420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A299913 (2 * n + 1)

end

end A199554.P2983558908762339420

namespace A199554

/-- `7*A299913(2*n+1)` -/
def P2983558908762339420.Spec : Prop :=
  ∀ n, P2983558908762339420.a n = A199554 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2983558908762339420.correct : P2983558908762339420.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199554] [A199554.P2983558908762339420.a, A199554.P8652109811334265959.a] [A299913, A299913.P16958885927451333317.a]

end A199554

/-! ## A199554.P11245595890520826704

`A097581(A016957(n))`
-/

namespace A199554.P11245595890520826704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097581 (A016957 n).toNat

end

end A199554.P11245595890520826704

namespace A199554

/-- `A097581(A016957(n))` -/
def P11245595890520826704.Spec : Prop :=
  ∀ n, P11245595890520826704.a n = A199554 n

end A199554

/-! ## A199554.P15745906329399082767

`A245179(A016921(n))`
-/

namespace A199554.P15745906329399082767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245179 (A016921 n).toNat

end

end A199554.P15745906329399082767

namespace A199554

/-- `A245179(A016921(n))` -/
def P15745906329399082767.Spec : Prop :=
  ∀ n, P15745906329399082767.a n = A199554 n

end A199554

/-! ## A199554.P975717095207773637

`A209721(A016897(n)+n)`
-/

namespace A199554.P975717095207773637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209721 (A016897 n + (n : ℤ)).toNat

end

end A199554.P975717095207773637

namespace A199554

/-- `A209721(A016897(n)+n)` -/
def P975717095207773637.Spec : Prop :=
  ∀ n, P975717095207773637.a n = A199554 n

end A199554

/-!
# A199555: a(n) = 7*8^n + 1.

The programs for A199555, the canonical program `A199555.P17485886702437686470` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199555 has offset 0).

The definition of A199555 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7*8^n+1` (program `A199555.P17485886702437686470`, by `A199555.P17485886702437686470.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199555.P17485886702437686470

`7*8^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199555

/-- `7*8^n+1` -/
def P17485886702437686470.Spec : Prop :=
  ∀ n, (P17485886702437686470.a n : ℤ) = A199555 n

theorem P17485886702437686470.correct : P17485886702437686470.Spec := by
  intro n
  simp only [A199555]

end A199555

/-! ## A199555.P3518695434530563409

`ogf((8-15x)/(1-9x+8x^2))`
-/

namespace A199555.P3518695434530563409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -15] [1, -9, 8] n

end

end A199555.P3518695434530563409

namespace A199555

/-- `ogf((8-15x)/(1-9x+8x^2))` -/
def P3518695434530563409.Spec : Prop :=
  ∀ n, P3518695434530563409.a n = A199555 n

/-- Found by the tactic `generating_function`. -/
theorem P3518695434530563409.correct : P3518695434530563409.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199555, Nat.add_sub_cancel, A199555.P3518695434530563409.a, A199555.P17485886702437686470.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199555

/-! ## A199555.P8454762865262914920

`8*a(n-1)-7` with `a(0)=8`
-/

namespace A199555.P8454762865262914920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8] fun n a =>
  8 * a (n - 1) - 7

end

end A199555.P8454762865262914920

namespace A199555

/-- `8*a(n-1)-7` -/
def P8454762865262914920.Spec : Prop :=
  ∀ n, P8454762865262914920.a n = A199555 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8454762865262914920.correct : P8454762865262914920.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199555, Nat.add_sub_cancel, A199555.P8454762865262914920.a, A199555.P17485886702437686470.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199555, Nat.add_sub_cancel, A199555.P8454762865262914920.a, A199555.P17485886702437686470.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199555

/-! ## A199555.P7694531199899119924

`Δ[or(8^n, n)]`
-/

namespace A199555.P7694531199899119924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (8 ^ n) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A199555.P7694531199899119924

namespace A199555

/-- `Δ[or(8^n, n)]` -/
def P7694531199899119924.Spec : Prop :=
  ∀ n, P7694531199899119924.a n = A199555 n

end A199555

/-! ## A199555.P4369882942161771227

`Δ[xor(8^n, n)]`
-/

namespace A199555.P4369882942161771227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (8 ^ n) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A199555.P4369882942161771227

namespace A199555

/-- `Δ[xor(8^n, n)]` -/
def P4369882942161771227.Spec : Prop :=
  ∀ n, P4369882942161771227.a n = A199555 n

end A199555

/-! ## A199555.P7650850969863519425

`Δ[A226201(n)]`
-/

namespace A199555.P7650850969863519425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226201 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199555.P7650850969863519425

namespace A199555

/-- `Δ[A226201(n)]` -/
def P7650850969863519425.Spec : Prop :=
  ∀ n, P7650850969863519425.a n = A199555 n

/-- Found by the tactic `unfold_references`. -/
theorem P7650850969863519425.correct : P7650850969863519425.Spec := by
  intro n
  simp only [A199555, Nat.add_sub_cancel, A199555.P7650850969863519425.f1, A199555.P7650850969863519425.a, A199555.P17485886702437686470.a, A226201, A226201.P14947204726930115796.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199555

/-! ## A199555.P3512209478567480787

`A083686(3*n)`
-/

namespace A199555.P3512209478567480787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083686 (3 * n)

end

end A199555.P3512209478567480787

namespace A199555

/-- `A083686(3*n)` -/
def P3512209478567480787.Spec : Prop :=
  ∀ n, P3512209478567480787.a n = A199555 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3512209478567480787.correct : P3512209478567480787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199555] [A199555.P3512209478567480787.a, A199555.P17485886702437686470.a] [A083686, A083686.P10917686282636666226.a]

end A199555

/-! ## A199555.P4863349317327587837

`Δ[A001018(n)+n]`
-/

namespace A199555.P4863349317327587837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001018 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199555.P4863349317327587837

namespace A199555

/-- `Δ[A001018(n)+n]` -/
def P4863349317327587837.Spec : Prop :=
  ∀ n, P4863349317327587837.a n = A199555 n

/-- Found by the tactic `unfold_references`. -/
theorem P4863349317327587837.correct : P4863349317327587837.Spec := by
  intro n
  simp only [A199555, Nat.add_sub_cancel, A199555.P4863349317327587837.f1, A199555.P4863349317327587837.a, A199555.P17485886702437686470.a, A001018, A001018.P5588564631493008987.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199555

/-! ## A199555.P3762551956924606277

`Δ[record[A094014(n)]+n]`
-/

namespace A199555.P3762551956924606277
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094014 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199555.P3762551956924606277

namespace A199555

/-- `Δ[record[A094014(n)]+n]` -/
def P3762551956924606277.Spec : Prop :=
  ∀ n, P3762551956924606277.a n = A199555 n

end A199555

/-! ## A199555.P5020741375562664527

`Δ[A000079(3*n)+n]`
-/

namespace A199555.P5020741375562664527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (3 * n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199555.P5020741375562664527

namespace A199555

/-- `Δ[A000079(3*n)+n]` -/
def P5020741375562664527.Spec : Prop :=
  ∀ n, P5020741375562664527.a n = A199555 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5020741375562664527.correct : P5020741375562664527.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199555] [A199555.P5020741375562664527.f1, A199555.P5020741375562664527.a, A199555.P17485886702437686470.a] [A000079, A000079.P10855139691139572931.a]

end A199555

/-! ## A199555.P3891461281616732897

`Δ[A000225(3*n)+n]`
-/

namespace A199555.P3891461281616732897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (3 * n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199555.P3891461281616732897

namespace A199555

/-- `Δ[A000225(3*n)+n]` -/
def P3891461281616732897.Spec : Prop :=
  ∀ n, P3891461281616732897.a n = A199555 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3891461281616732897.correct : P3891461281616732897.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199555] [A199555.P3891461281616732897.f1, A199555.P3891461281616732897.a, A199555.P17485886702437686470.a] [A000225, A000225.P6535533121115206393.a]

end A199555

/-! ## A199555.P12736298093025516306

`Δ[A153972(3*n)+n]`
-/

namespace A199555.P12736298093025516306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153972 (3 * n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199555.P12736298093025516306

namespace A199555

/-- `Δ[A153972(3*n)+n]` -/
def P12736298093025516306.Spec : Prop :=
  ∀ n, P12736298093025516306.a n = A199555 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12736298093025516306.correct : P12736298093025516306.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199555] [A199555.P12736298093025516306.f1, A199555.P12736298093025516306.a, A199555.P17485886702437686470.a] [A153972, A153972.P197572763491864962.a]

end A199555

/-! ## A199555.P14929658248984752901

`Δ[A155606(n)-(3^n-n)]`
-/

namespace A199555.P14929658248984752901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155606 n - ((3 ^ n : ℤ) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199555.P14929658248984752901

namespace A199555

/-- `Δ[A155606(n)-(3^n-n)]` -/
def P14929658248984752901.Spec : Prop :=
  ∀ n, P14929658248984752901.a n = A199555 n

/-- Found by the tactic `unfold_references`. -/
theorem P14929658248984752901.correct : P14929658248984752901.Spec := by
  intro n
  simp only [A199555, Nat.add_sub_cancel, A199555.P14929658248984752901.f1, A199555.P14929658248984752901.a, A199555.P17485886702437686470.a, A155606, A155606.P9774463501778138714.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199555

/-!
# A199556: a(n) = 9*8^n + 1.

The programs for A199556, the canonical program `A199556.P14079784976606576389` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199556 has offset 0).

The definition of A199556 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*8^n+1` (program `A199556.P14079784976606576389`, by `A199556.P14079784976606576389.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199556.P14079784976606576389

`9*8^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199556

/-- `9*8^n+1` -/
def P14079784976606576389.Spec : Prop :=
  ∀ n, (P14079784976606576389.a n : ℤ) = A199556 n

theorem P14079784976606576389.correct : P14079784976606576389.Spec := by
  intro n
  simp only [A199556]

end A199556

/-! ## A199556.P10064612626405245067

`ogf((10-17x)/(1-9x+8x^2))`
-/

namespace A199556.P10064612626405245067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, -17] [1, -9, 8] n

end

end A199556.P10064612626405245067

namespace A199556

/-- `ogf((10-17x)/(1-9x+8x^2))` -/
def P10064612626405245067.Spec : Prop :=
  ∀ n, P10064612626405245067.a n = A199556 n

/-- Found by the tactic `generating_function`. -/
theorem P10064612626405245067.correct : P10064612626405245067.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199556, Nat.add_sub_cancel, A199556.P10064612626405245067.a, A199556.P14079784976606576389.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199556

/-! ## A199556.P2263697711654156301

`8*a(n-1)-7` with `a(0)=10`
-/

namespace A199556.P2263697711654156301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10] fun n a =>
  8 * a (n - 1) - 7

end

end A199556.P2263697711654156301

namespace A199556

/-- `8*a(n-1)-7` -/
def P2263697711654156301.Spec : Prop :=
  ∀ n, P2263697711654156301.a n = A199556 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2263697711654156301.correct : P2263697711654156301.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199556, Nat.add_sub_cancel, A199556.P2263697711654156301.a, A199556.P14079784976606576389.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199556, Nat.add_sub_cancel, A199556.P2263697711654156301.a, A199556.P14079784976606576389.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199556

/-! ## A199556.P15371320321865267640

`abs(xor(9*8^n, -1))`
-/

namespace A199556.P15371320321865267640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (9 * 8 ^ n : ℤ) (-1)|

end

end A199556.P15371320321865267640

namespace A199556

/-- `abs(xor(9*8^n, -1))` -/
def P15371320321865267640.Spec : Prop :=
  ∀ n, P15371320321865267640.a n = A199556 n

end A199556

/-! ## A199556.P589995016801187475

`or(8^n+1, 8^(n+1))`
-/

namespace A199556.P589995016801187475
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (8 ^ n + 1) (8 ^ (n + 1))

end

end A199556.P589995016801187475

namespace A199556

/-- `or(8^n+1, 8^(n+1))` -/
def P589995016801187475.Spec : Prop :=
  ∀ n, (P589995016801187475.a n : ℤ) = A199556 n

end A199556

/-! ## A199556.P127811410492390814

`A083705(3*n)`
-/

namespace A199556.P127811410492390814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083705 (3 * n)

end

end A199556.P127811410492390814

namespace A199556

/-- `A083705(3*n)` -/
def P127811410492390814.Spec : Prop :=
  ∀ n, P127811410492390814.a n = A199556 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P127811410492390814.correct : P127811410492390814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199556] [A199556.P127811410492390814.a, A199556.P14079784976606576389.a] [A083705, A083705.P9593566167320411800.a]

end A199556

/-! ## A199556.P17545656789735934338

`Δ[A238276(n)+n]`
-/

namespace A199556.P17545656789735934338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238276 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199556.P17545656789735934338

namespace A199556

/-- `Δ[A238276(n)+n]` -/
def P17545656789735934338.Spec : Prop :=
  ∀ n, P17545656789735934338.a n = A199556 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17545656789735934338.correct : P17545656789735934338.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199556] [A199556.P17545656789735934338.f1, A199556.P17545656789735934338.a, A199556.P14079784976606576389.a] [A238276, A238276.P918627816755112348.a]

end A199556

/-! ## A199556.P725003104192531102

`Δ[n-A165760(n)]`
-/

namespace A199556.P725003104192531102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A165760 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199556.P725003104192531102

namespace A199556

/-- `Δ[n-A165760(n)]` -/
def P725003104192531102.Spec : Prop :=
  ∀ n, P725003104192531102.a n = A199556 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P725003104192531102.correct : P725003104192531102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199556] [A199556.P725003104192531102.f1, A199556.P725003104192531102.a, A199556.P14079784976606576389.a] [A165760, A165760.P7576848393789180957.a]

end A199556

/-! ## A199556.P8607561161148356607

`abs(17-9*(A062395(n)+1))`
-/

namespace A199556.P8607561161148356607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |17 - 9 * (A062395 n + 1)|

end

end A199556.P8607561161148356607

namespace A199556

/-- `abs(17-9*(A062395(n)+1))` -/
def P8607561161148356607.Spec : Prop :=
  ∀ n, P8607561161148356607.a n = A199556 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8607561161148356607.correct : P8607561161148356607.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199556] [A199556.P8607561161148356607.a, A199556.P14079784976606576389.a] [A062395, A062395.P18355041700075076809.a]

end A199556

/-! ## A199556.P7717317598524895402

`ceil(3*A103204(3*n+4)/4)`
-/

namespace A199556.P7717317598524895402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 * A103204 (3 * n + 4) : ℚ) / 4⌉

end

end A199556.P7717317598524895402

namespace A199556

/-- `ceil(3*A103204(3*n+4)/4)` -/
def P7717317598524895402.Spec : Prop :=
  ∀ n, P7717317598524895402.a n = A199556 n

end A199556

/-! ## A199556.P749961474036291093

`xor(A001018(n)+1, A001018(n+1))`
-/

namespace A199556.P749961474036291093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A001018 n + 1) (A001018 (n + 1))

end

end A199556.P749961474036291093

namespace A199556

/-- `xor(A001018(n)+1, A001018(n+1))` -/
def P749961474036291093.Spec : Prop :=
  ∀ n, P749961474036291093.a n = A199556 n

end A199556

/-!
# A199557: a(n) = 10*8^n + 1.

The programs for A199557, the canonical program `A199557.P16269042401603288826` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199557 has offset 0).

The definition of A199557 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*8^n+1` (program `A199557.P16269042401603288826`, by `A199557.P16269042401603288826.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199557.P16269042401603288826

`10*8^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199557

/-- `10*8^n+1` -/
def P16269042401603288826.Spec : Prop :=
  ∀ n, (P16269042401603288826.a n : ℤ) = A199557 n

theorem P16269042401603288826.correct : P16269042401603288826.Spec := by
  intro n
  simp only [A199557]

end A199557

/-! ## A199557.P1045418165435842682

`ogf((11-18x)/(1-9x+8x^2))`
-/

namespace A199557.P1045418165435842682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [11, -18] [1, -9, 8] n

end

end A199557.P1045418165435842682

namespace A199557

/-- `ogf((11-18x)/(1-9x+8x^2))` -/
def P1045418165435842682.Spec : Prop :=
  ∀ n, P1045418165435842682.a n = A199557 n

/-- Found by the tactic `generating_function`. -/
theorem P1045418165435842682.correct : P1045418165435842682.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199557, Nat.add_sub_cancel, A199557.P1045418165435842682.a, A199557.P16269042401603288826.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199557

/-! ## A199557.P16594056022338593731

`8*a(n-1)-7` with `a(0)=11`
-/

namespace A199557.P16594056022338593731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11] fun n a =>
  8 * a (n - 1) - 7

end

end A199557.P16594056022338593731

namespace A199557

/-- `8*a(n-1)-7` -/
def P16594056022338593731.Spec : Prop :=
  ∀ n, P16594056022338593731.a n = A199557 n

/-- Found by the tactic `recursion_induction`. -/
theorem P16594056022338593731.correct : P16594056022338593731.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199557, Nat.add_sub_cancel, A199557.P16594056022338593731.a, A199557.P16269042401603288826.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199557, Nat.add_sub_cancel, A199557.P16594056022338593731.a, A199557.P16269042401603288826.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199557

/-! ## A199557.P13712668036046731027

`or(1, 8^n*10)`
-/

namespace A199557.P13712668036046731027
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (8 ^ n * 10)

end

end A199557.P13712668036046731027

namespace A199557

/-- `or(1, 8^n*10)` -/
def P13712668036046731027.Spec : Prop :=
  ∀ n, (P13712668036046731027.a n : ℤ) = A199557 n

end A199557

/-! ## A199557.P13422030805444494730

`xor(1, 10*8^n)`
-/

namespace A199557.P13422030805444494730
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (10 * 8 ^ n)

end

end A199557.P13422030805444494730

namespace A199557

/-- `xor(1, 10*8^n)` -/
def P13422030805444494730.Spec : Prop :=
  ∀ n, (P13422030805444494730.a n : ℤ) = A199557 n

end A199557

/-! ## A199557.P15771556610207716020

`A083575(3*n+1)`
-/

namespace A199557.P15771556610207716020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083575 (3 * n + 1)

end

end A199557.P15771556610207716020

namespace A199557

/-- `A083575(3*n+1)` -/
def P15771556610207716020.Spec : Prop :=
  ∀ n, P15771556610207716020.a n = A199557 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15771556610207716020.correct : P15771556610207716020.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199557] [A199557.P15771556610207716020.a, A199557.P16269042401603288826.a] [A083575, A083575.P14884547013397812456.a]

end A199557

/-! ## A199557.P14849785050343342300

`record[Δ[A094014(n+1)]+1]`
-/

namespace A199557.P14849785050343342300
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094014 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199557.P14849785050343342300

namespace A199557

/-- `record[Δ[A094014(n+1)]+1]` -/
def P14849785050343342300.Spec : Prop :=
  ∀ n, P14849785050343342300.a n = A199557 n

end A199557

/-!
# A199558: a(n) = 11*8^n+1.

The programs for A199558, the canonical program `A199558.P12980048862774474633` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199558 has offset 0).

The definition of A199558 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `11*8^n+1` (program `A199558.P12980048862774474633`, by `A199558.P12980048862774474633.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199558.P12980048862774474633

`11*8^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199558

/-- `11*8^n+1` -/
def P12980048862774474633.Spec : Prop :=
  ∀ n, (P12980048862774474633.a n : ℤ) = A199558 n

theorem P12980048862774474633.correct : P12980048862774474633.Spec := by
  intro n
  simp only [A199558]

end A199558

/-! ## A199558.P10107339738460769141

`ogf((12-19x)/(1-9x+8x^2))`
-/

namespace A199558.P10107339738460769141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, -19] [1, -9, 8] n

end

end A199558.P10107339738460769141

namespace A199558

/-- `ogf((12-19x)/(1-9x+8x^2))` -/
def P10107339738460769141.Spec : Prop :=
  ∀ n, P10107339738460769141.a n = A199558 n

/-- Found by the tactic `generating_function`. -/
theorem P10107339738460769141.correct : P10107339738460769141.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199558, Nat.add_sub_cancel, A199558.P10107339738460769141.a, A199558.P12980048862774474633.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199558

/-! ## A199558.P9654716214010709266

`8*a(n-1)-7` with `a(0)=12`
-/

namespace A199558.P9654716214010709266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [12] fun n a =>
  8 * a (n - 1) - 7

end

end A199558.P9654716214010709266

namespace A199558

/-- `8*a(n-1)-7` -/
def P9654716214010709266.Spec : Prop :=
  ∀ n, P9654716214010709266.a n = A199558 n

/-- Found by the tactic `recursion_induction`. -/
theorem P9654716214010709266.correct : P9654716214010709266.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199558, Nat.add_sub_cancel, A199558.P9654716214010709266.a, A199558.P12980048862774474633.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199558, Nat.add_sub_cancel, A199558.P9654716214010709266.a, A199558.P12980048862774474633.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199558

/-! ## A199558.P15012145633584047608

`-xor(11*8^n, -1)`
-/

namespace A199558.P15012145633584047608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (11 * 8 ^ n : ℤ) (-1)

end

end A199558.P15012145633584047608

namespace A199558

/-- `-xor(11*8^n, -1)` -/
def P15012145633584047608.Spec : Prop :=
  ∀ n, P15012145633584047608.a n = A199558 n

end A199558

/-! ## A199558.P14080393844589971796

`A083683(3*n)`
-/

namespace A199558.P14080393844589971796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083683 (3 * n)

end

end A199558.P14080393844589971796

namespace A199558

/-- `A083683(3*n)` -/
def P14080393844589971796.Spec : Prop :=
  ∀ n, P14080393844589971796.a n = A199558 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14080393844589971796.correct : P14080393844589971796.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199558] [A199558.P14080393844589971796.a, A199558.P12980048862774474633.a] [A083683, A083683.P15891330511901493962.a]

end A199558

/-! ## A199558.P16018394469582021297

`record[A083683(Δ[A050187(n)])]`
-/

namespace A199558.P16018394469582021297
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050187 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083683 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199558.P16018394469582021297

namespace A199558

/-- `record[A083683(Δ[A050187(n)])]` -/
def P16018394469582021297.Spec : Prop :=
  ∀ n, P16018394469582021297.a n = A199558 n

end A199558

/-! ## A199558.P12528203449895352589

`record[A083683(n)/A010882(n)²]`
-/

namespace A199558.P12528203449895352589
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083683 n : ℚ) / (A010882 n ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199558.P12528203449895352589

namespace A199558

/-- `record[A083683(n)/A010882(n)²]` -/
def P12528203449895352589.Spec : Prop :=
  ∀ n, P12528203449895352589.a n = (A199558 n : ℚ)

end A199558

/-!
# A199559: a(n) = 2*9^n + 1.

The programs for A199559, the canonical program `A199559.P4807592450938911336` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199559 has offset 0).

The definition of A199559 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*9^n+1` (program `A199559.P4807592450938911336`, by `A199559.P4807592450938911336.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199559.P4807592450938911336

`2*9^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199559

/-- `2*9^n+1` -/
def P4807592450938911336.Spec : Prop :=
  ∀ n, (P4807592450938911336.a n : ℤ) = A199559 n

theorem P4807592450938911336.correct : P4807592450938911336.Spec := by
  intro n
  simp only [A199559]

end A199559

/-! ## A199559.P1148095664319827868

`ogf((3-11x)/(1-10x+9x^2))`
-/

namespace A199559.P1148095664319827868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -11] [1, -10, 9] n

end

end A199559.P1148095664319827868

namespace A199559

/-- `ogf((3-11x)/(1-10x+9x^2))` -/
def P1148095664319827868.Spec : Prop :=
  ∀ n, P1148095664319827868.a n = A199559 n

/-- Found by the tactic `generating_function`. -/
theorem P1148095664319827868.correct : P1148095664319827868.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199559, Nat.add_sub_cancel, A199559.P1148095664319827868.a, A199559.P4807592450938911336.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199559

/-! ## A199559.P4630507927568805073

`9*a(n-1)-8` with `a(0)=3`
-/

namespace A199559.P4630507927568805073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  9 * a (n - 1) - 8

end

end A199559.P4630507927568805073

namespace A199559

/-- `9*a(n-1)-8` -/
def P4630507927568805073.Spec : Prop :=
  ∀ n, P4630507927568805073.a n = A199559 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4630507927568805073.correct : P4630507927568805073.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199559, Nat.add_sub_cancel, A199559.P4630507927568805073.a, A199559.P4807592450938911336.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199559, Nat.add_sub_cancel, A199559.P4630507927568805073.a, A199559.P4807592450938911336.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199559

/-! ## A199559.P2307401771857314033

`or(1, 2*9^n)`
-/

namespace A199559.P2307401771857314033
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * 9 ^ n)

end

end A199559.P2307401771857314033

namespace A199559

/-- `or(1, 2*9^n)` -/
def P2307401771857314033.Spec : Prop :=
  ∀ n, (P2307401771857314033.a n : ℤ) = A199559 n

end A199559

/-! ## A199559.P18422668106732615205

`xor(1, 2*9^n)`
-/

namespace A199559.P18422668106732615205
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * 9 ^ n)

end

end A199559.P18422668106732615205

namespace A199559

/-- `xor(1, 2*9^n)` -/
def P18422668106732615205.Spec : Prop :=
  ∀ n, (P18422668106732615205.a n : ℤ) = A199559 n

end A199559

/-! ## A199559.P1427958361072264722

`abs(record[9*T(n-1,k)]+1)` with `a(0)=2`
-/

namespace A199559.P1427958361072264722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  9 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A199559.P1427958361072264722

namespace A199559

/-- `abs(record[9*T(n-1,k)]+1)` -/
def P1427958361072264722.Spec : Prop :=
  ∀ n, (P1427958361072264722.a n : ℤ) = A199559 n

end A199559

/-! ## A199559.P3583318443006715731

`abs(record[9*T(n-1,k-1)]+1)` with `a(0)=2`
-/

namespace A199559.P3583318443006715731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  9 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A199559.P3583318443006715731

namespace A199559

/-- `abs(record[9*T(n-1,k-1)]+1)` -/
def P3583318443006715731.Spec : Prop :=
  ∀ n, (P3583318443006715731.a n : ℤ) = A199559 n

end A199559

/-! ## A199559.P4703942690225247578

`record[abs(8-9*T(n-1,k))]` with `a(0)=3`
-/

namespace A199559.P4703942690225247578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  |8 - 9 * SequenceMachineLib.triUp f1 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199559.P4703942690225247578

namespace A199559

/-- `record[abs(8-9*T(n-1,k))]` -/
def P4703942690225247578.Spec : Prop :=
  ∀ n, P4703942690225247578.a n = A199559 n

end A199559

/-! ## A199559.P11758545355398728866

`a(n-1)/(1/3)²-8` with `a(0)=3`
-/

namespace A199559.P11758545355398728866
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) / ((1 : ℚ) / 3) ^ 2 - 8

end

end A199559.P11758545355398728866

namespace A199559

/-- `a(n-1)/(1/3)²-8` -/
def P11758545355398728866.Spec : Prop :=
  ∀ n, P11758545355398728866.a n = (A199559 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11758545355398728866.correct : P11758545355398728866.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199559, Nat.add_sub_cancel, A199559.P11758545355398728866.a, A199559.P4807592450938911336.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199559, Nat.add_sub_cancel, A199559.P11758545355398728866.a, A199559.P4807592450938911336.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199559

/-! ## A199559.P15914471294329387157

`A052919(Δ[n²])`
-/

namespace A199559.P15914471294329387157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052919 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199559.P15914471294329387157

namespace A199559

/-- `A052919(Δ[n²])` -/
def P15914471294329387157.Spec : Prop :=
  ∀ n, P15914471294329387157.a n = A199559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15914471294329387157.correct : P15914471294329387157.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199559] [A199559.P15914471294329387157.f1, A199559.P15914471294329387157.a, A199559.P4807592450938911336.a] [A052919, A052919.P10447713765188693554.a]

end A199559

/-! ## A199559.P1345429424449318051

`A100702(Δ[n²])`
-/

namespace A199559.P1345429424449318051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100702 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199559.P1345429424449318051

namespace A199559

/-- `A100702(Δ[n²])` -/
def P1345429424449318051.Spec : Prop :=
  ∀ n, P1345429424449318051.a n = A199559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1345429424449318051.correct : P1345429424449318051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199559] [A199559.P1345429424449318051.f1, A199559.P1345429424449318051.a, A199559.P4807592450938911336.a] [A100702, A100702.P932307620097519804.a]

end A199559

/-! ## A199559.P14819002986590011007

`A174132(Δ[n²])`
-/

namespace A199559.P14819002986590011007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174132 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199559.P14819002986590011007

namespace A199559

/-- `A174132(Δ[n²])` -/
def P14819002986590011007.Spec : Prop :=
  ∀ n, P14819002986590011007.a n = A199559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14819002986590011007.correct : P14819002986590011007.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199559] [A199559.P14819002986590011007.f1, A199559.P14819002986590011007.a, A199559.P4807592450938911336.a] [A174132, A174132.P14414292469521708599.a]

end A199559

/-! ## A199559.P7493252574906097302

`record[Δ[A341463(n)]]`
-/

namespace A199559.P7493252574906097302
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341463 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199559.P7493252574906097302

namespace A199559

/-- `record[Δ[A341463(n)]]` -/
def P7493252574906097302.Spec : Prop :=
  ∀ n, P7493252574906097302.a n = A199559 n

end A199559

/-! ## A199559.P9053788365922918883

`ceil(A199562(n)/2)`
-/

namespace A199559.P9053788365922918883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A199562 n : ℚ) / 2⌉

end

end A199559.P9053788365922918883

namespace A199559

/-- `ceil(A199562(n)/2)` -/
def P9053788365922918883.Spec : Prop :=
  ∀ n, P9053788365922918883.a n = A199559 n

end A199559

/-! ## A199559.P12807393158185769965

`Δ[A164039(2*n)]`
-/

namespace A199559.P12807393158185769965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164039 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199559.P12807393158185769965

namespace A199559

/-- `Δ[A164039(2*n)]` -/
def P12807393158185769965.Spec : Prop :=
  ∀ n, P12807393158185769965.a n = A199559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12807393158185769965.correct : P12807393158185769965.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199559] [A199559.P12807393158185769965.f1, A199559.P12807393158185769965.a, A199559.P4807592450938911336.a] [A164039, A164039.P1648318894588228818.a]

end A199559

/-! ## A199559.P3623393095675079839

`(A198961(n)+3)/2`
-/

namespace A199559.P3623393095675079839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A198961 n + 3 : ℚ) / 2

end

end A199559.P3623393095675079839

namespace A199559

/-- `(A198961(n)+3)/2` -/
def P3623393095675079839.Spec : Prop :=
  ∀ n, P3623393095675079839.a n = (A199559 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3623393095675079839.correct : P3623393095675079839.Spec := by
  intro n
  simp only [A199559, Nat.add_sub_cancel, A199559.P3623393095675079839.a, A199559.P4807592450938911336.a, A198961, A198961.P5310545996620527682.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199559

/-! ## A199559.P9910725952339945433

`A062547(2*n+2*n+1)`
-/

namespace A199559.P9910725952339945433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062547 (2 * n + (2 * n + 1))

end

end A199559.P9910725952339945433

namespace A199559

/-- `A062547(2*n+2*n+1)` -/
def P9910725952339945433.Spec : Prop :=
  ∀ n, P9910725952339945433.a n = A199559 n

end A199559

/-! ## A199559.P2261824548543424284

`∩[A052919(n), A174132(n+1)]`
-/

namespace A199559.P2261824548543424284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052919 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174132 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199559.P2261824548543424284

namespace A199559

/-- `∩[A052919(n), A174132(n+1)]` -/
def P2261824548543424284.Spec : Prop :=
  ∀ n, (P2261824548543424284.a n : ℤ) = A199559 n

end A199559

/-! ## A199559.P6721493161261027672

`∩[A100702(n), A174132(n+1)]`
-/

namespace A199559.P6721493161261027672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100702 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174132 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199559.P6721493161261027672

namespace A199559

/-- `∩[A100702(n), A174132(n+1)]` -/
def P6721493161261027672.Spec : Prop :=
  ∀ n, (P6721493161261027672.a n : ℤ) = A199559 n

end A199559

/-! ## A199559.P4930302464623899744

`(A087290(n)+1)/3`
-/

namespace A199559.P4930302464623899744
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087290 n + 1 : ℚ) / 3

end

end A199559.P4930302464623899744

namespace A199559

/-- `(A087290(n)+1)/3` -/
def P4930302464623899744.Spec : Prop :=
  ∀ n, P4930302464623899744.a n = (A199559 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4930302464623899744.correct : P4930302464623899744.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199559] [A199559.P4930302464623899744.a, A199559.P4807592450938911336.a] [A087290, A087290.P14224658925177354162.a]

end A199559

/-!
# A199560: a(n) = (3*9^n + 1)/2.

The programs for A199560, the canonical program `A199560.P13149101358202543068` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199560 has offset 0).

The definition of A199560 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(3*9^n+1)/2` (program `A199560.P1811345769927896849`, by `A199560.P1811345769927896849.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199560.P8528025544867745780

`ogf((2-6x)/(1-10x+9x^2))`
-/

namespace A199560.P8528025544867745780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -6] [1, -10, 9] n

end

end A199560.P8528025544867745780

namespace A199560

/-- `ogf((2-6x)/(1-10x+9x^2))` -/
def P8528025544867745780.Spec : Prop :=
  ∀ n, P8528025544867745780.a n = A199560 n

/-- Found by the tactic `generating_function`. -/
theorem P8528025544867745780.correct : P8528025544867745780.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199560, Nat.add_sub_cancel, A199560.P8528025544867745780.a, A199560.P13149101358202543068.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199560

/-! ## A199560.P1811345769927896849

`(3*9^n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A199560.P1811345769927896849
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * 9 ^ n + 1 : ℚ) / 2

end

end A199560.P1811345769927896849

namespace A199560

/-- `(3*9^n+1)/2` -/
def P1811345769927896849.Spec : Prop :=
  ∀ n, P1811345769927896849.a n = (A199560 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1811345769927896849.correct : P1811345769927896849.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199560, Nat.add_sub_cancel, A199560.P1811345769927896849.a, A199560.P13149101358202543068.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199560, Nat.add_sub_cancel, A199560.P1811345769927896849.a, A199560.P13149101358202543068.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199560

/-! ## A199560.P13149101358202543068

`9*a(n-1)-4` with `a(0)=2`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199560

/-- `9*a(n-1)-4` -/
def P13149101358202543068.Spec : Prop :=
  ∀ n, P13149101358202543068.a n = A199560 n

theorem P13149101358202543068.correct : P13149101358202543068.Spec := by
  intro n
  simp only [A199560]

end A199560

/-! ## A199560.P6228774375301815486

`2*A066443(n)`
-/

namespace A199560.P6228774375301815486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A066443 n

end

end A199560.P6228774375301815486

namespace A199560

/-- `2*A066443(n)` -/
def P6228774375301815486.Spec : Prop :=
  ∀ n, P6228774375301815486.a n = A199560 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6228774375301815486.correct : P6228774375301815486.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199560] [A199560.P6228774375301815486.a, A199560.P13149101358202543068.a] [A066443, A066443.P4391103697561392204.a]

end A199560

/-! ## A199560.P5622403379607059864

`record[2*∑[(-3)^n]]`
-/

namespace A199560.P5622403379607059864
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-3) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199560.P5622403379607059864

namespace A199560

/-- `record[2*∑[(-3)^n]]` -/
def P5622403379607059864.Spec : Prop :=
  ∀ n, P5622403379607059864.a n = A199560 n

end A199560

/-! ## A199560.P10106067982624833739

`lcm(9, a(n-1))-4` with `a(0)=2`
-/

namespace A199560.P10106067982624833739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (Int.lcm 9 (a (n - 1)) : ℤ) - 4

end

end A199560.P10106067982624833739

namespace A199560

/-- `lcm(9, a(n-1))-4` -/
def P10106067982624833739.Spec : Prop :=
  ∀ n, P10106067982624833739.a n = A199560 n

end A199560

/-! ## A199560.P603066210282277499

`round(3^or(1, 2*n)/2)`
-/

namespace A199560.P603066210282277499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((3 ^ Nat.lor 1 (2 * n) : ℚ) / 2)

end

end A199560.P603066210282277499

namespace A199560

/-- `round(3^or(1, 2*n)/2)` -/
def P603066210282277499.Spec : Prop :=
  ∀ n, P603066210282277499.a n = A199560 n

end A199560

/-! ## A199560.P6788982000245598580

`round(3^xor(1, 2*n)/2)`
-/

namespace A199560.P6788982000245598580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((3 ^ Nat.xor 1 (2 * n) : ℚ) / 2)

end

end A199560.P6788982000245598580

namespace A199560

/-- `round(3^xor(1, 2*n)/2)` -/
def P6788982000245598580.Spec : Prop :=
  ∀ n, P6788982000245598580.a n = A199560 n

end A199560

/-! ## A199560.P14354972367773662177

`lcm(2, round(3/4*9^n))`
-/

namespace A199560.P14354972367773662177
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (SequenceMachineLib.roundAway ((3 : ℚ) / 4 * (9 ^ n : ℚ)))

end

end A199560.P14354972367773662177

namespace A199560

/-- `lcm(2, round(3/4*9^n))` -/
def P14354972367773662177.Spec : Prop :=
  ∀ n, (P14354972367773662177.a n : ℤ) = A199560 n

end A199560

/-! ## A199560.P13313435513378669609

`a(n-1)/(1/3)²-4` with `a(0)=2`
-/

namespace A199560.P13313435513378669609
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) / ((1 : ℚ) / 3) ^ 2 - 4

end

end A199560.P13313435513378669609

namespace A199560

/-- `a(n-1)/(1/3)²-4` -/
def P13313435513378669609.Spec : Prop :=
  ∀ n, P13313435513378669609.a n = (A199560 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13313435513378669609.correct : P13313435513378669609.Spec := by
  sequence_tactic Tactics.offset_window_closers [A199560] [A199560.P13313435513378669609.a, A199560.P13149101358202543068.a] []

end A199560

/-! ## A199560.P7338604869617408555

`2*∑{#}[n, C(2*n+1, 2*#)*4^(n-#)]`
-/

namespace A199560.P7338604869617408555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (2 * n + 1) (2 * k) : ℚ) * (4 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ))

end

end A199560.P7338604869617408555

namespace A199560

/-- `2*∑{#}[n, C(2*n+1, 2*#)*4^(n-#)]` -/
def P7338604869617408555.Spec : Prop :=
  ∀ n, P7338604869617408555.a n = (A199560 n : ℚ)

end A199560

/-! ## A199560.P4735668950820607323

`∑{#}[n, 2^(2*#+1)*C(2*n+1, 2*#+1)]`
-/

namespace A199560.P4735668950820607323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ (2 * k + 1) * Nat.choose (2 * n + 1) (2 * k + 1)

end

end A199560.P4735668950820607323

namespace A199560

/-- `∑{#}[n, 2^(2*#+1)*C(2*n+1, 2*#+1)]` -/
def P4735668950820607323.Spec : Prop :=
  ∀ n, (P4735668950820607323.a n : ℤ) = A199560 n

end A199560

/-! ## A199560.P17781747887039090415

`1+A096053(n)`
-/

namespace A199560.P17781747887039090415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A096053 n

end

end A199560.P17781747887039090415

namespace A199560

/-- `1+A096053(n)` -/
def P17781747887039090415.Spec : Prop :=
  ∀ n, P17781747887039090415.a n = A199560 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17781747887039090415.correct : P17781747887039090415.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199560] [A199560.P17781747887039090415.a, A199560.P13149101358202543068.a] [A096053, A096053.P13732010011741541308.a]

end A199560

/-! ## A199560.P1136798110815870563

`A007051(Δ[n²])`
-/

namespace A199560.P1136798110815870563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199560.P1136798110815870563

namespace A199560

/-- `A007051(Δ[n²])` -/
def P1136798110815870563.Spec : Prop :=
  ∀ n, P1136798110815870563.a n = A199560 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1136798110815870563.correct : P1136798110815870563.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199560] [A199560.P1136798110815870563.f1, A199560.P1136798110815870563.a, A199560.P13149101358202543068.a] [A007051, A007051.P7538091996316338365.a]

end A199560

/-! ## A199560.P12027214303303212015

`A152011(Δ[n²])`
-/

namespace A199560.P12027214303303212015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152011 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199560.P12027214303303212015

namespace A199560

/-- `A152011(Δ[n²])` -/
def P12027214303303212015.Spec : Prop :=
  ∀ n, P12027214303303212015.a n = A199560 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12027214303303212015.correct : P12027214303303212015.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199560] [A199560.P12027214303303212015.f1, A199560.P12027214303303212015.a, A199560.P13149101358202543068.a] [A152011, A152011.P9746076011406795181.a]

end A199560

/-! ## A199560.P4759241351175783608

`A341463(Δ[n²])`
-/

namespace A199560.P4759241351175783608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341463 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199560.P4759241351175783608

namespace A199560

/-- `A341463(Δ[n²])` -/
def P4759241351175783608.Spec : Prop :=
  ∀ n, P4759241351175783608.a n = A199560 n

end A199560

/-! ## A199560.P7837727019159150166

`round(A013708(n)/2)`
-/

namespace A199560.P7837727019159150166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A013708 n : ℚ) / 2)

end

end A199560.P7837727019159150166

namespace A199560

/-- `round(A013708(n)/2)` -/
def P7837727019159150166.Spec : Prop :=
  ∀ n, P7837727019159150166.a n = A199560 n

end A199560

/-! ## A199560.P5507580672921296826

`Δ[A004004(n)]+1`
-/

namespace A199560.P5507580672921296826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004004 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A199560.P5507580672921296826

namespace A199560

/-- `Δ[A004004(n)]+1` -/
def P5507580672921296826.Spec : Prop :=
  ∀ n, P5507580672921296826.a n = A199560 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5507580672921296826.correct : P5507580672921296826.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199560] [A199560.P5507580672921296826.f1, A199560.P5507580672921296826.a, A199560.P13149101358202543068.a] [A004004, A004004.P2489811422528045096.a]

end A199560

/-! ## A199560.P15200961011614622223

`2*(A054880(n)+1)`
-/

namespace A199560.P15200961011614622223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A054880 n + 1)

end

end A199560.P15200961011614622223

namespace A199560

/-- `2*(A054880(n)+1)` -/
def P15200961011614622223.Spec : Prop :=
  ∀ n, P15200961011614622223.a n = A199560 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15200961011614622223.correct : P15200961011614622223.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199560] [A199560.P15200961011614622223.a, A199560.P13149101358202543068.a] [A054880, A054880.P7813421718574232693.a]

end A199560

/-! ## A199560.P4661910645743714477

`A124302(2*(n+1))`
-/

namespace A199560.P4661910645743714477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124302 (2 * (n + 1))

end

end A199560.P4661910645743714477

namespace A199560

/-- `A124302(2*(n+1))` -/
def P4661910645743714477.Spec : Prop :=
  ∀ n, P4661910645743714477.a n = A199560 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4661910645743714477.correct : P4661910645743714477.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199560] [A199560.P4661910645743714477.a, A199560.P13149101358202543068.a] [A124302, A124302.P7197067930557024172.a]

end A199560

/-!
# A199561: a(n) = 3*9^n + 1.

The programs for A199561, the canonical program `A199561.P14807517762585365042` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199561 has offset 0).

The definition of A199561 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*9^n+1` (program `A199561.P14807517762585365042`, by `A199561.P14807517762585365042.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199561.P14807517762585365042

`3*9^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199561

/-- `3*9^n+1` -/
def P14807517762585365042.Spec : Prop :=
  ∀ n, (P14807517762585365042.a n : ℤ) = A199561 n

theorem P14807517762585365042.correct : P14807517762585365042.Spec := by
  intro n
  simp only [A199561]

end A199561

/-! ## A199561.P10557596763656363872

`ogf((4-12x)/(1-10x+9x^2))`
-/

namespace A199561.P10557596763656363872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -12] [1, -10, 9] n

end

end A199561.P10557596763656363872

namespace A199561

/-- `ogf((4-12x)/(1-10x+9x^2))` -/
def P10557596763656363872.Spec : Prop :=
  ∀ n, P10557596763656363872.a n = A199561 n

/-- Found by the tactic `generating_function`. -/
theorem P10557596763656363872.correct : P10557596763656363872.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199561, Nat.add_sub_cancel, A199561.P10557596763656363872.a, A199561.P14807517762585365042.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199561

/-! ## A199561.P2604309309617050096

`9*a(n-1)-8` with `a(0)=4`
-/

namespace A199561.P2604309309617050096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  9 * a (n - 1) - 8

end

end A199561.P2604309309617050096

namespace A199561

/-- `9*a(n-1)-8` -/
def P2604309309617050096.Spec : Prop :=
  ∀ n, P2604309309617050096.a n = A199561 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2604309309617050096.correct : P2604309309617050096.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199561, Nat.add_sub_cancel, A199561.P2604309309617050096.a, A199561.P14807517762585365042.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199561, Nat.add_sub_cancel, A199561.P2604309309617050096.a, A199561.P14807517762585365042.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199561

/-! ## A199561.P6887362681690978607

`2*A199560(n)`
-/

namespace A199561.P6887362681690978607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A199560 n

end

end A199561.P6887362681690978607

namespace A199561

/-- `2*A199560(n)` -/
def P6887362681690978607.Spec : Prop :=
  ∀ n, P6887362681690978607.a n = A199561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6887362681690978607.correct : P6887362681690978607.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199561] [A199561.P6887362681690978607.a, A199561.P14807517762585365042.a] [A199560, A199560.P13149101358202543068.a]

end A199561

/-! ## A199561.P13903509058877619904

`4*A066443(n)`
-/

namespace A199561.P13903509058877619904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A066443 n

end

end A199561.P13903509058877619904

namespace A199561

/-- `4*A066443(n)` -/
def P13903509058877619904.Spec : Prop :=
  ∀ n, P13903509058877619904.a n = A199561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13903509058877619904.correct : P13903509058877619904.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199561] [A199561.P13903509058877619904.a, A199561.P14807517762585365042.a] [A066443, A066443.P4391103697561392204.a]

end A199561

/-! ## A199561.P15976186149076181734

`xor(7, 3*9^n)`
-/

namespace A199561.P15976186149076181734
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 7 (3 * 9 ^ n)

end

end A199561.P15976186149076181734

namespace A199561

/-- `xor(7, 3*9^n)` -/
def P15976186149076181734.Spec : Prop :=
  ∀ n, (P15976186149076181734.a n : ℤ) = A199561 n

end A199561

/-! ## A199561.P1998749593656636931

`record[3^xor(1, n)+1]`
-/

namespace A199561.P1998749593656636931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ Nat.xor 1 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199561.P1998749593656636931

namespace A199561

/-- `record[3^xor(1, n)+1]` -/
def P1998749593656636931.Spec : Prop :=
  ∀ n, (P1998749593656636931.a n : ℤ) = A199561 n

end A199561

/-! ## A199561.P5223400554910147801

`record[∑[4*(-3)^n]]`
-/

namespace A199561.P5223400554910147801
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (-3) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199561.P5223400554910147801

namespace A199561

/-- `record[∑[4*(-3)^n]]` -/
def P5223400554910147801.Spec : Prop :=
  ∀ n, P5223400554910147801.a n = A199561 n

end A199561

/-! ## A199561.P10140045702123428757

`lcm(9, a(n-1))-8` with `a(0)=4`
-/

namespace A199561.P10140045702123428757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  (Int.lcm 9 (a (n - 1)) : ℤ) - 8

end

end A199561.P10140045702123428757

namespace A199561

/-- `lcm(9, a(n-1))-8` -/
def P10140045702123428757.Spec : Prop :=
  ∀ n, P10140045702123428757.a n = A199561 n

end A199561

/-! ## A199561.P11980027087822229998

`a(n-1)/(1/3)²-8` with `a(0)=4`
-/

namespace A199561.P11980027087822229998
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4] fun n a =>
  a (n - 1) / ((1 : ℚ) / 3) ^ 2 - 8

end

end A199561.P11980027087822229998

namespace A199561

/-- `a(n-1)/(1/3)²-8` -/
def P11980027087822229998.Spec : Prop :=
  ∀ n, P11980027087822229998.a n = (A199561 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11980027087822229998.correct : P11980027087822229998.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199561, Nat.add_sub_cancel, A199561.P11980027087822229998.a, A199561.P14807517762585365042.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199561, Nat.add_sub_cancel, A199561.P11980027087822229998.a, A199561.P14807517762585365042.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199561

/-! ## A199561.P8621040683835611570

`A034472(Δ[n²])`
-/

namespace A199561.P8621040683835611570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034472 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199561.P8621040683835611570

namespace A199561

/-- `A034472(Δ[n²])` -/
def P8621040683835611570.Spec : Prop :=
  ∀ n, P8621040683835611570.a n = A199561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8621040683835611570.correct : P8621040683835611570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199561] [A199561.P8621040683835611570.f1, A199561.P8621040683835611570.a, A199561.P14807517762585365042.a] [A034472, A034472.P6935477064191477456.a]

end A199561

/-! ## A199561.P1783125713607186594

`A103457(Δ[n²])`
-/

namespace A199561.P1783125713607186594
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103457 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199561.P1783125713607186594

namespace A199561

/-- `A103457(Δ[n²])` -/
def P1783125713607186594.Spec : Prop :=
  ∀ n, P1783125713607186594.a n = A199561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1783125713607186594.correct : P1783125713607186594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199561] [A199561.P1783125713607186594.f1, A199561.P1783125713607186594.a, A199561.P14807517762585365042.a] [A103457, A103457.P18126289584890092929.a]

end A199561

/-! ## A199561.P6288619670979918518

`A105723(Δ[n²])`
-/

namespace A199561.P6288619670979918518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105723 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199561.P6288619670979918518

namespace A199561

/-- `A105723(Δ[n²])` -/
def P6288619670979918518.Spec : Prop :=
  ∀ n, P6288619670979918518.a n = A199561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6288619670979918518.correct : P6288619670979918518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199561] [A199561.P6288619670979918518.f1, A199561.P6288619670979918518.a, A199561.P14807517762585365042.a] [A105723, A105723.P18140863241470504792.a]

end A199561

/-! ## A199561.P3975880337790916648

`A336913(Δ[n²])`
-/

namespace A199561.P3975880337790916648
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336913 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199561.P3975880337790916648

namespace A199561

/-- `A336913(Δ[n²])` -/
def P3975880337790916648.Spec : Prop :=
  ∀ n, P3975880337790916648.a n = A199561 n

end A199561

/-! ## A199561.P3225384883768196586

`Δ[A325153(n+1)]`
-/

namespace A199561.P3225384883768196586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325153 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199561.P3225384883768196586

namespace A199561

/-- `Δ[A325153(n+1)]` -/
def P3225384883768196586.Spec : Prop :=
  ∀ n, P3225384883768196586.a n = A199561 n

end A199561

/-! ## A199561.P13204829771245735561

`Δ[A183119(2*n)]`
-/

namespace A199561.P13204829771245735561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183119 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199561.P13204829771245735561

namespace A199561

/-- `Δ[A183119(2*n)]` -/
def P13204829771245735561.Spec : Prop :=
  ∀ n, P13204829771245735561.a n = A199561 n

end A199561

/-! ## A199561.P3421907744426982513

`A094388(2*(n+1))`
-/

namespace A199561.P3421907744426982513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094388 (2 * (n + 1))

end

end A199561.P3421907744426982513

namespace A199561

/-- `A094388(2*(n+1))` -/
def P3421907744426982513.Spec : Prop :=
  ∀ n, P3421907744426982513.a n = A199561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3421907744426982513.correct : P3421907744426982513.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199561] [A199561.P3421907744426982513.a, A199561.P14807517762585365042.a] [A094388, A094388.P16914362371361978954.a]

end A199561

/-! ## A199561.P582888343442782162

`2*(A096053(n)+1)`
-/

namespace A199561.P582888343442782162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A096053 n + 1)

end

end A199561.P582888343442782162

namespace A199561

/-- `2*(A096053(n)+1)` -/
def P582888343442782162.Spec : Prop :=
  ∀ n, P582888343442782162.a n = A199561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P582888343442782162.correct : P582888343442782162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199561] [A199561.P582888343442782162.a, A199561.P14807517762585365042.a] [A096053, A096053.P13732010011741541308.a]

end A199561

/-! ## A199561.P8152334128240082967

`4*(A054880(n)+1)`
-/

namespace A199561.P8152334128240082967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A054880 n + 1)

end

end A199561.P8152334128240082967

namespace A199561

/-- `4*(A054880(n)+1)` -/
def P8152334128240082967.Spec : Prop :=
  ∀ n, P8152334128240082967.a n = A199561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8152334128240082967.correct : P8152334128240082967.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199561] [A199561.P8152334128240082967.a, A199561.P14807517762585365042.a] [A054880, A054880.P7813421718574232693.a]

end A199561

/-! ## A199561.P2203989964909807891

`A167051(A016945(n))`
-/

namespace A199561.P2203989964909807891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167051 (A016945 n).toNat

end

end A199561.P2203989964909807891

namespace A199561

/-- `A167051(A016945(n))` -/
def P2203989964909807891.Spec : Prop :=
  ∀ n, P2203989964909807891.a n = A199561 n

end A199561

/-!
# A199562: a(n) = 4*9^n + 1.

The programs for A199562, the canonical program `A199562.P15949006940242913974` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199562 has offset 0).

The definition of A199562 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*9^n+1` (program `A199562.P15949006940242913974`, by `A199562.P15949006940242913974.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199562.P15949006940242913974

`4*9^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199562

/-- `4*9^n+1` -/
def P15949006940242913974.Spec : Prop :=
  ∀ n, (P15949006940242913974.a n : ℤ) = A199562 n

theorem P15949006940242913974.correct : P15949006940242913974.Spec := by
  intro n
  simp only [A199562]

end A199562

/-! ## A199562.P16705818287640493648

`ogf((5-13x)/(1-10x+9x^2))`
-/

namespace A199562.P16705818287640493648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -13] [1, -10, 9] n

end

end A199562.P16705818287640493648

namespace A199562

/-- `ogf((5-13x)/(1-10x+9x^2))` -/
def P16705818287640493648.Spec : Prop :=
  ∀ n, P16705818287640493648.a n = A199562 n

/-- Found by the tactic `generating_function`. -/
theorem P16705818287640493648.correct : P16705818287640493648.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199562, Nat.add_sub_cancel, A199562.P16705818287640493648.a, A199562.P15949006940242913974.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199562

/-! ## A199562.P8348145764471042619

`9*a(n-1)-8` with `a(0)=5`
-/

namespace A199562.P8348145764471042619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  9 * a (n - 1) - 8

end

end A199562.P8348145764471042619

namespace A199562

/-- `9*a(n-1)-8` -/
def P8348145764471042619.Spec : Prop :=
  ∀ n, P8348145764471042619.a n = A199562 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8348145764471042619.correct : P8348145764471042619.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199562, Nat.add_sub_cancel, A199562.P8348145764471042619.a, A199562.P15949006940242913974.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199562, Nat.add_sub_cancel, A199562.P8348145764471042619.a, A199562.P15949006940242913974.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199562

/-! ## A199562.P5031792148945083014

`or(1, 4*9^n)`
-/

namespace A199562.P5031792148945083014
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (4 * 9 ^ n)

end

end A199562.P5031792148945083014

namespace A199562

/-- `or(1, 4*9^n)` -/
def P5031792148945083014.Spec : Prop :=
  ∀ n, (P5031792148945083014.a n : ℤ) = A199562 n

end A199562

/-! ## A199562.P5560248530127304549

`xor(1, 4*9^n)`
-/

namespace A199562.P5560248530127304549
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (4 * 9 ^ n)

end

end A199562.P5560248530127304549

namespace A199562

/-- `xor(1, 4*9^n)` -/
def P5560248530127304549.Spec : Prop :=
  ∀ n, (P5560248530127304549.a n : ℤ) = A199562 n

end A199562

/-! ## A199562.P18321280838600185575

`record[1-Δ[(-3)^n]]`
-/

namespace A199562.P18321280838600185575
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-3) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199562.P18321280838600185575

namespace A199562

/-- `record[1-Δ[(-3)^n]]` -/
def P18321280838600185575.Spec : Prop :=
  ∀ n, P18321280838600185575.a n = A199562 n

end A199562

/-! ## A199562.P13286674228263259002

`lcm(9, a(n-1))-8` with `a(0)=5`
-/

namespace A199562.P13286674228263259002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  (Int.lcm 9 (a (n - 1)) : ℤ) - 8

end

end A199562.P13286674228263259002

namespace A199562

/-- `lcm(9, a(n-1))-8` -/
def P13286674228263259002.Spec : Prop :=
  ∀ n, P13286674228263259002.a n = A199562 n

end A199562

/-! ## A199562.P3376799455661120926

`∏[-a(n-1)]²+1` with `a(0)=2, a(1)=3`
-/

namespace A199562.P3376799455661120926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) ^ 2 + 1

end

end A199562.P3376799455661120926

namespace A199562

/-- `∏[-a(n-1)]²+1` -/
def P3376799455661120926.Spec : Prop :=
  ∀ n, P3376799455661120926.a n = A199562 n

end A199562

/-! ## A199562.P13663162785654751352

`a(n-1)/(1/3)²-8` with `a(0)=5`
-/

namespace A199562.P13663162785654751352
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5] fun n a =>
  a (n - 1) / ((1 : ℚ) / 3) ^ 2 - 8

end

end A199562.P13663162785654751352

namespace A199562

/-- `a(n-1)/(1/3)²-8` -/
def P13663162785654751352.Spec : Prop :=
  ∀ n, P13663162785654751352.a n = (A199562 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P13663162785654751352.correct : P13663162785654751352.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199562, Nat.add_sub_cancel, A199562.P13663162785654751352.a, A199562.P15949006940242913974.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199562, Nat.add_sub_cancel, A199562.P13663162785654751352.a, A199562.P15949006940242913974.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199562

/-! ## A199562.P15434706231700606228

`A199108(2*n)`
-/

namespace A199562.P15434706231700606228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199108 (2 * n)

end

end A199562.P15434706231700606228

namespace A199562

/-- `A199108(2*n)` -/
def P15434706231700606228.Spec : Prop :=
  ∀ n, P15434706231700606228.a n = A199562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15434706231700606228.correct : P15434706231700606228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199562] [A199562.P15434706231700606228.a, A199562.P15949006940242913974.a] [A199108, A199108.P18019774811813591843.a]

end A199562

/-! ## A199562.P1174168087401422817

`Δ[A046717(2*n)+n]`
-/

namespace A199562.P1174168087401422817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046717 (2 * n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199562.P1174168087401422817

namespace A199562

/-- `Δ[A046717(2*n)+n]` -/
def P1174168087401422817.Spec : Prop :=
  ∀ n, P1174168087401422817.a n = A199562 n

end A199562

/-! ## A199562.P17059315676905434818

`(lcm(8, 9^n)+2)/2`
-/

namespace A199562.P17059315676905434818
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 8 (9 ^ n) + 2 : ℚ) / 2

end

end A199562.P17059315676905434818

namespace A199562

/-- `(lcm(8, 9^n)+2)/2` -/
def P17059315676905434818.Spec : Prop :=
  ∀ n, P17059315676905434818.a n = (A199562 n : ℚ)

end A199562

/-! ## A199562.P11479620508297841471

`(A199677(n)+1)/2`
-/

namespace A199562.P11479620508297841471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199677 n + 1 : ℚ) / 2

end

end A199562.P11479620508297841471

namespace A199562

/-- `(A199677(n)+1)/2` -/
def P11479620508297841471.Spec : Prop :=
  ∀ n, P11479620508297841471.a n = (A199562 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11479620508297841471.correct : P11479620508297841471.Spec := by
  intro n
  simp only [A199562, Nat.add_sub_cancel, A199562.P11479620508297841471.a, A199562.P15949006940242913974.a, A199677, A199677.P11037857007133774133.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199562

/-! ## A199562.P14604796092893798462

`(A198966(n)+3)/2`
-/

namespace A199562.P14604796092893798462
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A198966 n + 3 : ℚ) / 2

end

end A199562.P14604796092893798462

namespace A199562

/-- `(A198966(n)+3)/2` -/
def P14604796092893798462.Spec : Prop :=
  ∀ n, P14604796092893798462.a n = (A199562 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14604796092893798462.correct : P14604796092893798462.Spec := by
  intro n
  simp only [A199562, Nat.add_sub_cancel, A199562.P14604796092893798462.a, A199562.P15949006940242913974.a, A198966, A198966.P5227887383977968001.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199562

/-! ## A199562.P10749366721016493415

`(Δ[A226202(n)]+1)/2`
-/

namespace A199562.P10749366721016493415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226202 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n + 1 : ℚ) / 2

end

end A199562.P10749366721016493415

namespace A199562

/-- `(Δ[A226202(n)]+1)/2` -/
def P10749366721016493415.Spec : Prop :=
  ∀ n, P10749366721016493415.a n = (A199562 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10749366721016493415.correct : P10749366721016493415.Spec := by
  intro n
  simp only [A199562, Nat.add_sub_cancel, A199562.P10749366721016493415.f1, A199562.P10749366721016493415.a, A199562.P15949006940242913974.a, A226202, A226202.P16555790232483560560.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199562

/-! ## A199562.P10470871667962410702

`(Δ[A001019(n)]+2)/2`
-/

namespace A199562.P10470871667962410702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001019 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n + 2 : ℚ) / 2

end

end A199562.P10470871667962410702

namespace A199562

/-- `(Δ[A001019(n)]+2)/2` -/
def P10470871667962410702.Spec : Prop :=
  ∀ n, P10470871667962410702.a n = (A199562 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10470871667962410702.correct : P10470871667962410702.Spec := by
  intro n
  simp only [A199562, Nat.add_sub_cancel, A199562.P10470871667962410702.f1, A199562.P10470871667962410702.a, A199562.P15949006940242913974.a, A001019, A001019.P4632907595368420400.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199562

/-! ## A199562.P5759407979997487357

`Δ[A104743(2*n)/2]`
-/

namespace A199562.P5759407979997487357
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104743 (2 * n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199562.P5759407979997487357

namespace A199562

/-- `Δ[A104743(2*n)/2]` -/
def P5759407979997487357.Spec : Prop :=
  ∀ n, P5759407979997487357.a n = (A199562 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5759407979997487357.correct : P5759407979997487357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199562] [A199562.P5759407979997487357.f1, A199562.P5759407979997487357.a, A199562.P15949006940242913974.a] [A104743, A104743.P17964489936834295293.a]

end A199562

/-! ## A199562.P2026234904407736124

`(A199111(2*n)+1)/2`
-/

namespace A199562.P2026234904407736124
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199111 (2 * n) + 1 : ℚ) / 2

end

end A199562.P2026234904407736124

namespace A199562

/-- `(A199111(2*n)+1)/2` -/
def P2026234904407736124.Spec : Prop :=
  ∀ n, P2026234904407736124.a n = (A199562 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2026234904407736124.correct : P2026234904407736124.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199562] [A199562.P2026234904407736124.a, A199562.P15949006940242913974.a] [A199111, A199111.P16186390846937489639.a]

end A199562

/-! ## A199562.P7872089956051982187

`(A212703(n+1)+A005843(n+1))/A005843(n+1)`
-/

namespace A199562.P7872089956051982187
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212703 (n + 1) + A005843 (n + 1) : ℚ) / (A005843 (n + 1) : ℚ)

end

end A199562.P7872089956051982187

namespace A199562

/-- `(A212703(n+1)+A005843(n+1))/A005843(n+1)` -/
def P7872089956051982187.Spec : Prop :=
  ∀ n, P7872089956051982187.a n = (A199562 n : ℚ)

end A199562

/-!
# A199563: a(n) = 5*9^n + 1.

The programs for A199563, the canonical program `A199563.P9596249538068406411` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199563 has offset 0).

The definition of A199563 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*9^n+1` (program `A199563.P9596249538068406411`, by `A199563.P9596249538068406411.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199563.P9596249538068406411

`5*9^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199563

/-- `5*9^n+1` -/
def P9596249538068406411.Spec : Prop :=
  ∀ n, (P9596249538068406411.a n : ℤ) = A199563 n

theorem P9596249538068406411.correct : P9596249538068406411.Spec := by
  intro n
  simp only [A199563]

end A199563

/-! ## A199563.P6783496499270292273

`ogf((6-14x)/(1-10x+9x^2))`
-/

namespace A199563.P6783496499270292273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -14] [1, -10, 9] n

end

end A199563.P6783496499270292273

namespace A199563

/-- `ogf((6-14x)/(1-10x+9x^2))` -/
def P6783496499270292273.Spec : Prop :=
  ∀ n, P6783496499270292273.a n = A199563 n

/-- Found by the tactic `generating_function`. -/
theorem P6783496499270292273.correct : P6783496499270292273.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199563, Nat.add_sub_cancel, A199563.P6783496499270292273.a, A199563.P9596249538068406411.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199563

/-! ## A199563.P13920982103278275093

`9*a(n-1)-8` with `a(0)=6`
-/

namespace A199563.P13920982103278275093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  9 * a (n - 1) - 8

end

end A199563.P13920982103278275093

namespace A199563

/-- `9*a(n-1)-8` -/
def P13920982103278275093.Spec : Prop :=
  ∀ n, P13920982103278275093.a n = A199563 n

/-- Found by the tactic `recursion_induction`. -/
theorem P13920982103278275093.correct : P13920982103278275093.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199563, Nat.add_sub_cancel, A199563.P13920982103278275093.a, A199563.P9596249538068406411.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199563, Nat.add_sub_cancel, A199563.P13920982103278275093.a, A199563.P9596249538068406411.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199563

/-! ## A199563.P7494515479171367863

`2*A135423(n)`
-/

namespace A199563.P7494515479171367863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A135423 n

end

end A199563.P7494515479171367863

namespace A199563

/-- `2*A135423(n)` -/
def P7494515479171367863.Spec : Prop :=
  ∀ n, P7494515479171367863.a n = A199563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7494515479171367863.correct : P7494515479171367863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199563] [A199563.P7494515479171367863.a, A199563.P9596249538068406411.a] [A135423, A135423.P2361747265217845887.a]

end A199563

/-! ## A199563.P6394301226570251318

`xor(3, 5*9^n)`
-/

namespace A199563.P6394301226570251318
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (5 * 9 ^ n)

end

end A199563.P6394301226570251318

namespace A199563

/-- `xor(3, 5*9^n)` -/
def P6394301226570251318.Spec : Prop :=
  ∀ n, (P6394301226570251318.a n : ℤ) = A199563 n

end A199563

/-! ## A199563.P3058948023087878254

`record[4-3*T(n-1,k)]` with `a(0)=6`
-/

namespace A199563.P3058948023087878254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  4 - 3 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199563.P3058948023087878254

namespace A199563

/-- `record[4-3*T(n-1,k)]` -/
def P3058948023087878254.Spec : Prop :=
  ∀ n, P3058948023087878254.a n = A199563 n

end A199563

/-! ## A199563.P14918878007078796112

`or(2, 5*9^n-1)`
-/

namespace A199563.P14918878007078796112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 ((5 * 9 ^ n : ℤ) - 1)

end

end A199563.P14918878007078796112

namespace A199563

/-- `or(2, 5*9^n-1)` -/
def P14918878007078796112.Spec : Prop :=
  ∀ n, P14918878007078796112.a n = A199563 n

end A199563

/-! ## A199563.P7631142363291458710

`a(n-1)/(1/3)²-8` with `a(0)=6`
-/

namespace A199563.P7631142363291458710
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [6] fun n a =>
  a (n - 1) / ((1 : ℚ) / 3) ^ 2 - 8

end

end A199563.P7631142363291458710

namespace A199563

/-- `a(n-1)/(1/3)²-8` -/
def P7631142363291458710.Spec : Prop :=
  ∀ n, P7631142363291458710.a n = (A199563 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7631142363291458710.correct : P7631142363291458710.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199563, Nat.add_sub_cancel, A199563.P7631142363291458710.a, A199563.P9596249538068406411.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199563, Nat.add_sub_cancel, A199563.P7631142363291458710.a, A199563.P9596249538068406411.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199563

/-! ## A199563.P16916071693424786999

`Δ[A104522(2*n)]`
-/

namespace A199563.P16916071693424786999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104522 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199563.P16916071693424786999

namespace A199563

/-- `Δ[A104522(2*n)]` -/
def P16916071693424786999.Spec : Prop :=
  ∀ n, P16916071693424786999.a n = A199563 n

end A199563

/-! ## A199563.P9110540055335468123

`2*(A255043(n)+1)`
-/

namespace A199563.P9110540055335468123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A255043 n + 1)

end

end A199563.P9110540055335468123

namespace A199563

/-- `2*(A255043(n)+1)` -/
def P9110540055335468123.Spec : Prop :=
  ∀ n, P9110540055335468123.a n = A199563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9110540055335468123.correct : P9110540055335468123.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199563] [A199563.P9110540055335468123.a, A199563.P9596249538068406411.a] [A255043, A255043.P11816968028690220401.a]

end A199563

/-! ## A199563.P7211544361952204006

`2*A096019(2*n)`
-/

namespace A199563.P7211544361952204006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A096019 (2 * n)

end

end A199563.P7211544361952204006

namespace A199563

/-- `2*A096019(2*n)` -/
def P7211544361952204006.Spec : Prop :=
  ∀ n, P7211544361952204006.a n = A199563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7211544361952204006.correct : P7211544361952204006.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199563] [A199563.P7211544361952204006.a, A199563.P9596249538068406411.a] [A096019, A096019.P2970911028119401743.a]

end A199563

/-! ## A199563.P5959572227445363332

`2*A057198(Δ[n²])`
-/

namespace A199563.P5959572227445363332
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A057198 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199563.P5959572227445363332

namespace A199563

/-- `2*A057198(Δ[n²])` -/
def P5959572227445363332.Spec : Prop :=
  ∀ n, P5959572227445363332.a n = A199563 n

end A199563

/-! ## A199563.P13049622035168421807

`record[A084244(n+1)+1]`
-/

namespace A199563.P13049622035168421807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084244 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199563.P13049622035168421807

namespace A199563

/-- `record[A084244(n+1)+1]` -/
def P13049622035168421807.Spec : Prop :=
  ∀ n, P13049622035168421807.a n = A199563 n

end A199563

/-! ## A199563.P15269479656731094331

`2*(A134931(2*n)+2)`
-/

namespace A199563.P15269479656731094331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A134931 (2 * n) + 2)

end

end A199563.P15269479656731094331

namespace A199563

/-- `2*(A134931(2*n)+2)` -/
def P15269479656731094331.Spec : Prop :=
  ∀ n, P15269479656731094331.a n = A199563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15269479656731094331.correct : P15269479656731094331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199563] [A199563.P15269479656731094331.a, A199563.P9596249538068406411.a] [A134931, A134931.P9279205162419742414.a]

end A199563

/-! ## A199563.P16266042228897641333

`2*(A137340(2*n)+2)`
-/

namespace A199563.P16266042228897641333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A137340 (2 * n) + 2)

end

end A199563.P16266042228897641333

namespace A199563

/-- `2*(A137340(2*n)+2)` -/
def P16266042228897641333.Spec : Prop :=
  ∀ n, P16266042228897641333.a n = A199563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16266042228897641333.correct : P16266042228897641333.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199563] [A199563.P16266042228897641333.a, A199563.P9596249538068406411.a] [A137340, A137340.P8785401060333508904.a]

end A199563

/-! ## A199563.P13339693827727684504

`2*(A060816(2*n+1)+1)`
-/

namespace A199563.P13339693827727684504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A060816 (2 * n + 1) + 1)

end

end A199563.P13339693827727684504

namespace A199563

/-- `2*(A060816(2*n+1)+1)` -/
def P13339693827727684504.Spec : Prop :=
  ∀ n, P13339693827727684504.a n = A199563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13339693827727684504.correct : P13339693827727684504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199563] [A199563.P13339693827727684504.a, A199563.P9596249538068406411.a] [A060816, A060816.P7165518551279609164.a]

end A199563

/-! ## A199563.P15649927313738464031

`(A199678(n)+1)/2`
-/

namespace A199563.P15649927313738464031
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199678 n + 1 : ℚ) / 2

end

end A199563.P15649927313738464031

namespace A199563

/-- `(A199678(n)+1)/2` -/
def P15649927313738464031.Spec : Prop :=
  ∀ n, P15649927313738464031.a n = (A199563 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15649927313738464031.correct : P15649927313738464031.Spec := by
  intro n
  simp only [A199563, Nat.add_sub_cancel, A199563.P15649927313738464031.a, A199563.P9596249538068406411.a, A199678, A199678.P7824812013340244602.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199563

/-! ## A199563.P2787621696970122557

`(A198967(n)+3)/2`
-/

namespace A199563.P2787621696970122557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A198967 n + 3 : ℚ) / 2

end

end A199563.P2787621696970122557

namespace A199563

/-- `(A198967(n)+3)/2` -/
def P2787621696970122557.Spec : Prop :=
  ∀ n, P2787621696970122557.a n = (A199563 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2787621696970122557.correct : P2787621696970122557.Spec := by
  intro n
  simp only [A199563, Nat.add_sub_cancel, A199563.P2787621696970122557.a, A199563.P9596249538068406411.a, A198967, A198967.P10782961573647576041.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199563

/-!
# A199564: a(n) = 6*9^n+1.

The programs for A199564, the canonical program `A199564.P13221447657266508258` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199564 has offset 0).

The definition of A199564 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*9^n+1` (program `A199564.P13221447657266508258`, by `A199564.P13221447657266508258.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199564.P13221447657266508258

`6*9^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199564

/-- `6*9^n+1` -/
def P13221447657266508258.Spec : Prop :=
  ∀ n, (P13221447657266508258.a n : ℤ) = A199564 n

theorem P13221447657266508258.correct : P13221447657266508258.Spec := by
  intro n
  simp only [A199564]

end A199564

/-! ## A199564.P13535288285420688746

`ogf((7-15x)/(1-10x+9x^2))`
-/

namespace A199564.P13535288285420688746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -15] [1, -10, 9] n

end

end A199564.P13535288285420688746

namespace A199564

/-- `ogf((7-15x)/(1-10x+9x^2))` -/
def P13535288285420688746.Spec : Prop :=
  ∀ n, P13535288285420688746.a n = A199564 n

/-- Found by the tactic `generating_function`. -/
theorem P13535288285420688746.correct : P13535288285420688746.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199564, Nat.add_sub_cancel, A199564.P13535288285420688746.a, A199564.P13221447657266508258.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199564

/-! ## A199564.P1106410202690771445

`9*a(n-1)-8` with `a(0)=7`
-/

namespace A199564.P1106410202690771445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  9 * a (n - 1) - 8

end

end A199564.P1106410202690771445

namespace A199564

/-- `9*a(n-1)-8` -/
def P1106410202690771445.Spec : Prop :=
  ∀ n, P1106410202690771445.a n = A199564 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1106410202690771445.correct : P1106410202690771445.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199564, Nat.add_sub_cancel, A199564.P1106410202690771445.a, A199564.P13221447657266508258.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199564, Nat.add_sub_cancel, A199564.P1106410202690771445.a, A199564.P13221447657266508258.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199564

/-! ## A199564.P4510280410981199987

`or(1, 6*9^n)`
-/

namespace A199564.P4510280410981199987
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (6 * 9 ^ n)

end

end A199564.P4510280410981199987

namespace A199564

/-- `or(1, 6*9^n)` -/
def P4510280410981199987.Spec : Prop :=
  ∀ n, (P4510280410981199987.a n : ℤ) = A199564 n

end A199564

/-! ## A199564.P6698057626400879210

`xor(1, 6*9^n)`
-/

namespace A199564.P6698057626400879210
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (6 * 9 ^ n)

end

end A199564.P6698057626400879210

namespace A199564

/-- `xor(1, 6*9^n)` -/
def P6698057626400879210.Spec : Prop :=
  ∀ n, (P6698057626400879210.a n : ℤ) = A199564 n

end A199564

/-! ## A199564.P6660726987109035592

`record[4-3*T(n-1,k)]` with `a(0)=7`
-/

namespace A199564.P6660726987109035592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7] fun n f1 =>
  4 - 3 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199564.P6660726987109035592

namespace A199564

/-- `record[4-3*T(n-1,k)]` -/
def P6660726987109035592.Spec : Prop :=
  ∀ n, P6660726987109035592.a n = A199564 n

end A199564

/-! ## A199564.P17030411267212834153

`record[4-3*T(n-1,k-1)]` with `a(0)=7`
-/

namespace A199564.P17030411267212834153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7] fun n f1 =>
  4 - 3 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199564.P17030411267212834153

namespace A199564

/-- `record[4-3*T(n-1,k-1)]` -/
def P17030411267212834153.Spec : Prop :=
  ∀ n, P17030411267212834153.a n = A199564 n

end A199564

/-! ## A199564.P8665449869278951377

`abs(record[9*T(n-1,k)]+1)` with `a(0)=6`
-/

namespace A199564.P8665449869278951377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6] fun n f1 =>
  9 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A199564.P8665449869278951377

namespace A199564

/-- `abs(record[9*T(n-1,k)]+1)` -/
def P8665449869278951377.Spec : Prop :=
  ∀ n, (P8665449869278951377.a n : ℤ) = A199564 n

end A199564

/-! ## A199564.P13663415768460287021

`lcm(9, a(n-1))-8` with `a(0)=7`
-/

namespace A199564.P13663415768460287021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  (Int.lcm 9 (a (n - 1)) : ℤ) - 8

end

end A199564.P13663415768460287021

namespace A199564

/-- `lcm(9, a(n-1))-8` -/
def P13663415768460287021.Spec : Prop :=
  ∀ n, P13663415768460287021.a n = A199564 n

end A199564

/-! ## A199564.P18032013820907923094

`Δ[record[∑[(-3)^n]]+n+1]`
-/

namespace A199564.P18032013820907923094
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-3) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199564.P18032013820907923094

namespace A199564

/-- `Δ[record[∑[(-3)^n]]+n+1]` -/
def P18032013820907923094.Spec : Prop :=
  ∀ n, P18032013820907923094.a n = A199564 n

end A199564

/-! ## A199564.P6822272796735937021

`a(n-1)/(1/3)²-8` with `a(0)=7`
-/

namespace A199564.P6822272796735937021
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [7] fun n a =>
  a (n - 1) / ((1 : ℚ) / 3) ^ 2 - 8

end

end A199564.P6822272796735937021

namespace A199564

/-- `a(n-1)/(1/3)²-8` -/
def P6822272796735937021.Spec : Prop :=
  ∀ n, P6822272796735937021.a n = (A199564 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P6822272796735937021.correct : P6822272796735937021.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199564, Nat.add_sub_cancel, A199564.P6822272796735937021.a, A199564.P13221447657266508258.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199564, Nat.add_sub_cancel, A199564.P6822272796735937021.a, A199564.P13221447657266508258.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199564

/-! ## A199564.P5767453025133364773

`A081632(Δ[n²])`
-/

namespace A199564.P5767453025133364773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081632 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199564.P5767453025133364773

namespace A199564

/-- `A081632(Δ[n²])` -/
def P5767453025133364773.Spec : Prop :=
  ∀ n, P5767453025133364773.a n = A199564 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5767453025133364773.correct : P5767453025133364773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199564] [A199564.P5767453025133364773.f1, A199564.P5767453025133364773.a, A199564.P13221447657266508258.a] [A081632, A081632.P10890117824861279305.a]

end A199564

/-! ## A199564.P9830973738713254318

`Δ[A047926(2*n)]`
-/

namespace A199564.P9830973738713254318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047926 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199564.P9830973738713254318

namespace A199564

/-- `Δ[A047926(2*n)]` -/
def P9830973738713254318.Spec : Prop :=
  ∀ n, P9830973738713254318.a n = A199564 n

end A199564

/-! ## A199564.P9354585051368602935

`Δ[A338186(n)/2]`
-/

namespace A199564.P9354585051368602935
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A338186 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199564.P9354585051368602935

namespace A199564

/-- `Δ[A338186(n)/2]` -/
def P9354585051368602935.Spec : Prop :=
  ∀ n, P9354585051368602935.a n = (A199564 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9354585051368602935.correct : P9354585051368602935.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199564] [A199564.P9354585051368602935.f1, A199564.P9354585051368602935.a, A199564.P13221447657266508258.a] [A338186, A338186.P9868952434657706430.a]

end A199564

/-! ## A199564.P14921067066735916136

`Δ[A164039(Δ[n²])]`
-/

namespace A199564.P14921067066735916136
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164039 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199564.P14921067066735916136

namespace A199564

/-- `Δ[A164039(Δ[n²])]` -/
def P14921067066735916136.Spec : Prop :=
  ∀ n, P14921067066735916136.a n = A199564 n

end A199564

/-! ## A199564.P6239975819920330202

`Δ[A243513(Δ[n²])]`
-/

namespace A199564.P6239975819920330202
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243513 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199564.P6239975819920330202

namespace A199564

/-- `Δ[A243513(Δ[n²])]` -/
def P6239975819920330202.Spec : Prop :=
  ∀ n, P6239975819920330202.a n = A199564 n

end A199564

/-! ## A199564.P6436244734034800198

`A052919(2*(n+1))`
-/

namespace A199564.P6436244734034800198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052919 (2 * (n + 1))

end

end A199564.P6436244734034800198

namespace A199564

/-- `A052919(2*(n+1))` -/
def P6436244734034800198.Spec : Prop :=
  ∀ n, P6436244734034800198.a n = A199564 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6436244734034800198.correct : P6436244734034800198.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199564] [A199564.P6436244734034800198.a, A199564.P13221447657266508258.a] [A052919, A052919.P10447713765188693554.a]

end A199564

/-! ## A199564.P4242177639266338110

`A100702(2*(n+1))`
-/

namespace A199564.P4242177639266338110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100702 (2 * (n + 1))

end

end A199564.P4242177639266338110

namespace A199564

/-- `A100702(2*(n+1))` -/
def P4242177639266338110.Spec : Prop :=
  ∀ n, P4242177639266338110.a n = A199564 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4242177639266338110.correct : P4242177639266338110.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199564] [A199564.P4242177639266338110.a, A199564.P13221447657266508258.a] [A100702, A100702.P932307620097519804.a]

end A199564

/-! ## A199564.P5971283837231690651

`A062547(3*(n+1)+n)`
-/

namespace A199564.P5971283837231690651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062547 (3 * (n + 1) + n)

end

end A199564.P5971283837231690651

namespace A199564

/-- `A062547(3*(n+1)+n)` -/
def P5971283837231690651.Spec : Prop :=
  ∀ n, P5971283837231690651.a n = A199564 n

end A199564

/-! ## A199564.P2223459896073616913

`A072134(3*(n+1)+n)`
-/

namespace A199564.P2223459896073616913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072134 (3 * (n + 1) + n)

end

end A199564.P2223459896073616913

namespace A199564

/-- `A072134(3*(n+1)+n)` -/
def P2223459896073616913.Spec : Prop :=
  ∀ n, P2223459896073616913.a n = A199564 n

end A199564

/-!
# A199565: a(n) = (7*9^n + 1)/4.

The programs for A199565, the canonical program `A199565.P11460274149713490024` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199565 has offset 0).

The definition of A199565 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7*9^n+1)/4` (program `A199565.P15894864538340848528`, by `A199565.P15894864538340848528.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199565.P4218170385934832730

`ogf((2-4x)/(1-10x+9x^2))`
-/

namespace A199565.P4218170385934832730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -4] [1, -10, 9] n

end

end A199565.P4218170385934832730

namespace A199565

/-- `ogf((2-4x)/(1-10x+9x^2))` -/
def P4218170385934832730.Spec : Prop :=
  ∀ n, P4218170385934832730.a n = A199565 n

/-- Found by the tactic `generating_function`. -/
theorem P4218170385934832730.correct : P4218170385934832730.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199565, Nat.add_sub_cancel, A199565.P4218170385934832730.a, A199565.P11460274149713490024.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199565

/-! ## A199565.P11460274149713490024

`9*a(n-1)-2` with `a(0)=2`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199565

/-- `9*a(n-1)-2` -/
def P11460274149713490024.Spec : Prop :=
  ∀ n, P11460274149713490024.a n = A199565 n

theorem P11460274149713490024.correct : P11460274149713490024.Spec := by
  intro n
  simp only [A199565]

end A199565

/-! ## A199565.P14690979159597126410

`2*A187709(n)`
-/

namespace A199565.P14690979159597126410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A187709 n

end

end A199565.P14690979159597126410

namespace A199565

/-- `2*A187709(n)` -/
def P14690979159597126410.Spec : Prop :=
  ∀ n, P14690979159597126410.a n = A199565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14690979159597126410.correct : P14690979159597126410.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199565] [A199565.P14690979159597126410.a, A199565.P11460274149713490024.a] [A187709, A187709.P7602302860313164779.a]

end A199565

/-! ## A199565.P17035704841151539295

`A199566(n)/2`
-/

namespace A199565.P17035704841151539295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199566 n : ℚ) / 2

end

end A199565.P17035704841151539295

namespace A199565

/-- `A199566(n)/2` -/
def P17035704841151539295.Spec : Prop :=
  ∀ n, P17035704841151539295.a n = (A199565 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17035704841151539295.correct : P17035704841151539295.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199565] [A199565.P17035704841151539295.a, A199565.P11460274149713490024.a] [A199566, A199566.P12774200198098958796.a]

end A199565

/-! ## A199565.P15894864538340848528

`(7*9^n+1)/4`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A199565.P15894864538340848528
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 * 9 ^ n + 1 : ℚ) / 4

end

end A199565.P15894864538340848528

namespace A199565

/-- `(7*9^n+1)/4` -/
def P15894864538340848528.Spec : Prop :=
  ∀ n, P15894864538340848528.a n = (A199565 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15894864538340848528.correct : P15894864538340848528.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199565, Nat.add_sub_cancel, A199565.P15894864538340848528.a, A199565.P11460274149713490024.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199565, Nat.add_sub_cancel, A199565.P15894864538340848528.a, A199565.P11460274149713490024.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199565

/-! ## A199565.P6482433223592825354

`lcm(9, a(n-1))-2` with `a(0)=2`
-/

namespace A199565.P6482433223592825354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (Int.lcm 9 (a (n - 1)) : ℤ) - 2

end

end A199565.P6482433223592825354

namespace A199565

/-- `lcm(9, a(n-1))-2` -/
def P6482433223592825354.Spec : Prop :=
  ∀ n, P6482433223592825354.a n = A199565 n

end A199565

/-! ## A199565.P17600657640635804567

`a(n-1)/(1/3)²-2` with `a(0)=2`
-/

namespace A199565.P17600657640635804567
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) / ((1 : ℚ) / 3) ^ 2 - 2

end

end A199565.P17600657640635804567

namespace A199565

/-- `a(n-1)/(1/3)²-2` -/
def P17600657640635804567.Spec : Prop :=
  ∀ n, P17600657640635804567.a n = (A199565 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17600657640635804567.correct : P17600657640635804567.Spec := by
  sequence_tactic Tactics.offset_window_closers [A199565] [A199565.P17600657640635804567.a, A199565.P11460274149713490024.a] []

end A199565

/-! ## A199565.P952545621983290979

`A096046(n)+1`
-/

namespace A199565.P952545621983290979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096046 n + 1

end

end A199565.P952545621983290979

namespace A199565

/-- `A096046(n)+1` -/
def P952545621983290979.Spec : Prop :=
  ∀ n, P952545621983290979.a n = A199565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P952545621983290979.correct : P952545621983290979.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199565] [A199565.P952545621983290979.a, A199565.P11460274149713490024.a] [A096046, A096046.P6688461106004607615.a]

end A199565

/-! ## A199565.P9493707674694290872

`∑[2*A270472(n)]`
-/

namespace A199565.P9493707674694290872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A270472 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199565.P9493707674694290872

namespace A199565

/-- `∑[2*A270472(n)]` -/
def P9493707674694290872.Spec : Prop :=
  ∀ n, P9493707674694290872.a n = A199565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9493707674694290872.correct : P9493707674694290872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199565] [A199565.P9493707674694290872.f1, A199565.P9493707674694290872.a, A199565.P11460274149713490024.a] [A270472, A270472.P16325178470554739452.a]

end A199565

/-! ## A199565.P1985991836831646106

`A066443(n)+9^n`
-/

namespace A199565.P1985991836831646106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066443 n + (9 ^ n : ℤ)

end

end A199565.P1985991836831646106

namespace A199565

/-- `A066443(n)+9^n` -/
def P1985991836831646106.Spec : Prop :=
  ∀ n, P1985991836831646106.a n = A199565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1985991836831646106.correct : P1985991836831646106.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199565] [A199565.P1985991836831646106.a, A199565.P11460274149713490024.a] [A066443, A066443.P4391103697561392204.a]

end A199565

/-! ## A199565.P8081517463585573873

`2*A153774(Δ[n²])`
-/

namespace A199565.P8081517463585573873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A153774 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199565.P8081517463585573873

namespace A199565

/-- `2*A153774(Δ[n²])` -/
def P8081517463585573873.Spec : Prop :=
  ∀ n, P8081517463585573873.a n = A199565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8081517463585573873.correct : P8081517463585573873.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199565] [A199565.P8081517463585573873.f1, A199565.P8081517463585573873.a, A199565.P11460274149713490024.a] [A153774, A153774.P5510192372821668034.a]

end A199565

/-! ## A199565.P3219613115211759001

`∑[2*A141495(2*n)]`
-/

namespace A199565.P3219613115211759001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A141495 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199565.P3219613115211759001

namespace A199565

/-- `∑[2*A141495(2*n)]` -/
def P3219613115211759001.Spec : Prop :=
  ∀ n, P3219613115211759001.a n = A199565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3219613115211759001.correct : P3219613115211759001.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199565] [A199565.P3219613115211759001.f1, A199565.P3219613115211759001.a, A199565.P11460274149713490024.a] [A141495, A141495.P3765445858878700180.a]

end A199565

/-! ## A199565.P2222817749151155066

`A307685(2*(n+1))-1`
-/

namespace A199565.P2222817749151155066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307685 (2 * (n + 1)) - 1

end

end A199565.P2222817749151155066

namespace A199565

/-- `A307685(2*(n+1))-1` -/
def P2222817749151155066.Spec : Prop :=
  ∀ n, P2222817749151155066.a n = A199565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2222817749151155066.correct : P2222817749151155066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199565] [A199565.P2222817749151155066.a, A199565.P11460274149713490024.a] [A307685, A307685.P5086455540853881870.a]

end A199565

/-! ## A199565.P9984535915476938451

`A108765(2*n)+1+n`
-/

namespace A199565.P9984535915476938451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108765 (2 * n) + 1 + (n : ℤ)

end

end A199565.P9984535915476938451

namespace A199565

/-- `A108765(2*n)+1+n` -/
def P9984535915476938451.Spec : Prop :=
  ∀ n, P9984535915476938451.a n = A199565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9984535915476938451.correct : P9984535915476938451.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199565] [A199565.P9984535915476938451.a, A199565.P11460274149713490024.a] [A108765, A108765.P12933998016334532285.a]

end A199565

/-! ## A199565.P15394550464314278734

`A103177(2*n)-(n+1)`
-/

namespace A199565.P15394550464314278734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103177 (2 * n) - (n + 1 : ℤ)

end

end A199565.P15394550464314278734

namespace A199565

/-- `A103177(2*n)-(n+1)` -/
def P15394550464314278734.Spec : Prop :=
  ∀ n, P15394550464314278734.a n = A199565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15394550464314278734.correct : P15394550464314278734.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199565] [A199565.P15394550464314278734.a, A199565.P11460274149713490024.a] [A103177, A103177.P11141601484557505012.a]

end A199565

/-! ## A199565.P5676721885115703584

`(7*A002452(n)+1)*sqrt(2)*sqrt(2)`
-/

namespace A199565.P5676721885115703584
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (7 * A002452 n + 1 : ℝ) * Real.sqrt (2 : ℝ) * Real.sqrt (2 : ℝ)

end

end A199565.P5676721885115703584

namespace A199565

/-- `(7*A002452(n)+1)*sqrt(2)*sqrt(2)` -/
def P5676721885115703584.Spec : Prop :=
  ∀ n, P5676721885115703584.a n = (A199565 n : ℝ)

end A199565

/-! ## A199565.P13002427241529819866

`A198964(n)-A096046(n)`
-/

namespace A199565.P13002427241529819866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198964 n - A096046 n

end

end A199565.P13002427241529819866

namespace A199565

/-- `A198964(n)-A096046(n)` -/
def P13002427241529819866.Spec : Prop :=
  ∀ n, P13002427241529819866.a n = A199565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13002427241529819866.correct : P13002427241529819866.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199565] [A199565.P13002427241529819866.a, A199565.P11460274149713490024.a] [A096046, A096046.P6688461106004607615.a, A198964, A198964.P17678775516085287165.a]

end A199565

/-! ## A199565.P11683716273626550207

`A024101(n)+A066443(n)+1`
-/

namespace A199565.P11683716273626550207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024101 n + (A066443 n + 1)

end

end A199565.P11683716273626550207

namespace A199565

/-- `A024101(n)+A066443(n)+1` -/
def P11683716273626550207.Spec : Prop :=
  ∀ n, P11683716273626550207.a n = A199565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11683716273626550207.correct : P11683716273626550207.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199565] [A199565.P11683716273626550207.a, A199565.P11460274149713490024.a] [A024101, A024101.P10200110673150781070.a, A066443, A066443.P4391103697561392204.a]

end A199565

/-! ## A199565.P2832525631433959603

`A102518(n+1)-A138894(n)`
-/

namespace A199565.P2832525631433959603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102518 (n + 1) - A138894 n

end

end A199565.P2832525631433959603

namespace A199565

/-- `A102518(n+1)-A138894(n)` -/
def P2832525631433959603.Spec : Prop :=
  ∀ n, P2832525631433959603.a n = A199565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2832525631433959603.correct : P2832525631433959603.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199565] [A199565.P2832525631433959603.a, A199565.P11460274149713490024.a] [A102518, A102518.P534865779481100969.a, A138894, A138894.P12448390314756401407.a]

end A199565

/-! ## A199565.P15415061965661064331

`A125857(n+2)-A191681(n)`
-/

namespace A199565.P15415061965661064331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125857 (n + 2) - A191681 n

end

end A199565.P15415061965661064331

namespace A199565

/-- `A125857(n+2)-A191681(n)` -/
def P15415061965661064331.Spec : Prop :=
  ∀ n, P15415061965661064331.a n = A199565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15415061965661064331.correct : P15415061965661064331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199565] [A199565.P15415061965661064331.a, A199565.P11460274149713490024.a] [A125857, A125857.P5662200129780675894.a, A191681, A191681.P8699073646742784318.a]

end A199565

/-!
# A199566: a(n) = (7*9^n + 1)/2.

The programs for A199566, the canonical program `A199566.P12774200198098958796` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199566 has offset 0).

The definition of A199566 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7*9^n+1)/2` (program `A199566.P16858200812822595347`, by `A199566.P16858200812822595347.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199566.P2349189279907031390

`ogf((4-8x)/(1-10x+9x^2))`
-/

namespace A199566.P2349189279907031390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -8] [1, -10, 9] n

end

end A199566.P2349189279907031390

namespace A199566

/-- `ogf((4-8x)/(1-10x+9x^2))` -/
def P2349189279907031390.Spec : Prop :=
  ∀ n, P2349189279907031390.a n = A199566 n

/-- Found by the tactic `generating_function`. -/
theorem P2349189279907031390.correct : P2349189279907031390.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199566, Nat.add_sub_cancel, A199566.P2349189279907031390.a, A199566.P12774200198098958796.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199566

/-! ## A199566.P12774200198098958796

`9*a(n-1)-4` with `a(0)=4`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199566

/-- `9*a(n-1)-4` -/
def P12774200198098958796.Spec : Prop :=
  ∀ n, P12774200198098958796.a n = A199566 n

theorem P12774200198098958796.correct : P12774200198098958796.Spec := by
  intro n
  simp only [A199566]

end A199566

/-! ## A199566.P9379148496750334592

`4*A187709(n)`
-/

namespace A199566.P9379148496750334592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A187709 n

end

end A199566.P9379148496750334592

namespace A199566

/-- `4*A187709(n)` -/
def P9379148496750334592.Spec : Prop :=
  ∀ n, P9379148496750334592.a n = A199566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9379148496750334592.correct : P9379148496750334592.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199566] [A199566.P9379148496750334592.a, A199566.P12774200198098958796.a] [A187709, A187709.P7602302860313164779.a]

end A199566

/-! ## A199566.P16858200812822595347

`(7*9^n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A199566.P16858200812822595347
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 * 9 ^ n + 1 : ℚ) / 2

end

end A199566.P16858200812822595347

namespace A199566

/-- `(7*9^n+1)/2` -/
def P16858200812822595347.Spec : Prop :=
  ∀ n, P16858200812822595347.a n = (A199566 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16858200812822595347.correct : P16858200812822595347.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199566, Nat.add_sub_cancel, A199566.P16858200812822595347.a, A199566.P12774200198098958796.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199566, Nat.add_sub_cancel, A199566.P16858200812822595347.a, A199566.P12774200198098958796.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199566

/-! ## A199566.P14763971220454160113

`lcm(9, a(n-1))-4` with `a(0)=4`
-/

namespace A199566.P14763971220454160113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  (Int.lcm 9 (a (n - 1)) : ℤ) - 4

end

end A199566.P14763971220454160113

namespace A199566

/-- `lcm(9, a(n-1))-4` -/
def P14763971220454160113.Spec : Prop :=
  ∀ n, P14763971220454160113.a n = A199566 n

end A199566

/-! ## A199566.P7535733980010192600

`a(n-1)/(1/3)²-4` with `a(0)=4`
-/

namespace A199566.P7535733980010192600
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4] fun n a =>
  a (n - 1) / ((1 : ℚ) / 3) ^ 2 - 4

end

end A199566.P7535733980010192600

namespace A199566

/-- `a(n-1)/(1/3)²-4` -/
def P7535733980010192600.Spec : Prop :=
  ∀ n, P7535733980010192600.a n = (A199566 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P7535733980010192600.correct : P7535733980010192600.Spec := by
  sequence_tactic Tactics.offset_window_closers [A199566] [A199566.P7535733980010192600.a, A199566.P12774200198098958796.a] []

end A199566

/-! ## A199566.P17882408018604213142

`record[2-a(n-1)/cot(atan(3))]` with `a(0)=4`
-/

namespace A199566.P17882408018604213142
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [4] fun n f1 =>
  2 - f1 (n - 1) / Real.cot (Real.arctan (3 : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199566.P17882408018604213142

namespace A199566

/-- `record[2-a(n-1)/cot(atan(3))]` -/
def P17882408018604213142.Spec : Prop :=
  ∀ n, P17882408018604213142.a n = (A199566 n : ℝ)

end A199566

/-! ## A199566.P15903888011813974828

`A198964(n)+1`
-/

namespace A199566.P15903888011813974828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198964 n + 1

end

end A199566.P15903888011813974828

namespace A199566

/-- `A198964(n)+1` -/
def P15903888011813974828.Spec : Prop :=
  ∀ n, P15903888011813974828.a n = A199566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15903888011813974828.correct : P15903888011813974828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199566] [A199566.P15903888011813974828.a, A199566.P12774200198098958796.a] [A198964, A198964.P17678775516085287165.a]

end A199566

/-! ## A199566.P10290430131885520122

`A199109(2*n)`
-/

namespace A199566.P10290430131885520122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199109 (2 * n)

end

end A199566.P10290430131885520122

namespace A199566

/-- `A199109(2*n)` -/
def P10290430131885520122.Spec : Prop :=
  ∀ n, P10290430131885520122.a n = A199566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10290430131885520122.correct : P10290430131885520122.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199566] [A199566.P10290430131885520122.a, A199566.P12774200198098958796.a] [A199109, A199109.P6137584353103682020.a]

end A199566

/-! ## A199566.P12696366721229572508

`2*A199565(n)`
-/

namespace A199566.P12696366721229572508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A199565 n

end

end A199566.P12696366721229572508

namespace A199566

/-- `2*A199565(n)` -/
def P12696366721229572508.Spec : Prop :=
  ∀ n, P12696366721229572508.a n = A199566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12696366721229572508.correct : P12696366721229572508.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199566] [A199566.P12696366721229572508.a, A199566.P12774200198098958796.a] [A199565, A199565.P11460274149713490024.a]

end A199566

/-! ## A199566.P3269927070221048095

`∑[4*A270472(n)]`
-/

namespace A199566.P3269927070221048095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A270472 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199566.P3269927070221048095

namespace A199566

/-- `∑[4*A270472(n)]` -/
def P3269927070221048095.Spec : Prop :=
  ∀ n, P3269927070221048095.a n = A199566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3269927070221048095.correct : P3269927070221048095.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199566] [A199566.P3269927070221048095.f1, A199566.P3269927070221048095.a, A199566.P12774200198098958796.a] [A270472, A270472.P16325178470554739452.a]

end A199566

/-! ## A199566.P11735480149977792488

`2*(A096046(n)+1)`
-/

namespace A199566.P11735480149977792488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A096046 n + 1)

end

end A199566.P11735480149977792488

namespace A199566

/-- `2*(A096046(n)+1)` -/
def P11735480149977792488.Spec : Prop :=
  ∀ n, P11735480149977792488.a n = A199566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11735480149977792488.correct : P11735480149977792488.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199566] [A199566.P11735480149977792488.a, A199566.P12774200198098958796.a] [A096046, A096046.P6688461106004607615.a]

end A199566

/-! ## A199566.P8497945360198650222

`A237930(2*n)+1`
-/

namespace A199566.P8497945360198650222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237930 (2 * n) + 1

end

end A199566.P8497945360198650222

namespace A199566

/-- `A237930(2*n)+1` -/
def P8497945360198650222.Spec : Prop :=
  ∀ n, P8497945360198650222.a n = A199566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8497945360198650222.correct : P8497945360198650222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199566] [A199566.P8497945360198650222.a, A199566.P12774200198098958796.a] [A237930, A237930.P5739970659027604130.a]

end A199566

/-! ## A199566.P14043739194448531870

`A116952(2*n)+3`
-/

namespace A199566.P14043739194448531870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116952 (2 * n) + 3

end

end A199566.P14043739194448531870

namespace A199566

/-- `A116952(2*n)+3` -/
def P14043739194448531870.Spec : Prop :=
  ∀ n, P14043739194448531870.a n = A199566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14043739194448531870.correct : P14043739194448531870.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199566] [A199566.P14043739194448531870.a, A199566.P12774200198098958796.a] [A116952, A116952.P6732855399248185630.a]

end A199566

/-! ## A199566.P5377592141183103645

`7*A191681(n)+4`
-/

namespace A199566.P5377592141183103645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A191681 n + 4

end

end A199566.P5377592141183103645

namespace A199566

/-- `7*A191681(n)+4` -/
def P5377592141183103645.Spec : Prop :=
  ∀ n, P5377592141183103645.a n = A199566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5377592141183103645.correct : P5377592141183103645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199566] [A199566.P5377592141183103645.a, A199566.P12774200198098958796.a] [A191681, A191681.P8699073646742784318.a]

end A199566

/-! ## A199566.P2459472079841483158

`4*A153774(2*n+1)`
-/

namespace A199566.P2459472079841483158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A153774 (2 * n + 1)

end

end A199566.P2459472079841483158

namespace A199566

/-- `4*A153774(2*n+1)` -/
def P2459472079841483158.Spec : Prop :=
  ∀ n, P2459472079841483158.a n = A199566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2459472079841483158.correct : P2459472079841483158.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199566] [A199566.P2459472079841483158.a, A199566.P12774200198098958796.a] [A153774, A153774.P5510192372821668034.a]

end A199566

/-! ## A199566.P15914271915393828321

`A329774(A016933(n))+1`
-/

namespace A199566.P15914271915393828321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329774 (A016933 n).toNat + 1

end

end A199566.P15914271915393828321

namespace A199566

/-- `A329774(A016933(n))+1` -/
def P15914271915393828321.Spec : Prop :=
  ∀ n, P15914271915393828321.a n = A199566 n

end A199566

/-! ## A199566.P14112828653456251066

`A083884(n+1)-A001019(n)`
-/

namespace A199566.P14112828653456251066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083884 (n + 1) - A001019 n

end

end A199566.P14112828653456251066

namespace A199566

/-- `A083884(n+1)-A001019(n)` -/
def P14112828653456251066.Spec : Prop :=
  ∀ n, P14112828653456251066.a n = A199566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14112828653456251066.correct : P14112828653456251066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199566] [A199566.P14112828653456251066.a, A199566.P12774200198098958796.a] [A001019, A001019.P4632907595368420400.a, A083884, A083884.P3536560358876351984.a]

end A199566

/-! ## A199566.P10708827025695429057

`A067403(n+1)-A096053(n)`
-/

namespace A199566.P10708827025695429057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067403 (n + 1) - A096053 n

end

end A199566.P10708827025695429057

namespace A199566

/-- `A067403(n+1)-A096053(n)` -/
def P10708827025695429057.Spec : Prop :=
  ∀ n, P10708827025695429057.a n = A199566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10708827025695429057.correct : P10708827025695429057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199566] [A199566.P10708827025695429057.a, A199566.P12774200198098958796.a] [A067403, A067403.P12132422777078760067.a, A096053, A096053.P13732010011741541308.a]

end A199566

/-! ## A199566.P17708901021350477053

`Δ[Δ[A002754(n)]-A002754(n)]`
-/

namespace A199566.P17708901021350477053
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002754 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A002754 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199566.P17708901021350477053

namespace A199566

/-- `Δ[Δ[A002754(n)]-A002754(n)]` -/
def P17708901021350477053.Spec : Prop :=
  ∀ n, P17708901021350477053.a n = A199566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17708901021350477053.correct : P17708901021350477053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199566] [A199566.P17708901021350477053.f2, A199566.P17708901021350477053.f1, A199566.P17708901021350477053.a, A199566.P12774200198098958796.a] [A002754, A002754.P3770232486844332547.a]

end A199566

/-!
# A199567: a(n) = 7*9^n + 1.

The programs for A199567, the canonical program `A199567.P14843834321366965590` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199567 has offset 0).

The definition of A199567 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7*9^n+1` (program `A199567.P14843834321366965590`, by `A199567.P14843834321366965590.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199567.P14843834321366965590

`7*9^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199567

/-- `7*9^n+1` -/
def P14843834321366965590.Spec : Prop :=
  ∀ n, (P14843834321366965590.a n : ℤ) = A199567 n

theorem P14843834321366965590.correct : P14843834321366965590.Spec := by
  intro n
  simp only [A199567]

end A199567

/-! ## A199567.P16175122185444653873

`ogf((8-16x)/(1-10x+9x^2))`
-/

namespace A199567.P16175122185444653873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -16] [1, -10, 9] n

end

end A199567.P16175122185444653873

namespace A199567

/-- `ogf((8-16x)/(1-10x+9x^2))` -/
def P16175122185444653873.Spec : Prop :=
  ∀ n, P16175122185444653873.a n = A199567 n

/-- Found by the tactic `generating_function`. -/
theorem P16175122185444653873.correct : P16175122185444653873.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199567, Nat.add_sub_cancel, A199567.P16175122185444653873.a, A199567.P14843834321366965590.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199567

/-! ## A199567.P11270689782473112799

`9*a(n-1)-8` with `a(0)=8`
-/

namespace A199567.P11270689782473112799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8] fun n a =>
  9 * a (n - 1) - 8

end

end A199567.P11270689782473112799

namespace A199567

/-- `9*a(n-1)-8` -/
def P11270689782473112799.Spec : Prop :=
  ∀ n, P11270689782473112799.a n = A199567 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11270689782473112799.correct : P11270689782473112799.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199567, Nat.add_sub_cancel, A199567.P11270689782473112799.a, A199567.P14843834321366965590.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199567, Nat.add_sub_cancel, A199567.P11270689782473112799.a, A199567.P14843834321366965590.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199567

/-! ## A199567.P15627823564459011935

`2*A199566(n)`
-/

namespace A199567.P15627823564459011935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A199566 n

end

end A199567.P15627823564459011935

namespace A199567

/-- `2*A199566(n)` -/
def P15627823564459011935.Spec : Prop :=
  ∀ n, P15627823564459011935.a n = A199567 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15627823564459011935.correct : P15627823564459011935.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199567] [A199567.P15627823564459011935.a, A199567.P14843834321366965590.a] [A199566, A199566.P12774200198098958796.a]

end A199567

/-! ## A199567.P17881446303673062829

`8*A187709(n)`
-/

namespace A199567.P17881446303673062829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A187709 n

end

end A199567.P17881446303673062829

namespace A199567

/-- `8*A187709(n)` -/
def P17881446303673062829.Spec : Prop :=
  ∀ n, P17881446303673062829.a n = A199567 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17881446303673062829.correct : P17881446303673062829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199567] [A199567.P17881446303673062829.a, A199567.P14843834321366965590.a] [A187709, A187709.P7602302860313164779.a]

end A199567

/-! ## A199567.P75282868877495621

`4*(A096046(n)+1)`
-/

namespace A199567.P75282868877495621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A096046 n + 1)

end

end A199567.P75282868877495621

namespace A199567

/-- `4*(A096046(n)+1)` -/
def P75282868877495621.Spec : Prop :=
  ∀ n, P75282868877495621.a n = A199567 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P75282868877495621.correct : P75282868877495621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199567] [A199567.P75282868877495621.a, A199567.P14843834321366965590.a] [A096046, A096046.P6688461106004607615.a]

end A199567

/-! ## A199567.P16416199297120535526

`lcm(9, a(n-1))-8` with `a(0)=8`
-/

namespace A199567.P16416199297120535526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8] fun n a =>
  (Int.lcm 9 (a (n - 1)) : ℤ) - 8

end

end A199567.P16416199297120535526

namespace A199567

/-- `lcm(9, a(n-1))-8` -/
def P16416199297120535526.Spec : Prop :=
  ∀ n, P16416199297120535526.a n = A199567 n

end A199567

/-! ## A199567.P5764358112707464733

`a(n-1)/(1/3)²-8` with `a(0)=8`
-/

namespace A199567.P5764358112707464733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [8] fun n a =>
  a (n - 1) / ((1 : ℚ) / 3) ^ 2 - 8

end

end A199567.P5764358112707464733

namespace A199567

/-- `a(n-1)/(1/3)²-8` -/
def P5764358112707464733.Spec : Prop :=
  ∀ n, P5764358112707464733.a n = (A199567 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5764358112707464733.correct : P5764358112707464733.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199567, Nat.add_sub_cancel, A199567.P5764358112707464733.a, A199567.P14843834321366965590.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199567, Nat.add_sub_cancel, A199567.P5764358112707464733.a, A199567.P14843834321366965590.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199567

/-! ## A199567.P8226291981848876179

`A199110(2*n)`
-/

namespace A199567.P8226291981848876179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199110 (2 * n)

end

end A199567.P8226291981848876179

namespace A199567

/-- `A199110(2*n)` -/
def P8226291981848876179.Spec : Prop :=
  ∀ n, P8226291981848876179.a n = A199567 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8226291981848876179.correct : P8226291981848876179.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199567] [A199567.P8226291981848876179.a, A199567.P14843834321366965590.a] [A199110, A199110.P7196430325754821755.a]

end A199567

/-! ## A199567.P6024186282265176632

`4*A199565(n)`
-/

namespace A199567.P6024186282265176632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A199565 n

end

end A199567.P6024186282265176632

namespace A199567

/-- `4*A199565(n)` -/
def P6024186282265176632.Spec : Prop :=
  ∀ n, P6024186282265176632.a n = A199567 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6024186282265176632.correct : P6024186282265176632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199567] [A199567.P6024186282265176632.a, A199567.P14843834321366965590.a] [A199565, A199565.P11460274149713490024.a]

end A199567

/-! ## A199567.P4776841089922390233

`2*(A198964(n)+1)`
-/

namespace A199567.P4776841089922390233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A198964 n + 1)

end

end A199567.P4776841089922390233

namespace A199567

/-- `2*(A198964(n)+1)` -/
def P4776841089922390233.Spec : Prop :=
  ∀ n, P4776841089922390233.a n = A199567 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4776841089922390233.correct : P4776841089922390233.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199567] [A199567.P4776841089922390233.a, A199567.P14843834321366965590.a] [A198964, A198964.P17678775516085287165.a]

end A199567

/-! ## A199567.P17458909986224455122

`2*A199109(2*n)`
-/

namespace A199567.P17458909986224455122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A199109 (2 * n)

end

end A199567.P17458909986224455122

namespace A199567

/-- `2*A199109(2*n)` -/
def P17458909986224455122.Spec : Prop :=
  ∀ n, P17458909986224455122.a n = A199567 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17458909986224455122.correct : P17458909986224455122.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199567] [A199567.P17458909986224455122.a, A199567.P14843834321366965590.a] [A199109, A199109.P6137584353103682020.a]

end A199567

/-! ## A199567.P18393610013082681243

`2*(A237930(2*n)+1)`
-/

namespace A199567.P18393610013082681243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A237930 (2 * n) + 1)

end

end A199567.P18393610013082681243

namespace A199567

/-- `2*(A237930(2*n)+1)` -/
def P18393610013082681243.Spec : Prop :=
  ∀ n, P18393610013082681243.a n = A199567 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18393610013082681243.correct : P18393610013082681243.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199567] [A199567.P18393610013082681243.a, A199567.P14843834321366965590.a] [A237930, A237930.P5739970659027604130.a]

end A199567

/-! ## A199567.P9118241747763918700

`2*(A198965(n)/2+1)`
-/

namespace A199567.P9118241747763918700
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A198965 n : ℚ) / 2 + 1)

end

end A199567.P9118241747763918700

namespace A199567

/-- `2*(A198965(n)/2+1)` -/
def P9118241747763918700.Spec : Prop :=
  ∀ n, P9118241747763918700.a n = (A199567 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9118241747763918700.correct : P9118241747763918700.Spec := by
  intro n
  simp only [A199567, Nat.add_sub_cancel, A199567.P9118241747763918700.a, A199567.P14843834321366965590.a, A198965, A198965.P6618744621263069119.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199567

/-! ## A199567.P14761157143846142150

`8*A153774(2*n+1)`
-/

namespace A199567.P14761157143846142150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A153774 (2 * n + 1)

end

end A199567.P14761157143846142150

namespace A199567

/-- `8*A153774(2*n+1)` -/
def P14761157143846142150.Spec : Prop :=
  ∀ n, P14761157143846142150.a n = A199567 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14761157143846142150.correct : P14761157143846142150.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199567] [A199567.P14761157143846142150.a, A199567.P14843834321366965590.a] [A153774, A153774.P5510192372821668034.a]

end A199567

/-!
# A199569: Expansion 1/(1-x^2*cosech(x)) = Sum_{n>=0} a(n)*x^n/n!^2.

The programs for A199569, there is no canonical definition to state claims against.
-/

/-! ## A199569.P15334799149418975261

`n!*A112232(n!)`
-/

namespace A199569.P15334799149418975261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A112232 (Nat.factorial n)

end

end A199569.P15334799149418975261

/-!
# A199570: Table, each row contains the previous sequence in odd columns and the row number in even columns.

The programs for A199570, there is no canonical definition to state claims against.
-/

/-! ## A199570.P3526591597427730787

`A070939(A136480(A332520(n+1)²))`
-/

namespace A199570.P3526591597427730787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A136480 (A332520 (n + 1) ^ 2).toNat).toNat

end

end A199570.P3526591597427730787

/-! ## A199570.P18266866797796393114

`A316717(A049600(2*n))+A060682(n+2)`
-/

namespace A199570.P18266866797796393114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316717 (A049600 (2 * n)).toNat + A060682 (n + 2)

end

end A199570.P18266866797796393114

/-! ## A199570.P1704002877244817568

`A061358(3*n+4)+A014306(A022176(n))`
-/

namespace A199570.P1704002877244817568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061358 (3 * n + 4) + A014306 (A022176 n).toNat

end

end A199570.P1704002877244817568

/-! ## A199570.P17970834799770502888

`A061358(3*n+4)+A051903(A022174(n))`
-/

namespace A199570.P17970834799770502888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061358 (3 * n + 4) + A051903 (A022174 n).toNat

end

end A199570.P17970834799770502888

/-! ## A199570.P10078171458526162435

`A209229(2^n)+A001222(A051953(n+2))`
-/

namespace A199570.P10078171458526162435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (2 ^ n) + A001222 (A051953 (n + 2)).toNat

end

end A199570.P10078171458526162435

/-!
# A199571: Table version of the array of number of round trips of length L from any of the N vertices of the cycle graph C_N.

The programs for A199571, there is no canonical definition to state claims against.
-/

/-! ## A199571.P7649714845416019139

`and(A006093(A008958(n)), A109189(n))`
-/

namespace A199571.P7649714845416019139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006093 (A008958 n).toNat) (A109189 n)

end

end A199571.P7649714845416019139

/-! ## A199571.P1418966797489162542

`and(A053892(A335975(n)), A109189(n))`
-/

namespace A199571.P1418966797489162542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A053892 (A335975 n).toNat) (A109189 n)

end

end A199571.P1418966797489162542

/-! ## A199571.P6727801340634500100

`and(A053892(A335975(n)), A117316(n))`
-/

namespace A199571.P6727801340634500100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A053892 (A335975 n).toNat) (A117316 n)

end

end A199571.P6727801340634500100

/-! ## A199571.P9384179194497593244

`and(A109189(n), A204022(A217991(n+1)))`
-/

namespace A199571.P9384179194497593244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A109189 n) (A204022 (A217991 (n + 1)).toNat)

end

end A199571.P9384179194497593244

/-! ## A199571.P5560297043248721549

`and(A000027(A022183(n)), A114283(n))`
-/

namespace A199571.P5560297043248721549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000027 (A022183 n).toNat) (A114283 n)

end

end A199571.P5560297043248721549

/-!
# A199572: Number of round trips of length n on the cycle graph C_2 from any of the two vertices.

The programs for A199572, the canonical program `A199572.P895027333455452464` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199572 has offset 0).

The definition of A199572 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A199572.P895027333455452464

`ogf(1/(1-4x^2))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199572

/-- `ogf(1/(1-4x^2))` -/
def P895027333455452464.Spec : Prop :=
  ∀ n, P895027333455452464.a n = A199572 n

theorem P895027333455452464.correct : P895027333455452464.Spec := by
  intro n
  simp only [A199572]

end A199572

/-! ## A199572.P12648206973094290890

`2^(n-1)*(1+(-1)^n)`
-/

namespace A199572.P12648206973094290890
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (1 + (-1) ^ n : ℚ)

end

end A199572.P12648206973094290890

namespace A199572

/-- `2^(n-1)*(1+(-1)^n)` -/
def P12648206973094290890.Spec : Prop :=
  ∀ n, P12648206973094290890.a n = (A199572 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12648206973094290890.correct : P12648206973094290890.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199572, Nat.add_sub_cancel, A199572.P12648206973094290890.a, A199572.P895027333455452464.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A199572

/-! ## A199572.P6926148897931737504

`and(2, gcd(2, n))^n`
-/

namespace A199572.P6926148897931737504
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (Nat.gcd 2 n) ^ n

end

end A199572.P6926148897931737504

namespace A199572

/-- `and(2, gcd(2, n))^n` -/
def P6926148897931737504.Spec : Prop :=
  ∀ n, (P6926148897931737504.a n : ℤ) = A199572 n

end A199572

/-! ## A199572.P10499281320112262333

`log2(gcd(4, n²))^n`
-/

namespace A199572.P10499281320112262333
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 4 (n ^ 2) : ℝ) ^ n

end

end A199572.P10499281320112262333

namespace A199572

/-- `log2(gcd(4, n²))^n` -/
def P10499281320112262333.Spec : Prop :=
  ∀ n, P10499281320112262333.a n = (A199572 n : ℝ)

end A199572

/-! ## A199572.P8738459105936945582

`Δ[or(1, -n)]^n`
-/

namespace A199572.P8738459105936945582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (-(n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ n

end

end A199572.P8738459105936945582

namespace A199572

/-- `Δ[or(1, -n)]^n` -/
def P8738459105936945582.Spec : Prop :=
  ∀ n, P8738459105936945582.a n = A199572 n

end A199572

/-! ## A199572.P3509888251619513965

`ceil(acos(n%2))^n`
-/

namespace A199572.P3509888251619513965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arccos ((n % 2 : ℕ) : ℝ)⌉ ^ n

end

end A199572.P3509888251619513965

namespace A199572

/-- `ceil(acos(n%2))^n` -/
def P3509888251619513965.Spec : Prop :=
  ∀ n, P3509888251619513965.a n = A199572 n

end A199572

/-! ## A199572.P895746840789814510

`4*a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A199572.P895746840789814510
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  4 * a (n - 2)

end

end A199572.P895746840789814510

namespace A199572

/-- `4*a(n-2)` -/
def P895746840789814510.Spec : Prop :=
  ∀ n, (P895746840789814510.a n : ℤ) = A199572 n

/-- Found by the tactic `generating_function`. -/
theorem P895746840789814510.correct : P895746840789814510.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199572, Nat.add_sub_cancel, A199572.P895746840789814510.a, A199572.P895027333455452464.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199572

/-! ## A199572.P17715412964346270885

`Δ[2^∑[and(1, n)]]²`
-/

namespace A199572.P17715412964346270885
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A199572.P17715412964346270885

namespace A199572

/-- `Δ[2^∑[and(1, n)]]²` -/
def P17715412964346270885.Spec : Prop :=
  ∀ n, P17715412964346270885.a n = A199572 n

end A199572

/-! ## A199572.P8798240200072302462

`∑{p}[or(n, -2), #^n]`
-/

namespace A199572.P8798240200072302462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p ^ n

end

end A199572.P8798240200072302462

namespace A199572

/-- `∑{p}[or(n, -2), #^n]` -/
def P8798240200072302462.Spec : Prop :=
  ∀ n, (P8798240200072302462.a n : ℤ) = A199572 n

end A199572

/-! ## A199572.P5072266994934452303

`(2-2*and(1, n))^n`
-/

namespace A199572.P5072266994934452303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (2 * Nat.land 1 n : ℤ)) ^ n

end

end A199572.P5072266994934452303

namespace A199572

/-- `(2-2*and(1, n))^n` -/
def P5072266994934452303.Spec : Prop :=
  ∀ n, P5072266994934452303.a n = A199572 n

end A199572

/-! ## A199572.P18422916386177149852

`(xor(1, n-1)-n)^n`
-/

namespace A199572.P18422916386177149852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.xor 1 ((n : ℤ) - 1) - (n : ℤ)) ^ n

end

end A199572.P18422916386177149852

namespace A199572

/-- `(xor(1, n-1)-n)^n` -/
def P18422916386177149852.Spec : Prop :=
  ∀ n, P18422916386177149852.a n = A199572 n

end A199572

/-! ## A199572.P14569654090835011820

`∑[-a(n-1)]^n` with `a(0)=2`
-/

namespace A199572.P14569654090835011820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ n

end

end A199572.P14569654090835011820

namespace A199572

/-- `∑[-a(n-1)]^n` -/
def P14569654090835011820.Spec : Prop :=
  ∀ n, P14569654090835011820.a n = A199572 n

end A199572

/-! ## A199572.P16659251115192283389

`floor((2/xor(n, n+1))^n)`
-/

namespace A199572.P16659251115192283389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 / (Nat.xor n (n + 1) : ℚ)) ^ n⌋

end

end A199572.P16659251115192283389

namespace A199572

/-- `floor((2/xor(n, n+1))^n)` -/
def P16659251115192283389.Spec : Prop :=
  ∀ n, P16659251115192283389.a n = A199572 n

end A199572

/-! ## A199572.P9201108384148539053

`∑{p}[n+2, val(#², 2)^n]`
-/

namespace A199572.P9201108384148539053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (p ^ 2) 2 ^ n

end

end A199572.P9201108384148539053

namespace A199572

/-- `∑{p}[n+2, val(#², 2)^n]` -/
def P9201108384148539053.Spec : Prop :=
  ∀ n, (P9201108384148539053.a n : ℤ) = A199572 n

end A199572

/-! ## A199572.P13052141142728412384

`∑[floor(a(n-2))]^n` with `a(0)=2, a(1)=-2`

`floor` is left out, it is the identity on integers.
-/

namespace A199572.P13052141142728412384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, -2] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ n

end

end A199572.P13052141142728412384

namespace A199572

/-- `∑[floor(a(n-2))]^n` -/
def P13052141142728412384.Spec : Prop :=
  ∀ n, P13052141142728412384.a n = A199572 n

end A199572

/-! ## A199572.P2036287329829332443

`a(n-2)/(1/2)²` with `a(0)=1, a(1)=0`
-/

namespace A199572.P2036287329829332443
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 2) / ((1 : ℚ) / 2) ^ 2

end

end A199572.P2036287329829332443

namespace A199572

/-- `a(n-2)/(1/2)²` -/
def P2036287329829332443.Spec : Prop :=
  ∀ n, P2036287329829332443.a n = (A199572 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2036287329829332443.correct : P2036287329829332443.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199572, Nat.add_sub_cancel, A199572.P2036287329829332443.a, A199572.P895027333455452464.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199572

/-! ## A199572.P17669305078703177785

`((a(n-1)+2)%3)^n` with `a(0)=1`
-/

namespace A199572.P17669305078703177785
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ((a (n - 1) + 2) % 3) ^ n

end

end A199572.P17669305078703177785

namespace A199572

/-- `((a(n-1)+2)%3)^n` -/
def P17669305078703177785.Spec : Prop :=
  ∀ n, (P17669305078703177785.a n : ℤ) = A199572 n

end A199572

/-! ## A199572.P7540485905238316210

`(1-gcd(3, a(n-1)))^n` with `a(0)=1`
-/

namespace A199572.P7540485905238316210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 - (Int.gcd 3 (a (n - 1)) : ℤ)) ^ n

end

end A199572.P7540485905238316210

namespace A199572

/-- `(1-gcd(3, a(n-1)))^n` -/
def P7540485905238316210.Spec : Prop :=
  ∀ n, P7540485905238316210.a n = A199572 n

end A199572

/-! ## A199572.P13178876783813343260

`floor(2^(n-a(n-1)))` with `a(0)=1, a(1)=0`
-/

namespace A199572.P13178876783813343260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - a (n - 1) : ℤ)⌋

end

end A199572.P13178876783813343260

namespace A199572

/-- `floor(2^(n-a(n-1)))` -/
def P13178876783813343260.Spec : Prop :=
  ∀ n, P13178876783813343260.a n = A199572 n

end A199572

/-! ## A199572.P7094121033042643657

`∑{p}[1-a(n-1), #^n]` with `a(0)=2`
-/

namespace A199572.P7094121033042643657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p ^ n

end

end A199572.P7094121033042643657

namespace A199572

/-- `∑{p}[1-a(n-1), #^n]` -/
def P7094121033042643657.Spec : Prop :=
  ∀ n, (P7094121033042643657.a n : ℤ) = A199572 n

end A199572

/-!
# A199573: Number of round trips of length n from any of the four vertices of the cycle graph C_4.

The programs for A199573, the canonical program `A199573.P7551942741104263127` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199573 has offset 0).

The definition of A199573 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A199573.P7551942741104263127

`ogf((1-2x^2)/(1-4x^2))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199573

/-- `ogf((1-2x^2)/(1-4x^2))` -/
def P7551942741104263127.Spec : Prop :=
  ∀ n, P7551942741104263127.a n = A199573 n

theorem P7551942741104263127.correct : P7551942741104263127.Spec := by
  intro n
  simp only [A199573]

end A199573

/-! ## A199573.P4040027120661682403

`4*a(n-2)` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A199573.P4040027120661682403
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  4 * a (n - 2)

end

end A199573.P4040027120661682403

namespace A199573

/-- `4*a(n-2)` -/
def P4040027120661682403.Spec : Prop :=
  ∀ n, (P4040027120661682403.a n : ℤ) = A199573 n

/-- Found by the tactic `generating_function`. -/
theorem P4040027120661682403.correct : P4040027120661682403.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199573, Nat.add_sub_cancel, A199573.P4040027120661682403.a, A199573.P7551942741104263127.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199573

/-! ## A199573.P8476886557342515041

`round(2^(Δ[lcm(2, n)]-3))`
-/

namespace A199573.P8476886557342515041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 : ℚ) ^ ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - 3 : ℤ))

end

end A199573.P8476886557342515041

namespace A199573

/-- `round(2^(Δ[lcm(2, n)]-3))` -/
def P8476886557342515041.Spec : Prop :=
  ∀ n, P8476886557342515041.a n = A199573 n

end A199573

/-! ## A199573.P5612376471610864761

`ceil((-gcd(2, n))^n/2)`
-/

namespace A199573.P5612376471610864761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((-(Nat.gcd 2 n : ℤ)) ^ n : ℚ) / 2⌉

end

end A199573.P5612376471610864761

namespace A199573

/-- `ceil((-gcd(2, n))^n/2)` -/
def P5612376471610864761.Spec : Prop :=
  ∀ n, P5612376471610864761.a n = A199573 n

end A199573

/-! ## A199573.P8968836603426847322

`ceil((n%2-2)^n/2)`
-/

namespace A199573.P8968836603426847322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((((n % 2 : ℕ) : ℤ) - 2) ^ n : ℚ) / 2⌉

end

end A199573.P8968836603426847322

namespace A199573

/-- `ceil((n%2-2)^n/2)` -/
def P8968836603426847322.Spec : Prop :=
  ∀ n, P8968836603426847322.a n = A199573 n

end A199573

/-! ## A199573.P4579296095503927952

`ceil(Δ[or(1, -n)]^n/2)`
-/

namespace A199573.P4579296095503927952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (-(n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((f1 (n + 1) - f1 n) ^ n : ℚ) / 2⌉

end

end A199573.P4579296095503927952

namespace A199573

/-- `ceil(Δ[or(1, -n)]^n/2)` -/
def P4579296095503927952.Spec : Prop :=
  ∀ n, P4579296095503927952.a n = A199573 n

end A199573

/-! ## A199573.P4135127988370897121

`floor((1+or(n, -2)^n)/2)`
-/

namespace A199573.P4135127988370897121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + Int.lor (n : ℤ) (-2) ^ n : ℚ) / 2⌋

end

end A199573.P4135127988370897121

namespace A199573

/-- `floor((1+or(n, -2)^n)/2)` -/
def P4135127988370897121.Spec : Prop :=
  ∀ n, P4135127988370897121.a n = A199573 n

end A199573

/-! ## A199573.P4095476731655362932

`ceil(((-1)^n+1)^n/2)`
-/

namespace A199573.P4095476731655362932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((-1) ^ n + 1) ^ n : ℚ) / 2⌉

end

end A199573.P4095476731655362932

namespace A199573

/-- `ceil(((-1)^n+1)^n/2)` -/
def P4095476731655362932.Spec : Prop :=
  ∀ n, P4095476731655362932.a n = A199573 n

end A199573

/-! ## A199573.P5307469765737579744

`a(n-2)/(1/2)²` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A199573.P5307469765737579744
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  a (n - 2) / ((1 : ℚ) / 2) ^ 2

end

end A199573.P5307469765737579744

namespace A199573

/-- `a(n-2)/(1/2)²` -/
def P5307469765737579744.Spec : Prop :=
  ∀ n, P5307469765737579744.a n = (A199573 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5307469765737579744.correct : P5307469765737579744.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199573, Nat.add_sub_cancel, A199573.P5307469765737579744.a, A199573.P7551942741104263127.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199573

/-! ## A199573.P12059351599796720630

`lcm(2^(n-1), a(n-2))` with `a(0)=1, a(1)=0`
-/

namespace A199573.P12059351599796720630
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  Int.lcm (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ))) (a (n - 2) : ℤ)

end

end A199573.P12059351599796720630

namespace A199573

/-- `lcm(2^(n-1), a(n-2))` -/
def P12059351599796720630.Spec : Prop :=
  ∀ n, (P12059351599796720630.a n : ℤ) = A199573 n

end A199573

/-! ## A199573.P9590571582712152954

`and(1, n+1)*ceil(2^(n-1))`
-/

namespace A199573.P9590571582712152954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 (n + 1) : ℤ) * ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A199573.P9590571582712152954

namespace A199573

/-- `and(1, n+1)*ceil(2^(n-1))` -/
def P9590571582712152954.Spec : Prop :=
  ∀ n, P9590571582712152954.a n = A199573 n

end A199573

/-! ## A199573.P6349155826060311804

`round(2^(n-1)*and(1, n+1))`
-/

namespace A199573.P6349155826060311804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (Nat.land 1 (n + 1) : ℚ))

end

end A199573.P6349155826060311804

namespace A199573

/-- `round(2^(n-1)*and(1, n+1))` -/
def P6349155826060311804.Spec : Prop :=
  ∀ n, P6349155826060311804.a n = A199573 n

end A199573

/-! ## A199573.P7016477101224507903

`and(a(n-1)-1, 2^(n-1))` with `a(0)=1`
-/

namespace A199573.P7016477101224507903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land (a (n - 1) - 1) (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)))

end

end A199573.P7016477101224507903

namespace A199573

/-- `and(a(n-1)-1, 2^(n-1))` -/
def P7016477101224507903.Spec : Prop :=
  ∀ n, P7016477101224507903.a n = A199573 n

end A199573

/-! ## A199573.P1253203510982108444

`floor(a(n-2)/(1-3/4))` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A199573.P1253203510982108444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  ⌊(a (n - 2) : ℚ) / (1 - (3 : ℚ) / 4)⌋

end

end A199573.P1253203510982108444

namespace A199573

/-- `floor(a(n-2)/(1-3/4))` -/
def P1253203510982108444.Spec : Prop :=
  ∀ n, P1253203510982108444.a n = A199573 n

end A199573

/-! ## A199573.P13924125222705518935

`a(n-2)+a(n-2)+a(n-2)+a(n-2)` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A199573.P13924125222705518935
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  a (n - 2) + (a (n - 2) + (a (n - 2) + a (n - 2)))

end

end A199573.P13924125222705518935

namespace A199573

/-- `a(n-2)+a(n-2)+a(n-2)+a(n-2)` -/
def P13924125222705518935.Spec : Prop :=
  ∀ n, (P13924125222705518935.a n : ℤ) = A199573 n

/-- Found by the tactic `generating_function`. -/
theorem P13924125222705518935.correct : P13924125222705518935.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199573, Nat.add_sub_cancel, A199573.P13924125222705518935.a, A199573.P7551942741104263127.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199573

/-! ## A199573.P3672613968872379457

`lcm(2, A077966(n)²)/2`
-/

namespace A199573.P3672613968872379457
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A077966 n ^ 2) : ℚ) / 2

end

end A199573.P3672613968872379457

namespace A199573

/-- `lcm(2, A077966(n)²)/2` -/
def P3672613968872379457.Spec : Prop :=
  ∀ n, P3672613968872379457.a n = (A199573 n : ℚ)

end A199573

/-! ## A199573.P3259026799122641339

`A158302(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A199573.P3259026799122641339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A158302 (n - 1) - a (n - 1)

end

end A199573.P3259026799122641339

namespace A199573

/-- `A158302(n-1)-a(n-1)` -/
def P3259026799122641339.Spec : Prop :=
  ∀ n, P3259026799122641339.a n = A199573 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3259026799122641339.correct : P3259026799122641339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199573] [A199573.P3259026799122641339.a, A199573.P7551942741104263127.a] [A158302, A158302.P13707864566656512103.a]

end A199573

/-! ## A199573.P1131576151873525937

`a(A020639(n-2))^(n-1)` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A199573.P1131576151873525937
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  a (A020639 (n - 2)).toNat ^ ((n : ℤ) - 1 : ℤ)

end

end A199573.P1131576151873525937

namespace A199573

/-- `a(A020639(n-2))^(n-1)` -/
def P1131576151873525937.Spec : Prop :=
  ∀ n, P1131576151873525937.a n = (A199573 n : ℚ)

end A199573

/-! ## A199573.P8432712548686346610

`A117902(A032766(n))`
-/

namespace A199573.P8432712548686346610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117902 (A032766 n).toNat

end

end A199573.P8432712548686346610

namespace A199573

/-- `A117902(A032766(n))` -/
def P8432712548686346610.Spec : Prop :=
  ∀ n, P8432712548686346610.a n = A199573 n

end A199573

/-! ## A199573.P11510320634171104135

`A131575(A053438(n))`
-/

namespace A199573.P11510320634171104135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131575 (A053438 n).toNat

end

end A199573.P11510320634171104135

namespace A199573

/-- `A131575(A053438(n))` -/
def P11510320634171104135.Spec : Prop :=
  ∀ n, P11510320634171104135.a n = A199573 n

end A199573

/-!
# A199574: The number of simple labeled graphs on n nodes where two such graphs are considered equivalent iff one can be obtained from the other by reversing the labeling.

The programs for A199574, there is no canonical definition to state claims against.
-/

/-! ## A199574.P6147259857246096828

`A007582(A002620(n))*A060546(n)`
-/

namespace A199574.P6147259857246096828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007582 (A002620 n).toNat * A060546 n

end

end A199574.P6147259857246096828

/-! ## A199574.P14193227165212130435

`A005418(A061925(n))*A016116(n)`
-/

namespace A199574.P14193227165212130435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005418 (A061925 n).toNat * A016116 n

end

end A199574.P14193227165212130435

/-! ## A199574.P4211919636705760170

`A007582(A002620(n))*A016116(n+1)`
-/

namespace A199574.P4211919636705760170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007582 (A002620 n).toNat * A016116 (n + 1)

end

end A199574.P4211919636705760170

/-! ## A199574.P560641187326113639

`A005418(A004526(n²)+1)*A016116(n+1)`
-/

namespace A199574.P560641187326113639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005418 (A004526 (n ^ 2) + 1).toNat * A016116 (n + 1)

end

end A199574.P560641187326113639

/-! ## A199574.P13312614774260956027

`A131577(A000217(n))+A011782(A076921(n+1))`
-/

namespace A199574.P13312614774260956027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (A000217 n).toNat + A011782 (A076921 (n + 1)).toNat

end

end A199574.P13312614774260956027

/-!
# A199575: a(n) = floor(Fibonacci(n)^(1/4)).

The programs for A199575, the canonical program `A199575.P2343215495076634580` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199575 has offset 0).

The definition of A199575 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(A000045(n)^(1/4))` (program `A199575.P2343215495076634580`, by `A199575.P2343215495076634580.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199575.P2343215495076634580

`floor(A000045(n)^(1/4))`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A199575

/-- `floor(A000045(n)^(1/4))` -/
def P2343215495076634580.Spec : Prop :=
  ∀ n, P2343215495076634580.a n = A199575 n

theorem P2343215495076634580.correct : P2343215495076634580.Spec := by
  intro n
  simp only [A199575]

end A199575

/-! ## A199575.P16111649686960997552

`floor(sqrt(A061287(n)))`
-/

namespace A199575.P16111649686960997552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A061287 n)

end

end A199575.P16111649686960997552

namespace A199575

/-- `floor(sqrt(A061287(n)))` -/
def P16111649686960997552.Spec : Prop :=
  ∀ n, P16111649686960997552.a n = A199575 n

end A199575

/-! ## A199575.P13874654384189980374

`floor(sqrt(sqrt(A000045(n))))`
-/

namespace A199575.P13874654384189980374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A000045 n : ℝ))⌋

end

end A199575.P13874654384189980374

namespace A199575

/-- `floor(sqrt(sqrt(A000045(n))))` -/
def P13874654384189980374.Spec : Prop :=
  ∀ n, P13874654384189980374.a n = A199575 n

end A199575

/-! ## A199575.P16521780015570102004

`floor(sqrt(sqrt(A212804(n+1))))`
-/

namespace A199575.P16521780015570102004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A212804 (n + 1) : ℝ))⌋

end

end A199575.P16521780015570102004

namespace A199575

/-- `floor(sqrt(sqrt(A212804(n+1))))` -/
def P16521780015570102004.Spec : Prop :=
  ∀ n, P16521780015570102004.a n = A199575 n

end A199575

/-! ## A199575.P16525130027873751851

`floor(sqrt(sqrt(A001611(n)-1)))`
-/

namespace A199575.P16525130027873751851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A001611 n - 1 : ℝ))⌋

end

end A199575.P16525130027873751851

namespace A199575

/-- `floor(sqrt(sqrt(A001611(n)-1)))` -/
def P16525130027873751851.Spec : Prop :=
  ∀ n, P16525130027873751851.a n = A199575 n

end A199575

/-! ## A199575.P9513366807085822089

`floor(sqrt(sqrt(A157725(n)-2)))`
-/

namespace A199575.P9513366807085822089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A157725 n - 2 : ℝ))⌋

end

end A199575.P9513366807085822089

namespace A199575

/-- `floor(sqrt(sqrt(A157725(n)-2)))` -/
def P9513366807085822089.Spec : Prop :=
  ∀ n, P9513366807085822089.a n = A199575 n

end A199575

/-! ## A199575.P7886661223748739067

`floor(sqrt(sqrt(A103609(2*n))))`
-/

namespace A199575.P7886661223748739067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A103609 (2 * n) : ℝ))⌋

end

end A199575.P7886661223748739067

namespace A199575

/-- `floor(sqrt(sqrt(A103609(2*n))))` -/
def P7886661223748739067.Spec : Prop :=
  ∀ n, P7886661223748739067.a n = A199575 n

end A199575

/-! ## A199575.P12914653052262361115

`floor(sqrt(sqrt(A065220(n)+n)))`
-/

namespace A199575.P12914653052262361115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A065220 n + (n : ℤ) : ℝ))⌋

end

end A199575.P12914653052262361115

namespace A199575

/-- `floor(sqrt(sqrt(A065220(n)+n)))` -/
def P12914653052262361115.Spec : Prop :=
  ∀ n, P12914653052262361115.a n = A199575 n

end A199575

/-! ## A199575.P13456027892127790607

`floor(sqrt(sqrt(A002062(n)-n)))`
-/

namespace A199575.P13456027892127790607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A002062 n - (n : ℤ) : ℝ))⌋

end

end A199575.P13456027892127790607

namespace A199575

/-- `floor(sqrt(sqrt(A002062(n)-n)))` -/
def P13456027892127790607.Spec : Prop :=
  ∀ n, P13456027892127790607.a n = A199575 n

end A199575

/-! ## A199575.P15452723425555928174

`floor(sqrt(sqrt(A160536(n)-n²)))`
-/

namespace A199575.P15452723425555928174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A160536 n - (n ^ 2 : ℤ) : ℝ))⌋

end

end A199575.P15452723425555928174

namespace A199575

/-- `floor(sqrt(sqrt(A160536(n)-n²)))` -/
def P15452723425555928174.Spec : Prop :=
  ∀ n, P15452723425555928174.a n = A199575 n

end A199575

/-! ## A199575.P4124553626492397341

`floor(sqrt(sqrt(A129982(2*n+1))))`
-/

namespace A199575.P4124553626492397341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A129982 (2 * n + 1) : ℝ))⌋

end

end A199575.P4124553626492397341

namespace A199575

/-- `floor(sqrt(sqrt(A129982(2*n+1))))` -/
def P4124553626492397341.Spec : Prop :=
  ∀ n, P4124553626492397341.a n = A199575 n

end A199575

/-! ## A199575.P17296005805293204565

`floor(sqrt(sqrt(A053602(2*n))))`
-/

namespace A199575.P17296005805293204565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A053602 (2 * n) : ℝ))⌋

end

end A199575.P17296005805293204565

namespace A199575

/-- `floor(sqrt(sqrt(A053602(2*n))))` -/
def P17296005805293204565.Spec : Prop :=
  ∀ n, P17296005805293204565.a n = A199575 n

end A199575

/-! ## A199575.P4517757980756326225

`floor(sqrt(sqrt(A302126(2*n))))`
-/

namespace A199575.P4517757980756326225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A302126 (2 * n) : ℝ))⌋

end

end A199575.P4517757980756326225

namespace A199575

/-- `floor(sqrt(sqrt(A302126(2*n))))` -/
def P4517757980756326225.Spec : Prop :=
  ∀ n, P4517757980756326225.a n = A199575 n

end A199575

/-! ## A199575.P15454180410705333408

`floor(sqrt(sqrt(A303427(2*n+1))))`
-/

namespace A199575.P15454180410705333408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A303427 (2 * n + 1) : ℝ))⌋

end

end A199575.P15454180410705333408

namespace A199575

/-- `floor(sqrt(sqrt(A303427(2*n+1))))` -/
def P15454180410705333408.Spec : Prop :=
  ∀ n, P15454180410705333408.a n = A199575 n

end A199575

/-! ## A199575.P2267443459478334734

`floor(sqrt(sqrt(A022087(n))/2))`
-/

namespace A199575.P2267443459478334734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A022087 n : ℝ) / 2)⌋

end

end A199575.P2267443459478334734

namespace A199575

/-- `floor(sqrt(sqrt(A022087(n))/2))` -/
def P2267443459478334734.Spec : Prop :=
  ∀ n, P2267443459478334734.a n = A199575 n

end A199575

/-! ## A199575.P10647373969195187199

`floor(sqrt(sqrt(A022086(n)/3)))`
-/

namespace A199575.P10647373969195187199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt ((A022086 n : ℚ) / 3 : ℝ))⌋

end

end A199575.P10647373969195187199

namespace A199575

/-- `floor(sqrt(sqrt(A022086(n)/3)))` -/
def P10647373969195187199.Spec : Prop :=
  ∀ n, P10647373969195187199.a n = A199575 n

end A199575

/-!
# A199576: E.g.f. satisfies: A(x) = 1 + Sum_{n>=1} 2*cosh(n*x) * (x*A(x))^(n^2).

The programs for A199576, there is no canonical definition to state claims against.
-/

/-! ## A199576.P115859172568463292

`n!*A057580(n)`
-/

namespace A199576.P115859172568463292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A057580 n

end

end A199576.P115859172568463292

/-!
# A199578: Row sums of coefficient triangle of the monic associated Laguerre polynomials of order 1.

The programs for A199578, there is no canonical definition to state claims against.
-/

/-! ## A199578.P17323716179756401375

`∑{#}[n, A199577(C(n+1, 2)+#)]`
-/

namespace A199578.P17323716179756401375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A199577 (Nat.choose (n + 1) 2 + k)

end

end A199578.P17323716179756401375

/-! ## A199578.P3624895274779771924

`A056919(2*(n+1))`
-/

namespace A199578.P3624895274779771924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056919 (2 * (n + 1))

end

end A199578.P3624895274779771924

/-! ## A199578.P13611223495565493159

`A056919(A317440(n+1)+A000007(n))+A000007(n)`
-/

namespace A199578.P13611223495565493159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056919 (A317440 (n + 1) + A000007 n).toNat + A000007 n

end

end A199578.P13611223495565493159

/-!
# A199579: Average number of round trips of length n on the Laguerre graph L_4.

The programs for A199579, the canonical program `A199579.P18100528773086715245` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199579 has offset 0).

The definition of A199579 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A199579.P18100528773086715245

`ogf((1-12x+36x^2-24x^3)/(1-16x+72x^2-96x^3+24x^4))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199579

/-- `ogf((1-12x+36x^2-24x^3)/(1-16x+72x^2-96x^3+24x^4))` -/
def P18100528773086715245.Spec : Prop :=
  ∀ n, P18100528773086715245.a n = A199579 n

theorem P18100528773086715245.correct : P18100528773086715245.Spec := by
  intro n
  simp only [A199579]

end A199579

/-! ## A199579.P8225670855325508409

`A201198(∑[n+3]+6)`
-/

namespace A199579.P8225670855325508409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201198 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A199579.P8225670855325508409

namespace A199579

/-- `A201198(∑[n+3]+6)` -/
def P8225670855325508409.Spec : Prop :=
  ∀ n, P8225670855325508409.a n = A199579 n

end A199579

/-!
# A199581: Central terms of the triangle in A199333: a(n) = A199333(2*n,n).

The programs for A199581, there is no canonical definition to state claims against.
-/

/-! ## A199581.P17027520952452479050

`A199333(C(2*n+1, 2)+n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A199581.P17027520952452479050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199333 (Nat.choose (2 * n + 1) 2 + n)

end

end A199581.P17027520952452479050

/-! ## A199581.P7101570298144041779

`A199582(2*n)`
-/

namespace A199581.P7101570298144041779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199582 (2 * n)

end

end A199581.P7101570298144041779

/-! ## A199581.P5213676824993675159

`A199333(∑[4*n])`
-/

namespace A199581.P5213676824993675159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199333 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199581.P5213676824993675159

/-! ## A199581.P2133242870272715359

`record[A199582(and(n, n+1))]`
-/

namespace A199581.P2133242870272715359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199582 (Nat.land n (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199581.P2133242870272715359

/-! ## A199581.P582509271946470446

`record[A199582(n)/(-1)^n]`
-/

namespace A199581.P582509271946470446
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199582 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199581.P582509271946470446

/-! ## A199581.P6995416167186024650

`record[A199582(xor(1, n)%(n+1))]`
-/

namespace A199581.P6995416167186024650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199582 (Nat.xor 1 n % (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199581.P6995416167186024650

/-! ## A199581.P3506588116708083683

`record[A199582(A006369(n)+1)]`
-/

namespace A199581.P3506588116708083683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199582 (A006369 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199581.P3506588116708083683

/-! ## A199581.P15551553354122546419

`record[A199333(n*A008619(n))]`
-/

namespace A199581.P15551553354122546419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199333 ((n : ℤ) * A008619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199581.P15551553354122546419

/-!
# A199582: Central terms of the triangle in A199333: a(n) = A199333(n,[n/2]).

The programs for A199582, there is no canonical definition to state claims against.
-/

/-! ## A199582.P189642731202039668

`A199333(∑[n%2+n])`
-/

namespace A199582.P189642731202039668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199333 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199582.P189642731202039668

/-! ## A199582.P1295307516086863721

`A129759(A036767(n))`
-/

namespace A199582.P1295307516086863721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129759 (A036767 n).toNat

end

end A199582.P1295307516086863721

/-! ## A199582.P3981769933849575916

`A175944(A054542(n))`
-/

namespace A199582.P3981769933849575916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175944 (A054542 n).toNat

end

end A199582.P3981769933849575916

/-! ## A199582.P13067453111374012269

`A400934(A148536(n))`
-/

namespace A199582.P13067453111374012269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400934 (A148536 n).toNat

end

end A199582.P13067453111374012269

/-!
# A199584: Number of n X 2 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to at least one horizontal or vertical neighbor.

The programs for A199584, there is no canonical definition to state claims against.
-/

/-! ## A199584.P15110492415024869698

`A199588(∑[n+1]+2)`
-/

namespace A199584.P15110492415024869698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199588 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A199584.P15110492415024869698

/-! ## A199584.P8914597748565341543

`A324878(A042843(n)+1)+A199359(n+1)`
-/

namespace A199584.P8914597748565341543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324878 (A042843 n + 1).toNat + A199359 (n + 1)

end

end A199584.P8914597748565341543

/-!
# A199585: Number of nX3 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to at least one horizontal or vertical neighbor.

The programs for A199585, there is no canonical definition to state claims against.
-/

/-! ## A199585.P13572770466278225834

`A199588(∑[n+2]+4)`
-/

namespace A199585.P13572770466278225834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199588 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A199585.P13572770466278225834

/-!
# A199586: Number of nX4 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to at least one horizontal or vertical neighbor.

The programs for A199586, there is no canonical definition to state claims against.
-/

/-! ## A199586.P1009564559073314514

`A267904(n+1)/6`
-/

namespace A199586.P1009564559073314514
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267904 (n + 1) : ℚ) / 6

end

end A199586.P1009564559073314514

/-! ## A199586.P4657860393681962214

`A199588(eq[3, col(n)]+1)`
-/

namespace A199586.P4657860393681962214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199588 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A199586.P4657860393681962214

/-!
# A199587: Number of n X 5 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to at least one horizontal or vertical neighbor.

The programs for A199587, there is no canonical definition to state claims against.
-/

/-! ## A199587.P8689186684939988313

`A199588(∑[n+5]+6)`
-/

namespace A199587.P8689186684939988313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199588 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A199587.P8689186684939988313

/-!
# A199591: Generalized Fermat numbers: 5^(2^n) + 1, n >= 0.

The programs for A199591, the canonical program `A199591.P10564141459443110223` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199591 has offset 0).

The definition of A199591 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5^2^n+1` (program `A199591.P10564141459443110223`, by `A199591.P10564141459443110223.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199591.P10564141459443110223

`5^2^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199591

/-- `5^2^n+1` -/
def P10564141459443110223.Spec : Prop :=
  ∀ n, (P10564141459443110223.a n : ℤ) = A199591 n

theorem P10564141459443110223.correct : P10564141459443110223.Spec := by
  intro n
  simp only [A199591]

end A199591

/-! ## A199591.P17524065131194740046

`(a(n-1)-1)²+1` with `a(0)=6`
-/

namespace A199591.P17524065131194740046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  (a (n - 1) - 1) ^ 2 + 1

end

end A199591.P17524065131194740046

namespace A199591

/-- `(a(n-1)-1)²+1` -/
def P17524065131194740046.Spec : Prop :=
  ∀ n, P17524065131194740046.a n = A199591 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17524065131194740046.correct : P17524065131194740046.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199591, Nat.add_sub_cancel, A199591.P17524065131194740046.a, A199591.P10564141459443110223.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199591, Nat.add_sub_cancel, A199591.P17524065131194740046.a, A199591.P10564141459443110223.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199591

/-! ## A199591.P10270291219202459370

`xor(3, 5^2^n)`
-/

namespace A199591.P10270291219202459370
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (5 ^ 2 ^ n)

end

end A199591.P10270291219202459370

namespace A199591

/-- `xor(3, 5^2^n)` -/
def P10270291219202459370.Spec : Prop :=
  ∀ n, (P10270291219202459370.a n : ℤ) = A199591 n

end A199591

/-! ## A199591.P8065170094382623426

`A034474(2^n)`
-/

namespace A199591.P8065170094382623426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034474 (2 ^ n)

end

end A199591.P8065170094382623426

namespace A199591

/-- `A034474(2^n)` -/
def P8065170094382623426.Spec : Prop :=
  ∀ n, P8065170094382623426.a n = A199591 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P8065170094382623426.correct : P8065170094382623426.Spec := by
  sequence_tactic Tactics.offset_window_closers [A199591] [A199591.P8065170094382623426.a, A199591.P10564141459443110223.a] []

end A199591

/-!
# A199592: Generalized Fermat numbers: 11^(2^n) + 1, n >= 0.

The programs for A199592, there is no canonical definition to state claims against.
-/

/-! ## A199592.P764929682874001512

`11^2^n+1`
-/

namespace A199592.P764929682874001512
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11 ^ 2 ^ n + 1

end

end A199592.P764929682874001512

/-! ## A199592.P7325146773296922917

`Δ[∑[a(n-1)²]+n]` with `a(0)=0, a(1)=11`
-/

namespace A199592.P7325146773296922917
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 11] fun n f2 =>
  f2 (n - 1) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A199592.P7325146773296922917

/-! ## A199592.P17718779850530507071

`A034524(2^n)`
-/

namespace A199592.P17718779850530507071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034524 (2 ^ n)

end

end A199592.P17718779850530507071

/-!
# A199593: Numbers n such that 3n-2, 3n-1 and 3n are all composite.

The programs for A199593, the canonical program `A199593.P6731328127477391193` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199593 has offset 1).

The definition of A199593 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199593.P1959914369189098839

`ceil(A038509(1+n)/3)`
-/

namespace A199593.P1959914369189098839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A038509 (1 + n) : ℚ) / 3⌉

end

end A199593.P1959914369189098839

namespace A199593

/-- `ceil(A038509(1+n)/3)` -/
def P1959914369189098839.Spec : Prop :=
  ∀ n, P1959914369189098839.a n = A199593 (n + 1)

end A199593

/-! ## A199593.P176180576162810282

`comp[A144769(1+n)]+1`
-/

namespace A199593.P176180576162810282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144769 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A199593.P176180576162810282

namespace A199593

/-- `comp[A144769(1+n)]+1` -/
def P176180576162810282.Spec : Prop :=
  ∀ n, (P176180576162810282.a n : ℤ) = A199593 (n + 1)

end A199593

/-! ## A199593.P6731328127477391193

`eq[0, A075743(n+1)]+2`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A199593

/-- `eq[0, A075743(n+1)]+2` -/
def P6731328127477391193.Spec : Prop :=
  ∀ n, (P6731328127477391193.a n : ℤ) = A199593 (n + 1)

theorem P6731328127477391193.correct : P6731328127477391193.Spec := by
  intro n
  simp only [A199593, Nat.add_sub_cancel]

end A199593

/-! ## A199593.P15604650320968308221

`eq[0, A156706(n+1)]+2`
-/

namespace A199593.P15604650320968308221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156706 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A199593.P15604650320968308221

namespace A199593

/-- `eq[0, A156706(n+1)]+2` -/
def P15604650320968308221.Spec : Prop :=
  ∀ n, (P15604650320968308221.a n : ℤ) = A199593 (n + 1)

end A199593

/-! ## A199593.P12924486043740298793

`comp[floor(A000040(n+1)/3)]+1`
-/

namespace A199593.P12924486043740298793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000040 (n + 1) : ℚ) / 3⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A199593.P12924486043740298793

namespace A199593

/-- `comp[floor(A000040(n+1)/3)]+1` -/
def P12924486043740298793.Spec : Prop :=
  ∀ n, (P12924486043740298793.a n : ℤ) = A199593 (n + 1)

end A199593

/-! ## A199593.P4092770020692229992

`comp[ceil((A006530(n+1)-3)/3)]+1`
-/

namespace A199593.P4092770020692229992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A006530 (n + 1) - 3 : ℚ) / 3⌉

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A199593.P4092770020692229992

namespace A199593

/-- `comp[ceil((A006530(n+1)-3)/3)]+1` -/
def P4092770020692229992.Spec : Prop :=
  ∀ n, (P4092770020692229992.a n : ℤ) = A199593 (n + 1)

end A199593

/-! ## A199593.P9929439489451959713

`comp[n-ceil(n*A000005(n+1)/3)]+1`
-/

namespace A199593.P9929439489451959713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ⌈((n : ℤ) * A000005 (n + 1) : ℚ) / 3⌉

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A199593.P9929439489451959713

namespace A199593

/-- `comp[n-ceil(n*A000005(n+1)/3)]+1` -/
def P9929439489451959713.Spec : Prop :=
  ∀ n, (P9929439489451959713.a n : ℤ) = A199593 (n + 1)

end A199593

/-! ## A199593.P17667355801728604751

`A000720(A038509(n+1))+n`
-/

namespace A199593.P17667355801728604751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A038509 (n + 1)).toNat + (n : ℤ)

end

end A199593.P17667355801728604751

namespace A199593

/-- `A000720(A038509(n+1))+n` -/
def P17667355801728604751.Spec : Prop :=
  ∀ n, P17667355801728604751.a n = A199593 (n + 1)

end A199593

/-! ## A199593.P15033897351280245903

`lt[A306289(n+1), n]+2`
-/

namespace A199593.P15033897351280245903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306289 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A199593.P15033897351280245903

namespace A199593

/-- `lt[A306289(n+1), n]+2` -/
def P15033897351280245903.Spec : Prop :=
  ∀ n, (P15033897351280245903.a n : ℤ) = A199593 (n + 1)

end A199593

/-! ## A199593.P4421642168470549496

`lt[A020639(or(1, A016777(n))), n]+1`
-/

namespace A199593.P4421642168470549496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Int.lor 1 (A016777 n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A199593.P4421642168470549496

namespace A199593

/-- `lt[A020639(or(1, A016777(n))), n]+1` -/
def P4421642168470549496.Spec : Prop :=
  ∀ n, (P4421642168470549496.a n : ℤ) = A199593 (n + 1)

end A199593

/-! ## A199593.P936339479190865285

`lt[3, A175851(A016777(n)+1)+1]+1`
-/

namespace A199593.P936339479190865285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175851 (A016777 n + 1).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A199593.P936339479190865285

namespace A199593

/-- `lt[3, A175851(A016777(n)+1)+1]+1` -/
def P936339479190865285.Spec : Prop :=
  ∀ n, (P936339479190865285.a n : ℤ) = A199593 (n + 1)

end A199593

/-! ## A199593.P16537185687855260229

`lt[2, A000005(A038179(n+1))]`
-/

namespace A199593.P16537185687855260229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A038179 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A199593.P16537185687855260229

namespace A199593

/-- `lt[2, A000005(A038179(n+1))]` -/
def P16537185687855260229.Spec : Prop :=
  ∀ n, (P16537185687855260229.a n : ℤ) = A199593 (n + 1)

end A199593

/-! ## A199593.P14058196411878130246

`lt[1, A001222(Δ[A317186(n)]+n)]+1`
-/

namespace A199593.P14058196411878130246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317186 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (f3 (n + 1) - f3 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A199593.P14058196411878130246

namespace A199593

/-- `lt[1, A001222(Δ[A317186(n)]+n)]+1` -/
def P14058196411878130246.Spec : Prop :=
  ∀ n, (P14058196411878130246.a n : ℤ) = A199593 (n + 1)

end A199593

/-! ## A199593.P3331712712377427052

`lt[A020639(Δ[A317186(n)]+n), n]+1`
-/

namespace A199593.P3331712712377427052
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317186 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (f2 (n + 1) - f2 n + (n : ℤ)).toNat

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n + 1

end

end A199593.P3331712712377427052

namespace A199593

/-- `lt[A020639(Δ[A317186(n)]+n), n]+1` -/
def P3331712712377427052.Spec : Prop :=
  ∀ n, (P3331712712377427052.a n : ℤ) = A199593 (n + 1)

end A199593

/-! ## A199593.P2967615551966368639

`lt[A006530(A038179(n+1)), A004280(n+1)]`
-/

namespace A199593.P2967615551966368639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A038179 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004280 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A199593.P2967615551966368639

namespace A199593

/-- `lt[A006530(A038179(n+1)), A004280(n+1)]` -/
def P2967615551966368639.Spec : Prop :=
  ∀ n, (P2967615551966368639.a n : ℤ) = A199593 (n + 1)

end A199593

/-! ## A199593.P4864532355356383599

`A004396((A038509(n+1)+1)/2)`
-/

namespace A199593.P4864532355356383599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (SequenceMachineLib.roundAway ((A038509 (n + 1) + 1 : ℚ) / 2)).toNat

end

end A199593.P4864532355356383599

namespace A199593

/-- `A004396((A038509(n+1)+1)/2)` -/
def P4864532355356383599.Spec : Prop :=
  ∀ n, P4864532355356383599.a n = A199593 (n + 1)

end A199593

/-! ## A199593.P10349610236779703955

`lt[A006530(A004277(comp[3*n+4])+1), n+1]`
-/

namespace A199593.P10349610236779703955
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 4

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A004277 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n) + 1).toNat

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A199593.P10349610236779703955

namespace A199593

/-- `lt[A006530(A004277(comp[3*n+4])+1), n+1]` -/
def P10349610236779703955.Spec : Prop :=
  ∀ n, (P10349610236779703955.a n : ℤ) = A199593 (n + 1)

end A199593

/-! ## A199593.P10969984149737948228

`lt[A006530(2*(lt[n-1, A347538(n+3)]+1)+1), n]`
-/

namespace A199593.P10969984149737948228
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347538 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * (SequenceMachineLib.nth (fun j => f2 j < f3 j) n + 1) + 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f4 j : ℤ)) n

end

end A199593.P10969984149737948228

namespace A199593

/-- `lt[A006530(2*(lt[n-1, A347538(n+3)]+1)+1), n]` -/
def P10969984149737948228.Spec : Prop :=
  ∀ n, (P10969984149737948228.a n : ℤ) = A199593 (n + 1)

end A199593

/-! ## A199593.P15740594101751987175

`A126760(A038509(n+1))`
-/

namespace A199593.P15740594101751987175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126760 (A038509 (n + 1)).toNat

end

end A199593.P15740594101751987175

namespace A199593

/-- `A126760(A038509(n+1))` -/
def P15740594101751987175.Spec : Prop :=
  ∀ n, P15740594101751987175.a n = A199593 (n + 1)

end A199593

/-! ## A199593.P1003721107781933297

`eq[A296028(2*n+1), A296028(2*(n+1))]+1`
-/

namespace A199593.P1003721107781933297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296028 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296028 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A199593.P1003721107781933297

namespace A199593

/-- `eq[A296028(2*n+1), A296028(2*(n+1))]+1` -/
def P1003721107781933297.Spec : Prop :=
  ∀ n, (P1003721107781933297.a n : ℤ) = A199593 (n + 1)

end A199593

/-!
# A199594: Number of sequences of n coin flips that win on the last flip, if the sequence of flips ends with (0,0,1,1) or (1,1,1,1).

The programs for A199594, the canonical program `A199594.P1265403247992700483` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199594 has offset 1).

The definition of A199594 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A199594.P5807402862607577081

`ogf((2x^3+x^4)/(1-x-x^2-x^3+x^5))`
-/

namespace A199594.P5807402862607577081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 2, 1] [1, -1, -1, -1, 0, 1] n

end

end A199594.P5807402862607577081

namespace A199594

/-- `ogf((2x^3+x^4)/(1-x-x^2-x^3+x^5))` -/
def P5807402862607577081.Spec : Prop :=
  ∀ n, P5807402862607577081.a n = A199594 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5807402862607577081.correct : P5807402862607577081.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199594, Nat.add_sub_cancel, A199594.P5807402862607577081.a, A199594.P1265403247992700483.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199594

/-! ## A199594.P1265403247992700483

`a(n-1)+a(n-2)+a(n-3)-a(n-5)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=2, a(4)=3`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199594

/-- `a(n-1)+a(n-2)+a(n-3)-a(n-5)` -/
def P1265403247992700483.Spec : Prop :=
  ∀ n, P1265403247992700483.a n = A199594 (n + 1)

theorem P1265403247992700483.correct : P1265403247992700483.Spec := by
  intro n
  simp only [A199594, Nat.add_sub_cancel]

end A199594

/-! ## A199594.P5987209268587553534

`A199926(n+1)+A199925(n+1)`
-/

namespace A199594.P5987209268587553534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199926 (n + 1) + A199925 (n + 1)

end

end A199594.P5987209268587553534

namespace A199594

/-- `A199926(n+1)+A199925(n+1)` -/
def P5987209268587553534.Spec : Prop :=
  ∀ n, P5987209268587553534.a n = A199594 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5987209268587553534.correct : P5987209268587553534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199594] [A199594.P5987209268587553534.a, A199594.P1265403247992700483.a] [A199925, A199925.P3948976962439719299.a, A199926, A199926.P10577205192085687902.a]

end A199594

/-! ## A199594.P2813914490393987476

`A164388(n)-Δ[A164388(n)]`
-/

namespace A199594.P2813914490393987476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164388 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164388 n - (f1 (n + 1) - f1 n)

end

end A199594.P2813914490393987476

namespace A199594

/-- `A164388(n)-Δ[A164388(n)]` -/
def P2813914490393987476.Spec : Prop :=
  ∀ n, P2813914490393987476.a n = A199594 (n + 1)

end A199594

/-! ## A199594.P3380664355280495792

`A164388(n+1)%Δ[A164388(n)]`
-/

namespace A199594.P3380664355280495792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164388 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A164388 (n + 1)) (f1 (n + 1) - f1 n)

end

end A199594.P3380664355280495792

namespace A199594

/-- `A164388(n+1)%Δ[A164388(n)]` -/
def P3380664355280495792.Spec : Prop :=
  ∀ n, P3380664355280495792.a n = A199594 (n + 1)

end A199594

/-! ## A199594.P440333881419304021

`A199925(n+4)-Δ[A199925(n+4)]`
-/

namespace A199594.P440333881419304021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199925 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199925 (n + 4) - (f1 (n + 1) - f1 n)

end

end A199594.P440333881419304021

namespace A199594

/-- `A199925(n+4)-Δ[A199925(n+4)]` -/
def P440333881419304021.Spec : Prop :=
  ∀ n, P440333881419304021.a n = A199594 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P440333881419304021.correct : P440333881419304021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199594] [A199594.P440333881419304021.f1, A199594.P440333881419304021.a, A199594.P1265403247992700483.a] [A199925, A199925.P3948976962439719299.a]

end A199594

/-!
# A199595: Numbers n such that 3n+6, 3n+7 and 3n+8 are all composite.

The programs for A199595, the canonical program `A199595.P3367410599700455446` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199595 has offset 1).

The definition of A199595 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A199593, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A199595.P3367410599700455446

`A199593(n+1)-8`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A199595

/-- `A199593(n+1)-8` -/
def P3367410599700455446.Spec : Prop :=
  ∀ n, P3367410599700455446.a n = A199595 (n + 1)

theorem P3367410599700455446.correct : P3367410599700455446.Spec := by
  intro n
  simp only [A199595, Nat.add_sub_cancel]

end A199595

/-! ## A199595.P7589352510759681922

`eq[0, A075743(n+7)]`
-/

namespace A199595.P7589352510759681922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075743 (n + 7)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A199595.P7589352510759681922

namespace A199595

/-- `eq[0, A075743(n+7)]` -/
def P7589352510759681922.Spec : Prop :=
  ∀ n, (P7589352510759681922.a n : ℤ) = A199595 (n + 1)

end A199595

/-! ## A199595.P10136270016695600309

`eq[0, A156706(n+7)]`
-/

namespace A199595.P10136270016695600309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156706 (n + 7)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A199595.P10136270016695600309

namespace A199595

/-- `eq[0, A156706(n+7)]` -/
def P10136270016695600309.Spec : Prop :=
  ∀ n, (P10136270016695600309.a n : ℤ) = A199595 (n + 1)

end A199595

/-! ## A199595.P11352138879260402412

`comp[A144769(n+1)-7]`
-/

namespace A199595.P11352138879260402412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144769 (n + 1) - 7

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A199595.P11352138879260402412

namespace A199595

/-- `comp[A144769(n+1)-7]` -/
def P11352138879260402412.Spec : Prop :=
  ∀ n, (P11352138879260402412.a n : ℤ) = A199595 (n + 1)

end A199595

/-! ## A199595.P13661836353852234193

`comp[A181709(n+1)-8]`
-/

namespace A199595.P13661836353852234193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181709 (n + 1) - 8

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A199595.P13661836353852234193

namespace A199595

/-- `comp[A181709(n+1)-8]` -/
def P13661836353852234193.Spec : Prop :=
  ∀ n, (P13661836353852234193.a n : ℤ) = A199595 (n + 1)

end A199595

/-! ## A199595.P4475743590163581482

`floor(A038509(n+1)/3)-7`
-/

namespace A199595.P4475743590163581482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A038509 (n + 1) : ℚ) / 3⌋ - 7

end

end A199595.P4475743590163581482

namespace A199595

/-- `floor(A038509(n+1)/3)-7` -/
def P4475743590163581482.Spec : Prop :=
  ∀ n, P4475743590163581482.a n = A199595 (n + 1)

end A199595

/-! ## A199595.P1307796481263227546

`comp[floor(A000040(n+1)/3)-7]`
-/

namespace A199595.P1307796481263227546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000040 (n + 1) : ℚ) / 3⌋ - 7

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A199595.P1307796481263227546

namespace A199595

/-- `comp[floor(A000040(n+1)/3)-7]` -/
def P1307796481263227546.Spec : Prop :=
  ∀ n, (P1307796481263227546.a n : ℤ) = A199595 (n + 1)

end A199595

/-! ## A199595.P8032492264267704150

`comp[floor(A006530(n+1)/3)]-7`
-/

namespace A199595.P8032492264267704150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006530 (n + 1) : ℚ) / 3⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - 7

end

end A199595.P8032492264267704150

namespace A199595

/-- `comp[floor(A006530(n+1)/3)]-7` -/
def P8032492264267704150.Spec : Prop :=
  ∀ n, P8032492264267704150.a n = A199595 (n + 1)

end A199595

/-! ## A199595.P5890744498536066187

`comp[floor(A014963(n+1)/3)-7]`
-/

namespace A199595.P5890744498536066187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A014963 (n + 1) : ℚ) / 3⌋ - 7

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A199595.P5890744498536066187

namespace A199595

/-- `comp[floor(A014963(n+1)/3)-7]` -/
def P5890744498536066187.Spec : Prop :=
  ∀ n, (P5890744498536066187.a n : ℤ) = A199595 (n + 1)

end A199595

/-! ## A199595.P8720670389090244724

`comp[floor(A020639(n+1)/3)-7]`
-/

namespace A199595.P8720670389090244724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A020639 (n + 1) : ℚ) / 3⌋ - 7

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A199595.P8720670389090244724

namespace A199595

/-- `comp[floor(A020639(n+1)/3)-7]` -/
def P8720670389090244724.Spec : Prop :=
  ∀ n, (P8720670389090244724.a n : ℤ) = A199595 (n + 1)

end A199595

/-!
# A199596: a(n) = floor(phi(2*n+1)/phi(2*n+2)).

The programs for A199596, the canonical program `A199596.P10862457242794547760` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199596 has offset 0).

The definition of A199596 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(A000010(2*n+1)/A000010(2*n+2))` (program `A199596.P10862457242794547760`, by `A199596.P10862457242794547760.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199596.P10862457242794547760

`floor(A000010(2*n+1)/A000010(2*n+2))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A199596

/-- `floor(A000010(2*n+1)/A000010(2*n+2))` -/
def P10862457242794547760.Spec : Prop :=
  ∀ n, P10862457242794547760.a n = A199596 n

theorem P10862457242794547760.correct : P10862457242794547760.Spec := by
  intro n
  simp only [A199596]

end A199596

/-! ## A199596.P3863835210632258416

`floor(A037225(n)/A062570(n+1))`
-/

namespace A199596.P3863835210632258416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A037225 n : ℚ) / (A062570 (n + 1) : ℚ)⌋

end

end A199596.P3863835210632258416

namespace A199596

/-- `floor(A037225(n)/A062570(n+1))` -/
def P3863835210632258416.Spec : Prop :=
  ∀ n, P3863835210632258416.a n = A199596 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3863835210632258416.correct : P3863835210632258416.Spec := by
  sequence_tactic Tactics.offset_window_closers [A199596] [A199596.P3863835210632258416.a, A199596.P10862457242794547760.a] []

end A199596

/-! ## A199596.P16916427581001744808

`floor(A072451(1+n)/A055034(n+1))`
-/

namespace A199596.P16916427581001744808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A072451 (1 + n) : ℚ) / (A055034 (n + 1) : ℚ)⌋

end

end A199596.P16916427581001744808

namespace A199596

/-- `floor(A072451(1+n)/A055034(n+1))` -/
def P16916427581001744808.Spec : Prop :=
  ∀ n, P16916427581001744808.a n = A199596 n

end A199596

/-! ## A199596.P15519086418793360926

`floor(A037225(n)/A000010(2*(n+1)))`
-/

namespace A199596.P15519086418793360926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A037225 n : ℚ) / (A000010 (2 * (n + 1)) : ℚ)⌋

end

end A199596.P15519086418793360926

namespace A199596

/-- `floor(A037225(n)/A000010(2*(n+1)))` -/
def P15519086418793360926.Spec : Prop :=
  ∀ n, P15519086418793360926.a n = A199596 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15519086418793360926.correct : P15519086418793360926.Spec := by
  sequence_tactic Tactics.offset_window_closers [A199596] [A199596.P15519086418793360926.a, A199596.P10862457242794547760.a] []

end A199596

/-! ## A199596.P16504429966107796456

`floor(A000010(2*n+1)/A062570(n+1))`
-/

namespace A199596.P16504429966107796456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000010 (2 * n + 1) : ℚ) / (A062570 (n + 1) : ℚ)⌋

end

end A199596.P16504429966107796456

namespace A199596

/-- `floor(A000010(2*n+1)/A062570(n+1))` -/
def P16504429966107796456.Spec : Prop :=
  ∀ n, P16504429966107796456.a n = A199596 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16504429966107796456.correct : P16504429966107796456.Spec := by
  sequence_tactic Tactics.offset_window_closers [A199596] [A199596.P16504429966107796456.a, A199596.P10862457242794547760.a] []

end A199596

/-! ## A199596.P16442594432194499629

`floor(A062570(2*n+1)/A062570(n+1))`
-/

namespace A199596.P16442594432194499629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A062570 (2 * n + 1) : ℚ) / (A062570 (n + 1) : ℚ)⌋

end

end A199596.P16442594432194499629

namespace A199596

/-- `floor(A062570(2*n+1)/A062570(n+1))` -/
def P16442594432194499629.Spec : Prop :=
  ∀ n, P16442594432194499629.a n = A199596 n

end A199596

/-! ## A199596.P5851010430414913098

`floor(A055034(2*n+1)/A055034(n+1))`
-/

namespace A199596.P5851010430414913098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A055034 (2 * n + 1) : ℚ) / (A055034 (n + 1) : ℚ)⌋

end

end A199596.P5851010430414913098

namespace A199596

/-- `floor(A055034(2*n+1)/A055034(n+1))` -/
def P5851010430414913098.Spec : Prop :=
  ∀ n, P5851010430414913098.a n = A199596 n

end A199596

/-! ## A199596.P13195571529850790955

`floor(A200905(2*n+1)/A200905(2*(n+1)))`
-/

namespace A199596.P13195571529850790955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A200905 (2 * n + 1) : ℚ) / (A200905 (2 * (n + 1)) : ℚ)⌋

end

end A199596.P13195571529850790955

namespace A199596

/-- `floor(A200905(2*n+1)/A200905(2*(n+1)))` -/
def P13195571529850790955.Spec : Prop :=
  ∀ n, P13195571529850790955.a n = A199596 n

end A199596

/-! ## A199596.P10639912209283150127

`floor(sqrt(A127473(2*n+1)/A127473(2*(n+1))))`
-/

namespace A199596.P10639912209283150127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt ((A127473 (2 * n + 1) : ℚ) / (A127473 (2 * (n + 1)) : ℚ) : ℝ)⌋

end

end A199596.P10639912209283150127

namespace A199596

/-- `floor(sqrt(A127473(2*n+1)/A127473(2*(n+1))))` -/
def P10639912209283150127.Spec : Prop :=
  ∀ n, P10639912209283150127.a n = A199596 n

end A199596

/-! ## A199596.P12474610371470143547

`val(A066781(2*n+1), A066781(2*(n+1)))`
-/

namespace A199596.P12474610371470143547
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A066781 (2 * n + 1)).toNat (A066781 (2 * (n + 1))).toNat

end

end A199596.P12474610371470143547

namespace A199596

/-- `val(A066781(2*n+1), A066781(2*(n+1)))` -/
def P12474610371470143547.Spec : Prop :=
  ∀ n, (P12474610371470143547.a n : ℤ) = A199596 n

end A199596

/-! ## A199596.P9254023786840221621

`floor(A039649(2*n+1)/log2(A243305(2*(n+1))))`
-/

namespace A199596.P9254023786840221621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A039649 (2 * n + 1) : ℝ) / Real.logb 2 (A243305 (2 * (n + 1)) : ℝ)⌋

end

end A199596.P9254023786840221621

namespace A199596

/-- `floor(A039649(2*n+1)/log2(A243305(2*(n+1))))` -/
def P9254023786840221621.Spec : Prop :=
  ∀ n, P9254023786840221621.a n = A199596 n

end A199596

