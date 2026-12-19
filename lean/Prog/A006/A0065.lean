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
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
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
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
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
import Seq.B011.C000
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
# A006500: Restricted combinations.

The programs for A006500, the canonical program `A006500.P1089599080171118876` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006500 has offset 0).

The definition of A006500 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A006500.P3054761065788215761

`ogf((1+x+x^2+3x^3+x^4-x^5-2x^6-x^7)/(1-x-x^2+x^3-x^4-x^5-x^6+x^7+x^8))`
-/

namespace A006500.P3054761065788215761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 3, 1, -1, -2, -1] [1, -1, -1, 1, -1, -1, -1, 1, 1] n

end

end A006500.P3054761065788215761

namespace A006500

/-- `ogf((1+x+x^2+3x^3+x^4-x^5-2x^6-x^7)/(1-x-x^2+x^3-x^4-x^5-x^6+x^7+x^8))` -/
def P3054761065788215761.Spec : Prop :=
  ∀ n, P3054761065788215761.a n = A006500 n

end A006500

/-! ## A006500.P1089599080171118876

`A000045(floor(n/3)+3)^(n%3)*A000045(floor(n/3)+2)^(3-n%3)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A006500

/-- `A000045(floor(n/3)+3)^(n%3)*A000045(floor(n/3)+2)^(3-n%3)` -/
def P1089599080171118876.Spec : Prop :=
  ∀ n, P1089599080171118876.a n = (A006500 n : ℚ)

end A006500

/-! ## A006500.P9107659338905493176

`A000045(floor(n/3)+2)*A000045(floor((n+1)/3)+2)*A000045(floor((n+2)/3)+2)`
-/

namespace A006500.P9107659338905493176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (⌊(n : ℚ) / 3⌋ + 2).toNat * A000045 (⌊(n + 1 : ℚ) / 3⌋ + 2).toNat * A000045 (⌊(n + 2 : ℚ) / 3⌋ + 2).toNat

end

end A006500.P9107659338905493176

namespace A006500

/-- `A000045(floor(n/3)+2)*A000045(floor((n+1)/3)+2)*A000045(floor((n+2)/3)+2)` -/
def P9107659338905493176.Spec : Prop :=
  ∀ n, P9107659338905493176.a n = A006500 n

end A006500

/-! ## A006500.P4545979489492478805

`2^n-A209399(n)`
-/

namespace A006500.P4545979489492478805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A209399 n

end

end A006500.P4545979489492478805

namespace A006500

/-- `2^n-A209399(n)` -/
def P4545979489492478805.Spec : Prop :=
  ∀ n, P4545979489492478805.a n = A006500 n

end A006500

/-! ## A006500.P8250292880082537104

`A000051(n)-(A209399(n)+1)`
-/

namespace A006500.P8250292880082537104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (A209399 n + 1)

end

end A006500.P8250292880082537104

namespace A006500

/-- `A000051(n)-(A209399(n)+1)` -/
def P8250292880082537104.Spec : Prop :=
  ∀ n, P8250292880082537104.a n = A006500 n

end A006500

/-! ## A006500.P13324024957022939545

`A000225(n)+1-A209399(n)`
-/

namespace A006500.P13324024957022939545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + (1 - A209399 n)

end

end A006500.P13324024957022939545

namespace A006500

/-- `A000225(n)+1-A209399(n)` -/
def P13324024957022939545.Spec : Prop :=
  ∀ n, P13324024957022939545.a n = A006500 n

end A006500

/-! ## A006500.P7267423404691642158

`A164387(n)+A209400(n)-A209399(n)`
-/

namespace A006500.P7267423404691642158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164387 n + (A209400 n - A209399 n)

end

end A006500.P7267423404691642158

namespace A006500

/-- `A164387(n)+A209400(n)-A209399(n)` -/
def P7267423404691642158.Spec : Prop :=
  ∀ n, P7267423404691642158.a n = A006500 n

end A006500

/-! ## A006500.P15161957196027858443

`A208743(2*n+1)/sqrt(A208743(2*(n+1)))`
-/

namespace A006500.P15161957196027858443
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A208743 (2 * n + 1) : ℝ) / Real.sqrt (A208743 (2 * (n + 1)) : ℝ)

end

end A006500.P15161957196027858443

namespace A006500

/-- `A208743(2*n+1)/sqrt(A208743(2*(n+1)))` -/
def P15161957196027858443.Spec : Prop :=
  ∀ n, P15161957196027858443.a n = (A006500 n : ℝ)

end A006500

/-! ## A006500.P13104878753765169794

`A209435(∑[3+n])`
-/

namespace A006500.P13104878753765169794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209435 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006500.P13104878753765169794

namespace A006500

/-- `A209435(∑[3+n])` -/
def P13104878753765169794.Spec : Prop :=
  ∀ n, P13104878753765169794.a n = A006500 n

end A006500

/-! ## A006500.P7548330007519865958

`A209434(∑[n+2]+3)`
-/

namespace A006500.P7548330007519865958
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209434 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A006500.P7548330007519865958

namespace A006500

/-- `A209434(∑[n+2]+3)` -/
def P7548330007519865958.Spec : Prop :=
  ∀ n, P7548330007519865958.a n = A006500 n

end A006500

/-!
# A006501: Expansion of (1+x^2) / ( (1-x)^2 * (1-x^3)^2 ).

The programs for A006501, the canonical program `A006501.P828744474503864670` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006501 has offset 0).

The definition of A006501 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^2)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))` (program `A006501.P828744474503864670`, by `A006501.P828744474503864670.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006501.P828744474503864670

`ogf((1+x^2)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006501

/-- `ogf((1+x^2)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))` -/
def P828744474503864670.Spec : Prop :=
  ∀ n, P828744474503864670.a n = A006501 n

theorem P828744474503864670.correct : P828744474503864670.Spec := by
  intro n
  simp only [A006501]

end A006501

/-! ## A006501.P6149386227937143498

`∑[ceil((n+2)/3)*∑[char[3*n]]]`
-/

namespace A006501.P6149386227937143498
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 2 : ℚ) / 3⌉ * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006501.P6149386227937143498

namespace A006501

/-- `∑[ceil((n+2)/3)*∑[char[3*n]]]` -/
def P6149386227937143498.Spec : Prop :=
  ∀ n, P6149386227937143498.a n = A006501 n

end A006501

/-! ## A006501.P16536228930445442967

`a(n-1)+a(n-1)/floor((n+2)/3)` with `a(0)=1`
-/

namespace A006501.P16536228930445442967
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + a (n - 1) / (⌊(n + 2 : ℚ) / 3⌋ : ℚ)

end

end A006501.P16536228930445442967

namespace A006501

/-- `a(n-1)+a(n-1)/floor((n+2)/3)` -/
def P16536228930445442967.Spec : Prop :=
  ∀ n, P16536228930445442967.a n = (A006501 n : ℚ)

end A006501

/-! ## A006501.P15643465850074222248

`A007980(n)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A006501.P15643465850074222248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  A007980 n + a (n - 3)

end

end A006501.P15643465850074222248

namespace A006501

/-- `A007980(n)+a(n-3)` -/
def P15643465850074222248.Spec : Prop :=
  ∀ n, P15643465850074222248.a n = A006501 n

end A006501

/-! ## A006501.P9242507329567646191

`A086161(n+1)*A086161(n)*A008620(n)`
-/

namespace A006501.P9242507329567646191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086161 (n + 1) * A086161 n * A008620 n

end

end A006501.P9242507329567646191

namespace A006501

/-- `A086161(n+1)*A086161(n)*A008620(n)` -/
def P9242507329567646191.Spec : Prop :=
  ∀ n, P9242507329567646191.a n = A006501 n

end A006501

/-! ## A006501.P8902552031771585751

`A307872(n+3)+A181120(n+2)`
-/

namespace A006501.P8902552031771585751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307872 (n + 3) + A181120 (n + 2)

end

end A006501.P8902552031771585751

namespace A006501

/-- `A307872(n+3)+A181120(n+2)` -/
def P8902552031771585751.Spec : Prop :=
  ∀ n, P8902552031771585751.a n = A006501 n

end A006501

/-! ## A006501.P11634242372641140367

`A200067(n+3)-a(n-1)` with `a(0)=1`
-/

namespace A006501.P11634242372641140367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A200067 (n + 3) - a (n - 1)

end

end A006501.P11634242372641140367

namespace A006501

/-- `A200067(n+3)-a(n-1)` -/
def P11634242372641140367.Spec : Prop :=
  ∀ n, P11634242372641140367.a n = A006501 n

end A006501

/-! ## A006501.P16606736308967001664

`A029000(2*n)`
-/

namespace A006501.P16606736308967001664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029000 (2 * n)

end

end A006501.P16606736308967001664

namespace A006501

/-- `A029000(2*n)` -/
def P16606736308967001664.Spec : Prop :=
  ∀ n, P16606736308967001664.a n = A006501 n

end A006501

/-! ## A006501.P16481541450053646150

`A086159(2*n+1)*A086161(n)`
-/

namespace A006501.P16481541450053646150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086159 (2 * n + 1) * A086161 n

end

end A006501.P16481541450053646150

namespace A006501

/-- `A086159(2*n+1)*A086161(n)` -/
def P16481541450053646150.Spec : Prop :=
  ∀ n, P16481541450053646150.a n = A006501 n

end A006501

/-! ## A006501.P2003986963598243011

`A008620(n+2)*A086159(2*n)`
-/

namespace A006501.P2003986963598243011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (n + 2) * A086159 (2 * n)

end

end A006501.P2003986963598243011

namespace A006501

/-- `A008620(n+2)*A086159(2*n)` -/
def P2003986963598243011.Spec : Prop :=
  ∀ n, P2003986963598243011.a n = A006501 n

end A006501

/-! ## A006501.P12015646613202074105

`A213042(2*n+1)+A175676(n+3)`
-/

namespace A006501.P12015646613202074105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213042 (2 * n + 1) + A175676 (n + 3)

end

end A006501.P12015646613202074105

namespace A006501

/-- `A213042(2*n+1)+A175676(n+3)` -/
def P12015646613202074105.Spec : Prop :=
  ∀ n, P12015646613202074105.a n = A006501 n

end A006501

/-! ## A006501.P6054458495068321011

`A008620(n+1)*A087811(A008620(2*n+1))`
-/

namespace A006501.P6054458495068321011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (n + 1) * A087811 (A008620 (2 * n + 1)).toNat

end

end A006501.P6054458495068321011

namespace A006501

/-- `A008620(n+1)*A087811(A008620(2*n+1))` -/
def P6054458495068321011.Spec : Prop :=
  ∀ n, P6054458495068321011.a n = A006501 n

end A006501

/-! ## A006501.P6350027362785407434

`A008719(4*n)`
-/

namespace A006501.P6350027362785407434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008719 (4 * n)

end

end A006501.P6350027362785407434

namespace A006501

/-- `A008719(4*n)` -/
def P6350027362785407434.Spec : Prop :=
  ∀ n, P6350027362785407434.a n = A006501 n

end A006501

/-! ## A006501.P1418142919764995390

`A029057(4*n)`
-/

namespace A006501.P1418142919764995390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029057 (4 * n)

end

end A006501.P1418142919764995390

namespace A006501

/-- `A029057(4*n)` -/
def P1418142919764995390.Spec : Prop :=
  ∀ n, P1418142919764995390.a n = A006501 n

end A006501

/-! ## A006501.P14001210871792733581

`A029142(4*n)`
-/

namespace A006501.P14001210871792733581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029142 (4 * n)

end

end A006501.P14001210871792733581

namespace A006501

/-- `A029142(4*n)` -/
def P14001210871792733581.Spec : Prop :=
  ∀ n, P14001210871792733581.a n = A006501 n

end A006501

/-! ## A006501.P9673185287308871680

`record[A004737(n+2)*A048760(n+1)]`
-/

namespace A006501.P9673185287308871680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004737 (n + 2) * A048760 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006501.P9673185287308871680

namespace A006501

/-- `record[A004737(n+2)*A048760(n+1)]` -/
def P9673185287308871680.Spec : Prop :=
  ∀ n, P9673185287308871680.a n = A006501 n

end A006501

/-! ## A006501.P4995102503807394106

`record[A000196(n+1)²*A033676(n+2)]`
-/

namespace A006501.P4995102503807394106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (n + 1) ^ 2 * A033676 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006501.P4995102503807394106

namespace A006501

/-- `record[A000196(n+1)²*A033676(n+2)]` -/
def P4995102503807394106.Spec : Prop :=
  ∀ n, P4995102503807394106.a n = A006501 n

end A006501

/-! ## A006501.P2719887799189680801

`A152072(A167614(n+1))`
-/

namespace A006501.P2719887799189680801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152072 (A167614 (n + 1)).toNat

end

end A006501.P2719887799189680801

namespace A006501

/-- `A152072(A167614(n+1))` -/
def P2719887799189680801.Spec : Prop :=
  ∀ n, P2719887799189680801.a n = A006501 n

end A006501

/-!
# A006502: Related to Fibonacci numbers.

The programs for A006502, there is no canonical definition to state claims against.
-/

/-! ## A006502.P15032988583168420294

`A259708(∑[n+3])`
-/

namespace A006502.P15032988583168420294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259708 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006502.P15032988583168420294

/-! ## A006502.P13732533577738306325

`record[A259708(A055998(A053186(n)))]`
-/

namespace A006502.P13732533577738306325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259708 (A055998 (A053186 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006502.P13732533577738306325

/-! ## A006502.P5270900407391066415

`record[A259708(A055998(A289508(n+1)))]`
-/

namespace A006502.P5270900407391066415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259708 (A055998 (A289508 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006502.P5270900407391066415

/-! ## A006502.P4141408290974081873

`record[A259708(A055998(A300248(n+1)))]`
-/

namespace A006502.P4141408290974081873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259708 (A055998 (A300248 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006502.P4141408290974081873

/-! ## A006502.P12908784274652124799

`record[A259708(n)/A259697(n+3)]`
-/

namespace A006502.P12908784274652124799
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259708 n : ℚ) / (A259697 (n + 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006502.P12908784274652124799

/-!
# A006503: a(n) = n*(n+1)*(n+8)/6.

The programs for A006503, the canonical program `A006503.P12448017910382800998` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006503 has offset 0).

The definition of A006503 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n+1)*(n+8)/6` (program `A006503.P15365684198779841922`, by `A006503.P15365684198779841922.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006503.P8092831966776614544

`ogf((3x-2x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A006503.P8092831966776614544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -2] [1, -4, 6, -4, 1] n

end

end A006503.P8092831966776614544

namespace A006503

/-- `ogf((3x-2x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P8092831966776614544.Spec : Prop :=
  ∀ n, P8092831966776614544.a n = A006503 n

/-- Found by the tactic `generating_function`. -/
theorem P8092831966776614544.correct : P8092831966776614544.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006503, Nat.add_sub_cancel, A006503.P8092831966776614544.a, A006503.P12448017910382800998.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A006503

/-! ## A006503.P15365684198779841922

`n*(n+1)*(n+8)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A006503.P15365684198779841922
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n + 1) * (n + 8) : ℚ) / 6

end

end A006503.P15365684198779841922

namespace A006503

/-- `n*(n+1)*(n+8)/6` -/
def P15365684198779841922.Spec : Prop :=
  ∀ n, P15365684198779841922.a n = (A006503 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15365684198779841922.correct : P15365684198779841922.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A006503, Nat.add_sub_cancel, A006503.P15365684198779841922.a, A006503.P12448017910382800998.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A006503, Nat.add_sub_cancel, A006503.P15365684198779841922.a, A006503.P12448017910382800998.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A006503

/-! ## A006503.P12448017910382800998

`3*a(n-1)-3*a(n-2)+a(n-3)+1` with `a(0)=0, a(1)=3, a(2)=10`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006503

/-- `3*a(n-1)-3*a(n-2)+a(n-3)+1` -/
def P12448017910382800998.Spec : Prop :=
  ∀ n, P12448017910382800998.a n = A006503 n

theorem P12448017910382800998.correct : P12448017910382800998.Spec := by
  intro n
  simp only [A006503]

end A006503

/-! ## A006503.P9659305656987027709

`A000292(n)+A002378(n)`
-/

namespace A006503.P9659305656987027709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n + A002378 n

end

end A006503.P9659305656987027709

namespace A006503

/-- `A000292(n)+A002378(n)` -/
def P9659305656987027709.Spec : Prop :=
  ∀ n, P9659305656987027709.a n = A006503 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9659305656987027709.correct : P9659305656987027709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006503] [A006503.P9659305656987027709.a, A006503.P12448017910382800998.a] [A000292, A000292.P18322089543142633594.a, A002378, A002378.P6342434596694243671.a]

end A006503

/-! ## A006503.P12283970343501318081

`∑[C(3+n, 2)-3]`
-/

namespace A006503.P12283970343501318081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (3 + n) 2 : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006503.P12283970343501318081

namespace A006503

/-- `∑[C(3+n, 2)-3]` -/
def P12283970343501318081.Spec : Prop :=
  ∀ n, P12283970343501318081.a n = A006503 n

end A006503

/-! ## A006503.P16224758701338654612

`∑[∑[n]]+lcm(n, n+1)`
-/

namespace A006503.P16224758701338654612
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.lcm n (n + 1)

end

end A006503.P16224758701338654612

namespace A006503

/-- `∑[∑[n]]+lcm(n, n+1)` -/
def P16224758701338654612.Spec : Prop :=
  ∀ n, (P16224758701338654612.a n : ℤ) = A006503 n

end A006503

/-! ## A006503.P5454294657555744161

`∑[2*n]+C(n+2, 3)`
-/

namespace A006503.P5454294657555744161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (n + 2) 3

end

end A006503.P5454294657555744161

namespace A006503

/-- `∑[2*n]+C(n+2, 3)` -/
def P5454294657555744161.Spec : Prop :=
  ∀ n, (P5454294657555744161.a n : ℤ) = A006503 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5454294657555744161.correct : P5454294657555744161.Spec := by
  sequence_tactic Tactics.keepers_merged [A006503] [A006503.P5454294657555744161.f1, A006503.P5454294657555744161.a, A006503.P12448017910382800998.a] []

end A006503

/-! ## A006503.P5486720335347589747

`C(n+2, 3)+n²+n`
-/

namespace A006503.P5486720335347589747
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 3 + (n ^ 2 + n)

end

end A006503.P5486720335347589747

namespace A006503

/-- `C(n+2, 3)+n²+n` -/
def P5486720335347589747.Spec : Prop :=
  ∀ n, (P5486720335347589747.a n : ℤ) = A006503 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5486720335347589747.correct : P5486720335347589747.Spec := by
  sequence_tactic Tactics.keepers_merged [A006503] [A006503.P5486720335347589747.a, A006503.P12448017910382800998.a] []

end A006503

/-! ## A006503.P16839430058220646264

`record[C(n, 3)-n]-2*n`
-/

namespace A006503.P16839430058220646264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 3 : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (2 * n : ℤ)

end

end A006503.P16839430058220646264

namespace A006503

/-- `record[C(n, 3)-n]-2*n` -/
def P16839430058220646264.Spec : Prop :=
  ∀ n, P16839430058220646264.a n = A006503 n

end A006503

/-! ## A006503.P4839173317274813358

`∑[∑[ogf((3x-2x^2)/(1-2x+x^2))]]`
-/

namespace A006503.P4839173317274813358
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -2] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006503.P4839173317274813358

namespace A006503

/-- `∑[∑[ogf((3x-2x^2)/(1-2x+x^2))]]` -/
def P4839173317274813358.Spec : Prop :=
  ∀ n, P4839173317274813358.a n = A006503 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4839173317274813358.correct : P4839173317274813358.Spec := by
  sequence_tactic Tactics.keepers_merged [A006503] [A006503.P4839173317274813358.f2, A006503.P4839173317274813358.f1, A006503.P4839173317274813358.a, A006503.P12448017910382800998.a] []

end A006503

/-! ## A006503.P15657587897446211858

`C(n, 2)+C(n+3, 3)-1`
-/

namespace A006503.P15657587897446211858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 + Nat.choose (n + 3) 3 : ℤ) - 1

end

end A006503.P15657587897446211858

namespace A006503

/-- `C(n, 2)+C(n+3, 3)-1` -/
def P15657587897446211858.Spec : Prop :=
  ∀ n, P15657587897446211858.a n = A006503 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15657587897446211858.correct : P15657587897446211858.Spec := by
  sequence_tactic Tactics.offset_window_closers [A006503] [A006503.P15657587897446211858.a, A006503.P12448017910382800998.a] []

end A006503

/-! ## A006503.P12910995392441700069

`abs(∑[a(n-1)-2-n])` with `a(0)=0`
-/

namespace A006503.P12910995392441700069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 2 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A006503.P12910995392441700069

namespace A006503

/-- `abs(∑[a(n-1)-2-n])` -/
def P12910995392441700069.Spec : Prop :=
  ∀ n, P12910995392441700069.a n = A006503 n

end A006503

/-! ## A006503.P7651118652367016231

`-∑[a(n-1)-2-n]` with `a(0)=0`
-/

namespace A006503.P7651118652367016231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 2 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006503.P7651118652367016231

namespace A006503

/-- `-∑[a(n-1)-2-n]` -/
def P7651118652367016231.Spec : Prop :=
  ∀ n, P7651118652367016231.a n = A006503 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7651118652367016231.correct : P7651118652367016231.Spec := by
  sequence_tactic Tactics.keepers_merged [A006503] [A006503.P7651118652367016231.f1, A006503.P7651118652367016231.a, A006503.P12448017910382800998.a] []

end A006503

/-! ## A006503.P6092920138090628704

`∑[C(n+1, 2)+n]+∑[n]`
-/

namespace A006503.P6092920138090628704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 2 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A006503.P6092920138090628704

namespace A006503

/-- `∑[C(n+1, 2)+n]+∑[n]` -/
def P6092920138090628704.Spec : Prop :=
  ∀ n, (P6092920138090628704.a n : ℤ) = A006503 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6092920138090628704.correct : P6092920138090628704.Spec := by
  sequence_tactic Tactics.keepers_merged [A006503] [A006503.P6092920138090628704.f1, A006503.P6092920138090628704.f2, A006503.P6092920138090628704.a, A006503.P12448017910382800998.a] []

end A006503

/-! ## A006503.P944928939930809481

`∑[∑[2*a(n-1)-n]]` with `a(0)=0, a(1)=3`
-/

namespace A006503.P944928939930809481
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n f2 =>
  2 * f2 (n - 1) - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006503.P944928939930809481

namespace A006503

/-- `∑[∑[2*a(n-1)-n]]` -/
def P944928939930809481.Spec : Prop :=
  ∀ n, P944928939930809481.a n = A006503 n

/-- Found by the tactic `keepers_merged`. -/
theorem P944928939930809481.correct : P944928939930809481.Spec := by
  sequence_tactic Tactics.keepers_merged [A006503] [A006503.P944928939930809481.f2, A006503.P944928939930809481.f1, A006503.P944928939930809481.a, A006503.P12448017910382800998.a] []

end A006503

/-! ## A006503.P11148369009186768225

`Δ[C(n+2, 4)]+n*(n+1)`
-/

namespace A006503.P11148369009186768225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (n * (n + 1) : ℤ)

end

end A006503.P11148369009186768225

namespace A006503

/-- `Δ[C(n+2, 4)]+n*(n+1)` -/
def P11148369009186768225.Spec : Prop :=
  ∀ n, P11148369009186768225.a n = A006503 n

end A006503

/-! ## A006503.P14237474611990540327

`∑[xor(1, 2*n+1)]+∑[∑[n]]`
-/

namespace A006503.P14237474611990540327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A006503.P14237474611990540327

namespace A006503

/-- `∑[xor(1, 2*n+1)]+∑[∑[n]]` -/
def P14237474611990540327.Spec : Prop :=
  ∀ n, (P14237474611990540327.a n : ℤ) = A006503 n

end A006503

/-! ## A006503.P10295076297351064791

`∑[∑[floor(a(n-1)²/n)]]` with `a(0)=0, a(1)=3`
-/

namespace A006503.P10295076297351064791
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n f2 =>
  ⌊(f2 (n - 1) ^ 2 : ℚ) / (n : ℚ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006503.P10295076297351064791

namespace A006503

/-- `∑[∑[floor(a(n-1)²/n)]]` -/
def P10295076297351064791.Spec : Prop :=
  ∀ n, P10295076297351064791.a n = A006503 n

end A006503

/-! ## A006503.P16168805868319302535

`∑[∑[n]]-∑[a(n-1)-2]` with `a(0)=0`
-/

namespace A006503.P16168805868319302535
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f3 =>
  f3 (n - 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ∑ j ∈ Finset.range (n + 1), f3 j

end

end A006503.P16168805868319302535

namespace A006503

/-- `∑[∑[n]]-∑[a(n-1)-2]` -/
def P16168805868319302535.Spec : Prop :=
  ∀ n, P16168805868319302535.a n = A006503 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16168805868319302535.correct : P16168805868319302535.Spec := by
  sequence_tactic Tactics.keepers_merged [A006503] [A006503.P16168805868319302535.f2, A006503.P16168805868319302535.f1, A006503.P16168805868319302535.f3, A006503.P16168805868319302535.a, A006503.P12448017910382800998.a] []

end A006503

/-! ## A006503.P2051367830149490314

`∑[2*n]+∑[∑[n%(n+1)]]`
-/

namespace A006503.P2051367830149490314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A006503.P2051367830149490314

namespace A006503

/-- `∑[2*n]+∑[∑[n%(n+1)]]` -/
def P2051367830149490314.Spec : Prop :=
  ∀ n, (P2051367830149490314.a n : ℤ) = A006503 n

end A006503

/-!
# A006504: Coefficient of x^4 in (1-x-x^2)^(-n).

The programs for A006504, the canonical program `A006504.P10648313652586882550` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006504 has offset 1).

The definition of A006504 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A006504.P10648313652586882550

`(n+1)*(n+2)*(n+4)*(n+15)/24`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006504

/-- `(n+1)*(n+2)*(n+4)*(n+15)/24` -/
def P10648313652586882550.Spec : Prop :=
  ∀ n, P10648313652586882550.a n = (A006504 (n + 1) : ℚ)

end A006504

/-! ## A006504.P2863864122408705048

`∑[∑[C(5+n, 2)-5]]`
-/

namespace A006504.P2863864122408705048
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (5 + n) 2 : ℤ) - 5

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006504.P2863864122408705048

namespace A006504

/-- `∑[∑[C(5+n, 2)-5]]` -/
def P2863864122408705048.Spec : Prop :=
  ∀ n, P2863864122408705048.a n = A006504 (n + 1)

end A006504

/-! ## A006504.P15105415343364256583

`∑[∑[-xor(∑[n+4], -1)]]`
-/

namespace A006504.P15105415343364256583
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ) (-1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006504.P15105415343364256583

namespace A006504

/-- `∑[∑[-xor(∑[n+4], -1)]]` -/
def P15105415343364256583.Spec : Prop :=
  ∀ n, P15105415343364256583.a n = A006504 (n + 1)

end A006504

/-! ## A006504.P13629693402673552661

`∑[∑[∑[1+a(n-1)]]]` with `a(0)=5, a(1)=5`
-/

namespace A006504.P13629693402673552661
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [5, 5] fun n f3 =>
  1 + f3 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006504.P13629693402673552661

namespace A006504

/-- `∑[∑[∑[1+a(n-1)]]]` -/
def P13629693402673552661.Spec : Prop :=
  ∀ n, (P13629693402673552661.a n : ℤ) = A006504 (n + 1)

end A006504

/-! ## A006504.P9540302849792641396

`∑[∑[∑[4+n%(1+n)]+1]]`
-/

namespace A006504.P9540302849792641396
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 + n % (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006504.P9540302849792641396

namespace A006504

/-- `∑[∑[∑[4+n%(1+n)]+1]]` -/
def P9540302849792641396.Spec : Prop :=
  ∀ n, (P9540302849792641396.a n : ℤ) = A006504 (n + 1)

end A006504

/-! ## A006504.P11559041241852599058

`∑[∑[record[a(n-1)-(5-n)]]]` with `a(0)=5`
-/

namespace A006504.P11559041241852599058
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f3 =>
  f3 (n - 1) - (5 - (n : ℤ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006504.P11559041241852599058

namespace A006504

/-- `∑[∑[record[a(n-1)-(5-n)]]]` -/
def P11559041241852599058.Spec : Prop :=
  ∀ n, P11559041241852599058.a n = A006504 (n + 1)

end A006504

/-! ## A006504.P13116005022136298996

`∑[A055831(n+4)]`
-/

namespace A006504.P13116005022136298996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055831 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006504.P13116005022136298996

namespace A006504

/-- `∑[A055831(n+4)]` -/
def P13116005022136298996.Spec : Prop :=
  ∀ n, P13116005022136298996.a n = A006504 (n + 1)

end A006504

/-! ## A006504.P12081440189659991826

`∑[∑[A155212(n)+3]]`
-/

namespace A006504.P12081440189659991826
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155212 n + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006504.P12081440189659991826

namespace A006504

/-- `∑[∑[A155212(n)+3]]` -/
def P12081440189659991826.Spec : Prop :=
  ∀ n, P12081440189659991826.a n = A006504 (n + 1)

end A006504

/-! ## A006504.P5649358398767649299

`∑[∑[A056000(n)+5]]`
-/

namespace A006504.P5649358398767649299
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056000 n + 5

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006504.P5649358398767649299

namespace A006504

/-- `∑[∑[A056000(n)+5]]` -/
def P5649358398767649299.Spec : Prop :=
  ∀ n, P5649358398767649299.a n = A006504 (n + 1)

end A006504

/-! ## A006504.P17364738687255196554

`A096942(n)-∑[∑[n]]`
-/

namespace A006504.P17364738687255196554
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096942 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A006504.P17364738687255196554

namespace A006504

/-- `A096942(n)-∑[∑[n]]` -/
def P17364738687255196554.Spec : Prop :=
  ∀ n, P17364738687255196554.a n = A006504 (n + 1)

end A006504

/-! ## A006504.P3780389315353336483

`A095667(n)+∑[n+1]`
-/

namespace A006504.P3780389315353336483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095667 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A006504.P3780389315353336483

namespace A006504

/-- `A095667(n)+∑[n+1]` -/
def P3780389315353336483.Spec : Prop :=
  ∀ n, P3780389315353336483.a n = A006504 (n + 1)

end A006504

/-! ## A006504.P10428188091592985482

`∑[A096957(n)-(n+1)²]`
-/

namespace A006504.P10428188091592985482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096957 n - ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006504.P10428188091592985482

namespace A006504

/-- `∑[A096957(n)-(n+1)²]` -/
def P10428188091592985482.Spec : Prop :=
  ∀ n, P10428188091592985482.a n = A006504 (n + 1)

end A006504

/-! ## A006504.P8810586075350179299

`A096958(n)-∑[(n+1)²]`
-/

namespace A006504.P8810586075350179299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096958 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A006504.P8810586075350179299

namespace A006504

/-- `A096958(n)-∑[(n+1)²]` -/
def P8810586075350179299.Spec : Prop :=
  ∀ n, P8810586075350179299.a n = A006504 (n + 1)

end A006504

/-! ## A006504.P12977664463314994947

`∑[A023545(n+1)-(n+1)]`
-/

namespace A006504.P12977664463314994947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023545 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006504.P12977664463314994947

namespace A006504

/-- `∑[A023545(n+1)-(n+1)]` -/
def P12977664463314994947.Spec : Prop :=
  ∀ n, P12977664463314994947.a n = A006504 (n + 1)

end A006504

/-! ## A006504.P1027955564985500626

`A387204(n+1)-∑[n+1]`
-/

namespace A006504.P1027955564985500626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387204 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A006504.P1027955564985500626

namespace A006504

/-- `A387204(n+1)-∑[n+1]` -/
def P1027955564985500626.Spec : Prop :=
  ∀ n, P1027955564985500626.a n = A006504 (n + 1)

end A006504

/-! ## A006504.P6067445033260920590

`5/(n+3)*A000574(n+3)`
-/

namespace A006504.P6067445033260920590
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  5 / (n + 3 : ℚ) * (A000574 (n + 3) : ℚ)

end

end A006504.P6067445033260920590

namespace A006504

/-- `5/(n+3)*A000574(n+3)` -/
def P6067445033260920590.Spec : Prop :=
  ∀ n, P6067445033260920590.a n = (A006504 (n + 1) : ℚ)

end A006504

/-! ## A006504.P5971242263403137982

`A105938(n)-A154286(n)`
-/

namespace A006504.P5971242263403137982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105938 n - A154286 n

end

end A006504.P5971242263403137982

namespace A006504

/-- `A105938(n)-A154286(n)` -/
def P5971242263403137982.Spec : Prop :=
  ∀ n, P5971242263403137982.a n = A006504 (n + 1)

end A006504

/-! ## A006504.P1277962434853990624

`A024191(n+1)+A000292(n)`
-/

namespace A006504.P1277962434853990624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024191 (n + 1) + A000292 n

end

end A006504.P1277962434853990624

namespace A006504

/-- `A024191(n+1)+A000292(n)` -/
def P1277962434853990624.Spec : Prop :=
  ∀ n, P1277962434853990624.a n = A006504 (n + 1)

end A006504

/-! ## A006504.P1473989686106555072

`A005718(n)+A180118(n)+2`
-/

namespace A006504.P1473989686106555072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005718 n + (A180118 n + 2)

end

end A006504.P1473989686106555072

namespace A006504

/-- `A005718(n)+A180118(n)+2` -/
def P1473989686106555072.Spec : Prop :=
  ∀ n, P1473989686106555072.a n = A006504 (n + 1)

end A006504

/-! ## A006504.P17270574109045720941

`A006636(n)-A000574(n+3)`
-/

namespace A006504.P17270574109045720941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006636 n - A000574 (n + 3)

end

end A006504.P17270574109045720941

namespace A006504

/-- `A006636(n)-A000574(n+3)` -/
def P17270574109045720941.Spec : Prop :=
  ∀ n, P17270574109045720941.a n = A006504 (n + 1)

end A006504

/-!
# A006505: Number of partitions of an n-set into boxes of size >2.

The programs for A006505, there is no canonical definition to state claims against.
-/

/-! ## A006505.P5639939056892713258

`∑{#}[n, (-1)^(n-#)*C(n, #)*A097514(#)]`
-/

namespace A006505.P5639939056892713258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A097514 k : ℚ)

end

end A006505.P5639939056892713258

/-! ## A006505.P3724791375350963923

`A293024(∑[n+3])`
-/

namespace A006505.P3724791375350963923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293024 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006505.P3724791375350963923

/-! ## A006505.P13922508553969060154

`A293024(A027379(1-char[1]+n))-char[1]`
-/

namespace A006505.P13922508553969060154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293024 (A027379 (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (n : ℤ)).toNat).toNat - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A006505.P13922508553969060154

/-! ## A006505.P1092872745551612356

`A182931(A167614(n+1))`
-/

namespace A006505.P1092872745551612356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182931 (A167614 (n + 1)).toNat

end

end A006505.P1092872745551612356

/-!
# A006506: Number of n X n binary matrices with no 2 adjacent 1's, or number of configurations of non-attacking princes on an n X n board, where a "prince" attacks the four adjacent (non-diagonal) squares. Also number of independent vertex sets in an n X n grid.

The programs for A006506, there is no canonical definition to state claims against.
-/

/-! ## A006506.P3048741953980583231

`A089980(∑[4*n])`
-/

namespace A006506.P3048741953980583231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089980 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006506.P3048741953980583231

/-! ## A006506.P11758998135549438259

`A181031((n+1)²+n²)`
-/

namespace A006506.P11758998135549438259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181031 ((n + 1) ^ 2 + n ^ 2)

end

end A006506.P11758998135549438259

/-! ## A006506.P15221796012302406405

`record[A181031(A265225(n)+1)]`
-/

namespace A006506.P15221796012302406405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181031 (A265225 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006506.P15221796012302406405

/-! ## A006506.P3506285681943303591

`2^n²-A381857(n)`
-/

namespace A006506.P3506285681943303591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n ^ 2 : ℤ) - A381857 n

end

end A006506.P3506285681943303591

/-!
# A006507: a(n+1) = a(n) + sum of digits of a(n), with a(1)=7.

The programs for A006507, the canonical program `A006507.P10105666352366520478` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006507 has offset 1).

The definition of A006507 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A006507.P10105666352366520478

`A062028(a(n-1))` with `a(0)=7`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A006507

/-- `A062028(a(n-1))` -/
def P10105666352366520478.Spec : Prop :=
  ∀ n, P10105666352366520478.a n = A006507 (n + 1)

theorem P10105666352366520478.correct : P10105666352366520478.Spec := by
  intro n
  simp only [A006507, Nat.add_sub_cancel]

end A006507

/-! ## A006507.P442365780955732667

`A160931(a(n-1)-1)+1` with `a(0)=7`
-/

namespace A006507.P442365780955732667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  A160931 (a (n - 1) - 1).toNat + 1

end

end A006507.P442365780955732667

namespace A006507

/-- `A160931(a(n-1)-1)+1` -/
def P442365780955732667.Spec : Prop :=
  ∀ n, P442365780955732667.a n = A006507 (n + 1)

end A006507

/-! ## A006507.P13643402743113062209

`A007953(a(n-1))+a(n-1)` with `a(0)=7`
-/

namespace A006507.P13643402743113062209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  A007953 (a (n - 1)).toNat + a (n - 1)

end

end A006507.P13643402743113062209

namespace A006507

/-- `A007953(a(n-1))+a(n-1)` -/
def P13643402743113062209.Spec : Prop :=
  ∀ n, P13643402743113062209.a n = A006507 (n + 1)

end A006507

/-! ## A006507.P13849187170241017345

`a(n-1)+sqrt(A118881(a(n-1)))` with `a(0)=7`
-/

namespace A006507.P13849187170241017345
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [7] fun n a =>
  a (n - 1) + Real.sqrt (A118881 (SequenceMachineLib.roundAway (a (n - 1))).toNat : ℝ)

end

end A006507.P13849187170241017345

namespace A006507

/-- `a(n-1)+sqrt(A118881(a(n-1)))` -/
def P13849187170241017345.Spec : Prop :=
  ∀ n, P13849187170241017345.a n = (A006507 (n + 1) : ℝ)

end A006507

/-! ## A006507.P15302222942339246074

`a(n-1)+A057147(a(n-1))/a(n-1)` with `a(0)=7`
-/

namespace A006507.P15302222942339246074
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [7] fun n a =>
  a (n - 1) + (A057147 (SequenceMachineLib.roundAway (a (n - 1))).toNat : ℚ) / a (n - 1)

end

end A006507.P15302222942339246074

namespace A006507

/-- `a(n-1)+A057147(a(n-1))/a(n-1)` -/
def P15302222942339246074.Spec : Prop :=
  ∀ n, P15302222942339246074.a n = (A006507 (n + 1) : ℚ)

end A006507

/-! ## A006507.P9046153955754768867

`record[A062028(a(A046666(n)))]` with `a(0)=7, a(1)=0`
-/

namespace A006507.P9046153955754768867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7, 0] fun n f1 =>
  A062028 (f1 (A046666 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006507.P9046153955754768867

namespace A006507

/-- `record[A062028(a(A046666(n)))]` -/
def P9046153955754768867.Spec : Prop :=
  ∀ n, P9046153955754768867.a n = A006507 (n + 1)

end A006507

/-! ## A006507.P4059635909557783214

`A160939(1+a(n-1))-1` with `a(0)=7`
-/

namespace A006507.P4059635909557783214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  A160939 (1 + a (n - 1)).toNat - 1

end

end A006507.P4059635909557783214

namespace A006507

/-- `A160939(1+a(n-1))-1` -/
def P4059635909557783214.Spec : Prop :=
  ∀ n, P4059635909557783214.a n = A006507 (n + 1)

end A006507

/-! ## A006507.P13814238932045879548

`A004092(5*a(n-1))+a(n-1)` with `a(0)=7`
-/

namespace A006507.P13814238932045879548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  A004092 (5 * a (n - 1)).toNat + a (n - 1)

end

end A006507.P13814238932045879548

namespace A006507

/-- `A004092(5*a(n-1))+a(n-1)` -/
def P13814238932045879548.Spec : Prop :=
  ∀ n, P13814238932045879548.a n = A006507 (n + 1)

end A006507

/-!
# A006508: a(n+1) = a(n)-th composite number, with a(0) = 1.

The programs for A006508, there is no canonical definition to state claims against.
-/

/-! ## A006508.P8950401265334789135

`A114577(1+∑[n])`
-/

namespace A006508.P8950401265334789135
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114577 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006508.P8950401265334789135

/-! ## A006508.P18323409890704550391

`record[A114577(n+1)]`
-/

namespace A006508.P18323409890704550391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114577 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006508.P18323409890704550391

/-! ## A006508.P15816567694589192016

`fo[A246369(n+1)]+1`
-/

namespace A006508.P15816567694589192016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246369 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A006508.P15816567694589192016

/-! ## A006508.P18291854103119736784

`A002808(a(n-1))` with `a(0)=1`
-/

namespace A006508.P18291854103119736784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002808 (a (n - 1)).toNat

end

end A006508.P18291854103119736784

/-! ## A006508.P5176544473237415790

`A018252(a(n-1)+1)` with `a(0)=1`
-/

namespace A006508.P5176544473237415790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018252 (a (n - 1) + 1).toNat

end

end A006508.P5176544473237415790

/-!
# A006509: Cald's sequence: a(n+1) = a(n) - prime(n) if that value is positive and new, otherwise a(n) + prime(n) if new, otherwise 0; start with a(1)=1.

The programs for A006509, there is no canonical definition to state claims against.
-/

/-! ## A006509.P12353112172937186591

`A293666(A381225(n))`
-/

namespace A006509.P12353112172937186591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293666 (A381225 n).toNat

end

end A006509.P12353112172937186591

/-! ## A006509.P5085346161397799283

`A093903(A032555(n+1))`
-/

namespace A006509.P5085346161397799283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093903 (A032555 (n + 1)).toNat

end

end A006509.P5085346161397799283

/-!
# A006511: Largest inverse of totient function (A000010): a(n) is the largest x such that phi(x) = m, where m = A002202(n) is the n-th number in the range of phi.

The programs for A006511, there is no canonical definition to state claims against.
-/

/-! ## A006511.P7529072443961718910

`A057635(A002202(n+1))`
-/

namespace A006511.P7529072443961718910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057635 (A002202 (n + 1)).toNat

end

end A006511.P7529072443961718910

/-! ## A006511.P16635634866677404403

`A196079(n+1)+A002181(n+1)`
-/

namespace A006511.P16635634866677404403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196079 (n + 1) + A002181 (n + 1)

end

end A006511.P16635634866677404403

/-! ## A006511.P4380977220191894775

`A319048(lt[n, A319048(n+1)]+1)`
-/

namespace A006511.P4380977220191894775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319048 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319048 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A006511.P4380977220191894775

/-! ## A006511.P6026569059738408267

`filter[A057635(n+1), A178226(#)]`
-/

namespace A006511.P6026569059738408267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057635 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A178226 (f1 j).toNat = 1) n)

end

end A006511.P6026569059738408267

/-! ## A006511.P3691465698339465562

`A066900(A002202(2*n+1-n))`
-/

namespace A006511.P3691465698339465562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066900 (A002202 (2 * n + 1 - n)).toNat

end

end A006511.P3691465698339465562

/-! ## A006511.P17724067500284181226

`A028476(A002181(n+1))`
-/

namespace A006511.P17724067500284181226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028476 (A002181 (n + 1)).toNat

end

end A006511.P17724067500284181226

/-! ## A006511.P9148981737878924534

`A032447(∑[A058277(n+1)])`
-/

namespace A006511.P9148981737878924534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058277 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032447 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A006511.P9148981737878924534

/-! ## A006511.P16370764067950389688

`filter[A057635(n+1), A381735(#)]`
-/

namespace A006511.P16370764067950389688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057635 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A381735 (f1 j).toNat = 1) n)

end

end A006511.P16370764067950389688

/-! ## A006511.P6676776707274571468

`filter[A057635(n+1), A043545(#)]`
-/

namespace A006511.P6676776707274571468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057635 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A043545 (f1 j).toNat = 1) n)

end

end A006511.P6676776707274571468

/-!
# A006512: Greater of twin primes.

The programs for A006512, the canonical program `A006512.P8157243218962949380` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006512 has offset 1).

The definition of A006512 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001359, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A006512.P8157243218962949380

`2+A001359(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A006512

/-- `2+A001359(n+1)` -/
def P8157243218962949380.Spec : Prop :=
  ∀ n, P8157243218962949380.a n = A006512 (n + 1)

theorem P8157243218962949380.correct : P8157243218962949380.Spec := by
  intro n
  simp only [A006512, Nat.add_sub_cancel]

end A006512

/-! ## A006512.P1989640228153219094

`sqrt(A108604(1+n))`
-/

namespace A006512.P1989640228153219094
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A108604 (1 + n) : ℝ)

end

end A006512.P1989640228153219094

namespace A006512

/-- `sqrt(A108604(1+n))` -/
def P1989640228153219094.Spec : Prop :=
  ∀ n, P1989640228153219094.a n = (A006512 (n + 1) : ℝ)

end A006512

/-! ## A006512.P5519553535379873848

`1+A014574(1+n)`
-/

namespace A006512.P5519553535379873848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A014574 (1 + n)

end

end A006512.P5519553535379873848

namespace A006512

/-- `1+A014574(1+n)` -/
def P5519553535379873848.Spec : Prop :=
  ∀ n, P5519553535379873848.a n = A006512 (n + 1)

end A006512

/-! ## A006512.P543438744542995013

`A144834(n+1)+3`
-/

namespace A006512.P543438744542995013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144834 (n + 1) + 3

end

end A006512.P543438744542995013

namespace A006512

/-- `A144834(n+1)+3` -/
def P543438744542995013.Spec : Prop :=
  ∀ n, P543438744542995013.a n = A006512 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P543438744542995013.correct : P543438744542995013.Spec := by
  intro n
  simp only [A006512, Nat.add_sub_cancel, A006512.P543438744542995013.a, A006512.P8157243218962949380.a, A001359, A001359.P8865495035699438537.a, A144834, A144834.P8121320371945032170.a, A077800, A077800.P16009445446139691322.a, A096281, A096281.P9870488552655544131.a, A008619, A008619.P16053834178911111118.a, A014574, A014574.P4587706211531852143.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A006512

/-! ## A006512.P1574008006257029732

`A176810(n+1)/2`
-/

namespace A006512.P1574008006257029732
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176810 (n + 1) : ℚ) / 2

end

end A006512.P1574008006257029732

namespace A006512

/-- `A176810(n+1)/2` -/
def P1574008006257029732.Spec : Prop :=
  ∀ n, P1574008006257029732.a n = (A006512 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1574008006257029732.correct : P1574008006257029732.Spec := by
  intro n
  simp only [A006512, Nat.add_sub_cancel, A006512.P1574008006257029732.a, A006512.P8157243218962949380.a, A001359, A001359.P8865495035699438537.a, A176810, A176810.P15699924405240602414.a, A077800, A077800.P16009445446139691322.a, A096281, A096281.P9870488552655544131.a, A008619, A008619.P16053834178911111118.a, A014574, A014574.P4587706211531852143.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A006512

/-! ## A006512.P15261007647192227355

`ceil(sqrt(A135286(n+1)))`
-/

namespace A006512.P15261007647192227355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A135286 (n + 1) : ℝ)⌉

end

end A006512.P15261007647192227355

namespace A006512

/-- `ceil(sqrt(A135286(n+1)))` -/
def P15261007647192227355.Spec : Prop :=
  ∀ n, P15261007647192227355.a n = A006512 (n + 1)

end A006512

/-! ## A006512.P528306447250634975

`sqrt(A075369(n+1))+1`
-/

namespace A006512.P528306447250634975
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A075369 (n + 1) : ℝ) + 1

end

end A006512.P528306447250634975

namespace A006512

/-- `sqrt(A075369(n+1))+1` -/
def P528306447250634975.Spec : Prop :=
  ∀ n, P528306447250634975.a n = (A006512 (n + 1) : ℝ)

end A006512

/-! ## A006512.P4069333636855274901

`2*A040040(n+1)+1`
-/

namespace A006512.P4069333636855274901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A040040 (n + 1) + 1

end

end A006512.P4069333636855274901

namespace A006512

/-- `2*A040040(n+1)+1` -/
def P4069333636855274901.Spec : Prop :=
  ∀ n, P4069333636855274901.a n = A006512 (n + 1)

end A006512

/-! ## A006512.P1473558019526130608

`A054735(n+1)/2+1`
-/

namespace A006512.P1473558019526130608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054735 (n + 1) : ℚ) / 2 + 1

end

end A006512.P1473558019526130608

namespace A006512

/-- `A054735(n+1)/2+1` -/
def P1473558019526130608.Spec : Prop :=
  ∀ n, P1473558019526130608.a n = (A006512 (n + 1) : ℚ)

end A006512

/-! ## A006512.P17162883106881384836

`A108605(n+1)/2+2`
-/

namespace A006512.P17162883106881384836
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108605 (n + 1) : ℚ) / 2 + 2

end

end A006512.P17162883106881384836

namespace A006512

/-- `A108605(n+1)/2+2` -/
def P17162883106881384836.Spec : Prop :=
  ∀ n, P17162883106881384836.a n = (A006512 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17162883106881384836.correct : P17162883106881384836.Spec := by
  intro n
  simp only [A006512, Nat.add_sub_cancel, A006512.P17162883106881384836.a, A006512.P8157243218962949380.a, A001359, A001359.P8865495035699438537.a, A108605, A108605.P8129486271106036592.a, A077800, A077800.P16009445446139691322.a, A096281, A096281.P9870488552655544131.a, A008619, A008619.P16053834178911111118.a, A014574, A014574.P4587706211531852143.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A006512

/-! ## A006512.P2739467141874996958

`A053319(n)+a(n-1)` with `a(0)=5`
-/

namespace A006512.P2739467141874996958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  A053319 n + a (n - 1)

end

end A006512.P2739467141874996958

namespace A006512

/-- `A053319(n)+a(n-1)` -/
def P2739467141874996958.Spec : Prop :=
  ∀ n, P2739467141874996958.a n = A006512 (n + 1)

end A006512

/-! ## A006512.P1408060648720470865

`A135284(n+1)+A053319(n+1)`
-/

namespace A006512.P1408060648720470865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135284 (n + 1) + A053319 (n + 1)

end

end A006512.P1408060648720470865

namespace A006512

/-- `A135284(n+1)+A053319(n+1)` -/
def P1408060648720470865.Spec : Prop :=
  ∀ n, P1408060648720470865.a n = A006512 (n + 1)

end A006512

/-! ## A006512.P8450006257290796543

`A126251(n+1)-A037074(n+1)`
-/

namespace A006512.P8450006257290796543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126251 (n + 1) - A037074 (n + 1)

end

end A006512.P8450006257290796543

namespace A006512

/-- `A126251(n+1)-A037074(n+1)` -/
def P8450006257290796543.Spec : Prop :=
  ∀ n, P8450006257290796543.a n = A006512 (n + 1)

end A006512

/-! ## A006512.P4831483907888827647

`A088176(n+1)-A084291(n+1)`
-/

namespace A006512.P4831483907888827647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088176 (n + 1) - A084291 (n + 1)

end

end A006512.P4831483907888827647

namespace A006512

/-- `A088176(n+1)-A084291(n+1)` -/
def P4831483907888827647.Spec : Prop :=
  ∀ n, P4831483907888827647.a n = A006512 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4831483907888827647.correct : P4831483907888827647.Spec := by
  intro n
  simp only [A006512, Nat.add_sub_cancel, A006512.P4831483907888827647.a, A006512.P8157243218962949380.a, A001359, A001359.P8865495035699438537.a, A084291, A084291.P10647105583727825963.a, A088176, A088176.P508922277924974894.a, A001223, A001223.P5034056745985311719.a, A077800, A077800.P16009445446139691322.a, A107770, A107770.P11208098202551847983.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A096281, A096281.P9870488552655544131.a, A008619, A008619.P16053834178911111118.a, A014574, A014574.P4587706211531852143.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A006512

/-! ## A006512.P17616307815465067185

`A172057(n+1)-A053319(n+1)`
-/

namespace A006512.P17616307815465067185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172057 (n + 1) - A053319 (n + 1)

end

end A006512.P17616307815465067185

namespace A006512

/-- `A172057(n+1)-A053319(n+1)` -/
def P17616307815465067185.Spec : Prop :=
  ∀ n, P17616307815465067185.a n = A006512 (n + 1)

end A006512

/-! ## A006512.P2230379791639218681

`A164274(n+1)-A167277(n+1)`
-/

namespace A006512.P2230379791639218681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164274 (n + 1) - A167277 (n + 1)

end

end A006512.P2230379791639218681

namespace A006512

/-- `A164274(n+1)-A167277(n+1)` -/
def P2230379791639218681.Spec : Prop :=
  ∀ n, P2230379791639218681.a n = A006512 (n + 1)

end A006512

/-! ## A006512.P6695943058338723295

`A108604(n+1)%A082669(n+1)`
-/

namespace A006512.P6695943058338723295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108604 (n + 1)) (A082669 (n + 1))

end

end A006512.P6695943058338723295

namespace A006512

/-- `A108604(n+1)%A082669(n+1)` -/
def P6695943058338723295.Spec : Prop :=
  ∀ n, P6695943058338723295.a n = A006512 (n + 1)

end A006512

/-! ## A006512.P6329322235520181308

`A095958(n+1)%A108605(n+1)`
-/

namespace A006512.P6329322235520181308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A095958 (n + 1)) (A108605 (n + 1))

end

end A006512.P6329322235520181308

namespace A006512

/-- `A095958(n+1)%A108605(n+1)` -/
def P6329322235520181308.Spec : Prop :=
  ∀ n, P6329322235520181308.a n = A006512 (n + 1)

end A006512

/-! ## A006512.P12682601903864405174

`A037074(n+1)%A176810(n+1)`
-/

namespace A006512.P12682601903864405174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037074 (n + 1)) (A176810 (n + 1))

end

end A006512.P12682601903864405174

namespace A006512

/-- `A037074(n+1)%A176810(n+1)` -/
def P12682601903864405174.Spec : Prop :=
  ∀ n, P12682601903864405174.a n = A006512 (n + 1)

end A006512

/-! ## A006512.P8965646826660501599

`A080699(n+1)%A176810(n+1)`
-/

namespace A006512.P8965646826660501599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A080699 (n + 1)) (A176810 (n + 1))

end

end A006512.P8965646826660501599

namespace A006512

/-- `A080699(n+1)%A176810(n+1)` -/
def P8965646826660501599.Spec : Prop :=
  ∀ n, P8965646826660501599.a n = A006512 (n + 1)

end A006512

/-! ## A006512.P3649377942429448539

`p?[p?[2*n+1]+2]`
-/

namespace A006512.P3649377942429448539
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A006512.P3649377942429448539

namespace A006512

/-- `p?[p?[2*n+1]+2]` -/
def P3649377942429448539.Spec : Prop :=
  ∀ n, (P3649377942429448539.a n : ℤ) = A006512 (n + 1)

end A006512

/-!
# A006513: Limit of the image of n after 2k iterates of `(3x+1)/2' map as k grows.

The programs for A006513, there is no canonical definition to state claims against.
-/

/-! ## A006513.P14757606274711210898

`A076182(1+n)+1`
-/

namespace A006513.P14757606274711210898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076182 (1 + n) + 1

end

end A006513.P14757606274711210898

/-! ## A006513.P8559945307080636281

`gcd(2, A064433(2+n))`
-/

namespace A006513.P8559945307080636281
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A064433 (2 + n))

end

end A006513.P8559945307080636281

/-! ## A006513.P13289018509663002836

`A006666(n+1)%2+1`
-/

namespace A006513.P13289018509663002836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006666 (n + 1)) 2 + 1

end

end A006513.P13289018509663002836

/-! ## A006513.P16856223151876328812

`A000034(A006666(n+1))`
-/

namespace A006513.P16856223151876328812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A006666 (n + 1)).toNat

end

end A006513.P16856223151876328812

/-! ## A006513.P13591234537273829353

`A040001(A064433(n+2))`
-/

namespace A006513.P13591234537273829353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A064433 (n + 2)).toNat

end

end A006513.P13591234537273829353

/-! ## A006513.P14033280956099914349

`A014709(2*A006666(n+1))`
-/

namespace A006513.P14033280956099914349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014709 (2 * A006666 (n + 1)).toNat

end

end A006513.P14033280956099914349

/-! ## A006513.P15408145019254768139

`A000035(A006666(n+1)+2)+1`
-/

namespace A006513.P15408145019254768139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A006666 (n + 1) + 2).toNat + 1

end

end A006513.P15408145019254768139

/-! ## A006513.P15285595960832838415

`gcd(4, A020639(A006666(n+1)+1))`
-/

namespace A006513.P15285595960832838415
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 4 (A020639 (A006666 (n + 1) + 1).toNat)

end

end A006513.P15285595960832838415

/-! ## A006513.P17077952518900813830

`A000108(1-(-1)^A006666(n+1))`
-/

namespace A006513.P17077952518900813830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (SequenceMachineLib.roundAway (1 - (-1 : ℚ) ^ (A006666 (n + 1) : ℤ))).toNat

end

end A006513.P17077952518900813830

/-! ## A006513.P17577144776474428293

`A007318(3-(-1)^A006666(n+1))`
-/

namespace A006513.P17577144776474428293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (SequenceMachineLib.roundAway (3 - (-1 : ℚ) ^ (A006666 (n + 1) : ℤ))).toNat

end

end A006513.P17577144776474428293

/-! ## A006513.P2739874017283526112

`runs[fp[A076054(n+1)]]`
-/

namespace A006513.P2739874017283526112
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076054 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A006513.P2739874017283526112

/-! ## A006513.P4460451214227328978

`2-A371689(2*(n+1))`
-/

namespace A006513.P4460451214227328978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A371689 (2 * (n + 1))

end

end A006513.P4460451214227328978

/-! ## A006513.P7971503659121594480

`A309154(n+1)%3`
-/

namespace A006513.P7971503659121594480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A309154 (n + 1)) 3

end

end A006513.P7971503659121594480

/-! ## A006513.P15553013246180457860

`A368300(8*(n+1))`
-/

namespace A006513.P15553013246180457860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368300 (8 * (n + 1))

end

end A006513.P15553013246180457860

/-!
# A006514: Primes p such that 2^p - 1 has at most 2 prime factors.

The programs for A006514, there is no canonical definition to state claims against.
-/

/-! ## A006514.P14525706357950711441

`p?[lt[A046800(n), 3]]`
-/

namespace A006514.P14525706357950711441
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046800 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A006514.P14525706357950711441

/-! ## A006514.P4486350162349759722

`p?[(n+1)*5%A046801(n+1)]`
-/

namespace A006514.P4486350162349759722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * Int.tmod 5 (A046801 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A006514.P4486350162349759722

/-! ## A006514.P3657296747905473212

`A000040(lt[A088863(1+n), 3]+1)`
-/

namespace A006514.P3657296747905473212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088863 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1)

end

end A006514.P3657296747905473212

/-! ## A006514.P8803613636276345787

`A008578(lt[A088863(n+1), 3]+2)`
-/

namespace A006514.P8803613636276345787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088863 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2)

end

end A006514.P8803613636276345787

/-! ## A006514.P6485622069102546606

`∪[A000043(n+1), A135978(n+1)]`
-/

namespace A006514.P6485622069102546606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000043 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135978 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A006514.P6485622069102546606

/-! ## A006514.P2060921176265898556

`p?[(n+1)*A003056(A046051(n+1))]`
-/

namespace A006514.P2060921176265898556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A003056 (A046051 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A006514.P2060921176265898556

/-! ## A006514.P8206895899177021071

`p?[(n+1)*A000045(A086251(n+1))]`
-/

namespace A006514.P8206895899177021071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000045 (A086251 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A006514.P8206895899177021071

/-! ## A006514.P5351766541240002560

`eq[A003415(n), A065033(A046800(n))]`
-/

namespace A006514.P5351766541240002560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A046800 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A006514.P5351766541240002560

/-! ## A006514.P18336356830610721550

`p?[A008620(A046800(n))*A114112(n+1)]`
-/

namespace A006514.P18336356830610721550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A046800 n).toNat * A114112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A006514.P18336356830610721550

/-! ## A006514.P15913616900445453220

`p?[A283455(n+1)]`
-/

namespace A006514.P15913616900445453220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283455 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A006514.P15913616900445453220

/-!
# A006515: Mersenne numbers with at most 2 prime factors.

The programs for A006515, there is no canonical definition to state claims against.
-/

/-! ## A006515.P2408315677877793541

`A000225(A006514(n+1))`
-/

namespace A006515.P2408315677877793541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (A006514 (n + 1)).toNat

end

end A006515.P2408315677877793541

/-! ## A006515.P17854792175101710796

`2^A006514(n+1)-1`
-/

namespace A006515.P17854792175101710796
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A006514 (n + 1) : ℤ) - 1

end

end A006515.P17854792175101710796

/-! ## A006515.P2338325718354786973

`A000079(p?[A283455(n+1)])-1`
-/

namespace A006515.P2338325718354786973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283455 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat - 1

end

end A006515.P2338325718354786973

/-! ## A006515.P6160530304494858141

`record[root(2^A000040(n+1)-1, A304382(n+1))]`
-/

namespace A006515.P6160530304494858141
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((2 : ℚ) ^ (A000040 (n + 1) : ℤ) - 1 : ℝ) ^ (1 / (A304382 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006515.P6160530304494858141

/-! ## A006515.P2602382666146504173

`A001348(A260340(n)*A383246(n+1))`
-/

namespace A006515.P2602382666146504173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001348 (A260340 n * A383246 (n + 1)).toNat

end

end A006515.P2602382666146504173

/-!
# A006516: a(n) = 2^(n-1)*(2^n - 1), n >= 0.

The programs for A006516, the canonical program `A006516.P9917102935994464147` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006516 has offset 0).

The definition of A006516 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A006516.anchor (n : ℕ) : (A006516 n : ℚ) = (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((2 ^ n : ℤ) - 1 : ℚ)` in `Proof.A006.A006516`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006516.P6395838419982811677

`ogf(x/(1-6x+8x^2))`
-/

namespace A006516.P6395838419982811677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -6, 8] n

end

end A006516.P6395838419982811677

namespace A006516

/-- `ogf(x/(1-6x+8x^2))` -/
def P6395838419982811677.Spec : Prop :=
  ∀ n, P6395838419982811677.a n = A006516 n

end A006516

/-! ## A006516.P9917102935994464147

`2^(n-1)*(2^n-1)`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006516

/-- `2^(n-1)*(2^n-1)` -/
def P9917102935994464147.Spec : Prop :=
  ∀ n, P9917102935994464147.a n = (A006516 n : ℚ)

end A006516

/-! ## A006516.P14395339880805769554

`C(2^n, 2)`
-/

namespace A006516.P14395339880805769554
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 ^ n) 2

end

end A006516.P14395339880805769554

namespace A006516

/-- `C(2^n, 2)` -/
def P14395339880805769554.Spec : Prop :=
  ∀ n, (P14395339880805769554.a n : ℤ) = A006516 n

end A006516

/-! ## A006516.P1973525722277720678

`A153006(2^n-1)`
-/

namespace A006516.P1973525722277720678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153006 (2 ^ n - 1)

end

end A006516.P1973525722277720678

namespace A006516

/-- `A153006(2^n-1)` -/
def P1973525722277720678.Spec : Prop :=
  ∀ n, P1973525722277720678.a n = A006516 n

end A006516

/-! ## A006516.P17887234303251241426

`A062955(2^n)`
-/

namespace A006516.P17887234303251241426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062955 (2 ^ n)

end

end A006516.P17887234303251241426

namespace A006516

/-- `A062955(2^n)` -/
def P17887234303251241426.Spec : Prop :=
  ∀ n, P17887234303251241426.a n = A006516 n

end A006516

/-! ## A006516.P8718266179037296843

`∑{#}[n-1, 2^(n-1+#)]`
-/

namespace A006516.P8718266179037296843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (2 : ℚ) ^ ((n : ℤ) - 1 + (k : ℤ) : ℤ)

end

end A006516.P8718266179037296843

namespace A006516

/-- `∑{#}[n-1, 2^(n-1+#)]` -/
def P8718266179037296843.Spec : Prop :=
  ∀ n, P8718266179037296843.a n = (A006516 n : ℚ)

end A006516

/-! ## A006516.P5272652802389067037

`lcm(2^n-1, floor(2^(n-1)))`
-/

namespace A006516.P5272652802389067037
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((2 ^ n : ℤ) - 1) ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

end

end A006516.P5272652802389067037

namespace A006516

/-- `lcm(2^n-1, floor(2^(n-1)))` -/
def P5272652802389067037.Spec : Prop :=
  ∀ n, (P5272652802389067037.a n : ℤ) = A006516 n

end A006516

/-! ## A006516.P6197482202951730021

`6*a(n-1)-8*a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A006516.P6197482202951730021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  6 * a (n - 1) - 8 * a (n - 2)

end

end A006516.P6197482202951730021

namespace A006516

/-- `6*a(n-1)-8*a(n-2)` -/
def P6197482202951730021.Spec : Prop :=
  ∀ n, P6197482202951730021.a n = A006516 n

end A006516

/-! ## A006516.P12936223423982544799

`a(n-1)+a(n-1)+4^(n-1)` with `a(0)=0`
-/

namespace A006516.P12936223423982544799
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (a (n - 1) + (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ))

end

end A006516.P12936223423982544799

namespace A006516

/-- `a(n-1)+a(n-1)+4^(n-1)` -/
def P12936223423982544799.Spec : Prop :=
  ∀ n, P12936223423982544799.a n = (A006516 n : ℚ)

end A006516

/-! ## A006516.P8222535165238895373

`Δ[A006095(n)]`
-/

namespace A006516.P8222535165238895373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006095 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A006516.P8222535165238895373

namespace A006516

/-- `Δ[A006095(n)]` -/
def P8222535165238895373.Spec : Prop :=
  ∀ n, P8222535165238895373.a n = A006516 n

end A006516

/-! ## A006516.P9372872204864949998

`A134169(n)-1`
-/

namespace A006516.P9372872204864949998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134169 n - 1

end

end A006516.P9372872204864949998

namespace A006516

/-- `A134169(n)-1` -/
def P9372872204864949998.Spec : Prop :=
  ∀ n, P9372872204864949998.a n = A006516 n

end A006516

/-! ## A006516.P14227033634672186648

`A007179(2*n)`
-/

namespace A006516.P14227033634672186648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007179 (2 * n)

end

end A006516.P14227033634672186648

namespace A006516

/-- `A007179(2*n)` -/
def P14227033634672186648.Spec : Prop :=
  ∀ n, P14227033634672186648.a n = A006516 n

end A006516

/-! ## A006516.P16304873763591766202

`A137173(2*n)`
-/

namespace A006516.P16304873763591766202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137173 (2 * n)

end

end A006516.P16304873763591766202

namespace A006516

/-- `A137173(2*n)` -/
def P16304873763591766202.Spec : Prop :=
  ∀ n, P16304873763591766202.a n = A006516 n

end A006516

/-! ## A006516.P13087469903489030456

`A020522(n)/2`
-/

namespace A006516.P13087469903489030456
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020522 n : ℚ) / 2

end

end A006516.P13087469903489030456

namespace A006516

/-- `A020522(n)/2` -/
def P13087469903489030456.Spec : Prop :=
  ∀ n, P13087469903489030456.a n = (A006516 n : ℚ)

end A006516

/-! ## A006516.P14358586855460341571

`A113979(Δ[n²])`
-/

namespace A006516.P14358586855460341571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113979 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A006516.P14358586855460341571

namespace A006516

/-- `A113979(Δ[n²])` -/
def P14358586855460341571.Spec : Prop :=
  ∀ n, P14358586855460341571.a n = A006516 n

end A006516

/-! ## A006516.P18180220222367917054

`floor(A020515(n)/2)`
-/

namespace A006516.P18180220222367917054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A020515 n : ℚ) / 2⌋

end

end A006516.P18180220222367917054

namespace A006516

/-- `floor(A020515(n)/2)` -/
def P18180220222367917054.Spec : Prop :=
  ∀ n, P18180220222367917054.a n = A006516 n

end A006516

/-! ## A006516.P5755959740545237671

`ceil(A156589(n)/2)`
-/

namespace A006516.P5755959740545237671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A156589 n : ℚ) / 2⌉

end

end A006516.P5755959740545237671

namespace A006516

/-- `ceil(A156589(n)/2)` -/
def P5755959740545237671.Spec : Prop :=
  ∀ n, P5755959740545237671.a n = A006516 n

end A006516

/-! ## A006516.P2138439166474724665

`A170939(n)/2-1`
-/

namespace A006516.P2138439166474724665
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A170939 n : ℚ) / 2 - 1

end

end A006516.P2138439166474724665

namespace A006516

/-- `A170939(n)/2-1` -/
def P2138439166474724665.Spec : Prop :=
  ∀ n, P2138439166474724665.a n = (A006516 n : ℚ)

end A006516

/-! ## A006516.P13314770066557270674

`A014236(2*n)/2`
-/

namespace A006516.P13314770066557270674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014236 (2 * n) : ℚ) / 2

end

end A006516.P13314770066557270674

namespace A006516

/-- `A014236(2*n)/2` -/
def P13314770066557270674.Spec : Prop :=
  ∀ n, P13314770066557270674.a n = (A006516 n : ℚ)

end A006516

/-! ## A006516.P2728718737591150243

`A233411(2*n)/2`
-/

namespace A006516.P2728718737591150243
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A233411 (2 * n) : ℚ) / 2

end

end A006516.P2728718737591150243

namespace A006516

/-- `A233411(2*n)/2` -/
def P2728718737591150243.Spec : Prop :=
  ∀ n, P2728718737591150243.a n = (A006516 n : ℚ)

end A006516

/-!
# A006517: Numbers k such that k divides 2^k + 2.

The programs for A006517, there is no canonical definition to state claims against.
-/

/-! ## A006517.P15737050308603733573

`∏{p}[A029252(2*4^n), #]`
-/

namespace A006517.P15737050308603733573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029252 (2 * 4 ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A006517.P15737050308603733573

/-!
# A006519: Highest power of 2 dividing n.

The programs for A006519, the canonical program `A006519.P10435570611646570274` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006519 has offset 1).

The definition of A006519 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A006519.P17909828695691393797

`2^val(n+1, 2)`
-/

namespace A006519.P17909828695691393797
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (n + 1) 2

end

end A006519.P17909828695691393797

namespace A006519

/-- `2^val(n+1, 2)` -/
def P17909828695691393797.Spec : Prop :=
  ∀ n, (P17909828695691393797.a n : ℤ) = A006519 (n + 1)

end A006519

/-! ## A006519.P2605763575925115840

`and(n+1, -(n+1))`
-/

namespace A006519.P2605763575925115840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (-(n + 1 : ℤ))

end

end A006519.P2605763575925115840

namespace A006519

/-- `and(n+1, -(n+1))` -/
def P2605763575925115840.Spec : Prop :=
  ∀ n, P2605763575925115840.a n = A006519 (n + 1)

end A006519

/-! ## A006519.P10435570611646570274

`A171977(n+1)/2`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A006519

/-- `A171977(n+1)/2` -/
def P10435570611646570274.Spec : Prop :=
  ∀ n, P10435570611646570274.a n = (A006519 (n + 1) : ℚ)

end A006519

/-! ## A006519.P17315310969341040853

`2^A007814(n+1)`
-/

namespace A006519.P17315310969341040853
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A007814 (n + 1) : ℤ)

end

end A006519.P17315310969341040853

namespace A006519

/-- `2^A007814(n+1)` -/
def P17315310969341040853.Spec : Prop :=
  ∀ n, P17315310969341040853.a n = (A006519 (n + 1) : ℚ)

end A006519

/-! ## A006519.P11561294312909392603

`2^(A001511(n+1)-1)`
-/

namespace A006519.P11561294312909392603
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001511 (n + 1) - 1 : ℤ)

end

end A006519.P11561294312909392603

namespace A006519

/-- `2^(A001511(n+1)-1)` -/
def P11561294312909392603.Spec : Prop :=
  ∀ n, P11561294312909392603.a n = (A006519 (n + 1) : ℚ)

end A006519

/-! ## A006519.P18354689664159050076

`(n+1)/A000265(n+1)`
-/

namespace A006519.P18354689664159050076
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A000265 (n + 1) : ℚ)

end

end A006519.P18354689664159050076

namespace A006519

/-- `(n+1)/A000265(n+1)` -/
def P18354689664159050076.Spec : Prop :=
  ∀ n, P18354689664159050076.a n = (A006519 (n + 1) : ℚ)

end A006519

/-! ## A006519.P14004589143267218414

`A011782(A001511(n+1))`
-/

namespace A006519.P14004589143267218414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A001511 (n + 1)).toNat

end

end A006519.P14004589143267218414

namespace A006519

/-- `A011782(A001511(n+1))` -/
def P14004589143267218414.Spec : Prop :=
  ∀ n, P14004589143267218414.a n = A006519 (n + 1)

end A006519

/-! ## A006519.P18266392377217493541

`abs(A003188(n)-A003188(n+1))`
-/

namespace A006519.P18266392377217493541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A003188 n - A003188 (n + 1)|

end

end A006519.P18266392377217493541

namespace A006519

/-- `abs(A003188(n)-A003188(n+1))` -/
def P18266392377217493541.Spec : Prop :=
  ∀ n, P18266392377217493541.a n = A006519 (n + 1)

end A006519

/-! ## A006519.P8689079548806982484

`2^floor(A002487(n)/A002487(n+1))`
-/

namespace A006519.P8689079548806982484
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(A002487 n : ℚ) / (A002487 (n + 1) : ℚ)⌋ : ℤ)

end

end A006519.P8689079548806982484

namespace A006519

/-- `2^floor(A002487(n)/A002487(n+1))` -/
def P8689079548806982484.Spec : Prop :=
  ∀ n, P8689079548806982484.a n = (A006519 (n + 1) : ℚ)

end A006519

/-! ## A006519.P3435922569399745085

`gcd(2^(n+1), n+1)`
-/

namespace A006519.P3435922569399745085
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 ^ (n + 1)) (n + 1)

end

end A006519.P3435922569399745085

namespace A006519

/-- `gcd(2^(n+1), n+1)` -/
def P3435922569399745085.Spec : Prop :=
  ∀ n, (P3435922569399745085.a n : ℤ) = A006519 (n + 1)

end A006519

/-! ## A006519.P14283842647976334776

`(1/(A000203(2*(n+1))/A000203(n+1)-2)+1)/2`
-/

namespace A006519.P14283842647976334776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 / ((A000203 (2 * (n + 1)) : ℚ) / (A000203 (n + 1) : ℚ) - 2) + 1) / 2

end

end A006519.P14283842647976334776

namespace A006519

/-- `(1/(A000203(2*(n+1))/A000203(n+1)-2)+1)/2` -/
def P14283842647976334776.Spec : Prop :=
  ∀ n, P14283842647976334776.a n = (A006519 (n + 1) : ℚ)

end A006519

/-! ## A006519.P16022004621966357830

`or(n, n+1)-n`
-/

namespace A006519.P16022004621966357830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor n (n + 1) : ℤ) - (n : ℤ)

end

end A006519.P16022004621966357830

namespace A006519

/-- `or(n, n+1)-n` -/
def P16022004621966357830.Spec : Prop :=
  ∀ n, P16022004621966357830.a n = A006519 (n + 1)

end A006519

/-! ## A006519.P12743235421528143570

`xor(n, or(n, n+1))`
-/

namespace A006519.P12743235421528143570
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (Nat.lor n (n + 1))

end

end A006519.P12743235421528143570

namespace A006519

/-- `xor(n, or(n, n+1))` -/
def P12743235421528143570.Spec : Prop :=
  ∀ n, (P12743235421528143570.a n : ℤ) = A006519 (n + 1)

end A006519

/-! ## A006519.P5927323203286495544

`ceil(xor(n, n+1)/2)`
-/

namespace A006519.P5927323203286495544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor n (n + 1) : ℚ) / 2⌉

end

end A006519.P5927323203286495544

namespace A006519

/-- `ceil(xor(n, n+1)/2)` -/
def P5927323203286495544.Spec : Prop :=
  ∀ n, P5927323203286495544.a n = A006519 (n + 1)

end A006519

/-! ## A006519.P6849854768299223726

`round(xor(n, n+1)/2)`
-/

namespace A006519.P6849854768299223726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor n (n + 1) : ℚ) / 2)

end

end A006519.P6849854768299223726

namespace A006519

/-- `round(xor(n, n+1)/2)` -/
def P6849854768299223726.Spec : Prop :=
  ∀ n, P6849854768299223726.a n = A006519 (n + 1)

end A006519

/-! ## A006519.P2993281834143153286

`ceil(cosh(log(xor(n, n+1))))`
-/

namespace A006519.P2993281834143153286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.log (Nat.xor n (n + 1) : ℝ))⌉

end

end A006519.P2993281834143153286

namespace A006519

/-- `ceil(cosh(log(xor(n, n+1))))` -/
def P2993281834143153286.Spec : Prop :=
  ∀ n, P2993281834143153286.a n = A006519 (n + 1)

end A006519

/-! ## A006519.P1593467417987258453

`round(cosh(log(xor(n, n+1))))`
-/

namespace A006519.P1593467417987258453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cosh (Real.log (Nat.xor n (n + 1) : ℝ)))

end

end A006519.P1593467417987258453

namespace A006519

/-- `round(cosh(log(xor(n, n+1))))` -/
def P1593467417987258453.Spec : Prop :=
  ∀ n, P1593467417987258453.a n = A006519 (n + 1)

end A006519

/-! ## A006519.P10481519597836783101

`(xor(n, n+1)+1)/2`
-/

namespace A006519.P10481519597836783101
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor n (n + 1) + 1 : ℚ) / 2

end

end A006519.P10481519597836783101

namespace A006519

/-- `(xor(n, n+1)+1)/2` -/
def P10481519597836783101.Spec : Prop :=
  ∀ n, P10481519597836783101.a n = (A006519 (n + 1) : ℚ)

end A006519

/-! ## A006519.P6718535890760425859

`1-and(n, n+1)+n`
-/

namespace A006519.P6718535890760425859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.land n (n + 1) : ℤ) + (n : ℤ)

end

end A006519.P6718535890760425859

namespace A006519

/-- `1-and(n, n+1)+n` -/
def P6718535890760425859.Spec : Prop :=
  ∀ n, P6718535890760425859.a n = A006519 (n + 1)

end A006519

/-! ## A006519.P13572984475141321806

`abs(or(n+1, -(n+1)))`
-/

namespace A006519.P13572984475141321806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor (n + 1 : ℤ) (-(n + 1 : ℤ))|

end

end A006519.P13572984475141321806

namespace A006519

/-- `abs(or(n+1, -(n+1)))` -/
def P13572984475141321806.Spec : Prop :=
  ∀ n, P13572984475141321806.a n = A006519 (n + 1)

end A006519

/-!
# A006520: Partial sums of A006519.

The programs for A006520, the canonical program `A006520.P1719427707972863526` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006520 has offset 1).

The definition of A006520 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A006520.P1719427707972863526

`A136013(n+1)+n+1`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A006520

/-- `A136013(n+1)+n+1` -/
def P1719427707972863526.Spec : Prop :=
  ∀ n, P1719427707972863526.a n = A006520 (n + 1)

theorem P1719427707972863526.correct : P1719427707972863526.Spec := by
  intro n
  simp only [A006520, Nat.add_sub_cancel]

end A006520

/-! ## A006520.P2937145340138827376

`A159699(n+1)-(n+1)`
-/

namespace A006520.P2937145340138827376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159699 (n + 1) - (n + 1 : ℤ)

end

end A006520.P2937145340138827376

namespace A006520

/-- `A159699(n+1)-(n+1)` -/
def P2937145340138827376.Spec : Prop :=
  ∀ n, P2937145340138827376.a n = A006520 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2937145340138827376.correct : P2937145340138827376.Spec := by
  intro n
  simp only [A006520, Nat.add_sub_cancel, A006520.P2937145340138827376.a, A006520.P1719427707972863526.a, A136013, A136013.P12572160085575880269.a, A159699, A159699.P10776547008237270048.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A006520

/-! ## A006520.P587101674422628692

`∑[2^val(1+n, 2)]`
-/

namespace A006520.P587101674422628692
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (1 + n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006520.P587101674422628692

namespace A006520

/-- `∑[2^val(1+n, 2)]` -/
def P587101674422628692.Spec : Prop :=
  ∀ n, (P587101674422628692.a n : ℤ) = A006520 (n + 1)

end A006520

/-! ## A006520.P13414746931719233291

`∑[or(1+n, n)-n]`
-/

namespace A006520.P13414746931719233291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor (1 + n) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006520.P13414746931719233291

namespace A006520

/-- `∑[or(1+n, n)-n]` -/
def P13414746931719233291.Spec : Prop :=
  ∀ n, P13414746931719233291.a n = A006520 (n + 1)

end A006520

/-! ## A006520.P5839066364203728536

`∑[xor(n, or(n+1, n))]`
-/

namespace A006520.P5839066364203728536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (Nat.lor (n + 1) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006520.P5839066364203728536

namespace A006520

/-- `∑[xor(n, or(n+1, n))]` -/
def P5839066364203728536.Spec : Prop :=
  ∀ n, (P5839066364203728536.a n : ℤ) = A006520 (n + 1)

end A006520

/-! ## A006520.P1441577910428418552

`∑[and(n+1, xor(n, -1))]`
-/

namespace A006520.P1441577910428418552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (Int.xor (n : ℤ) (-1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006520.P1441577910428418552

namespace A006520

/-- `∑[and(n+1, xor(n, -1))]` -/
def P1441577910428418552.Spec : Prop :=
  ∀ n, P1441577910428418552.a n = A006520 (n + 1)

end A006520

/-! ## A006520.P7274579130039432249

`∑[and(n+1, -(n+1))]`
-/

namespace A006520.P7274579130039432249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (-(n + 1 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006520.P7274579130039432249

namespace A006520

/-- `∑[and(n+1, -(n+1))]` -/
def P7274579130039432249.Spec : Prop :=
  ∀ n, P7274579130039432249.a n = A006520 (n + 1)

end A006520

/-! ## A006520.P16206073300608897000

`∑[ceil(xor(n, n+1)/2)]`
-/

namespace A006520.P16206073300608897000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor n (n + 1) : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006520.P16206073300608897000

namespace A006520

/-- `∑[ceil(xor(n, n+1)/2)]` -/
def P16206073300608897000.Spec : Prop :=
  ∀ n, P16206073300608897000.a n = A006520 (n + 1)

end A006520

/-! ## A006520.P9493822121592577745

`∑[round(xor(n, n+1)/2)]`
-/

namespace A006520.P9493822121592577745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor n (n + 1) : ℚ) / 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006520.P9493822121592577745

namespace A006520

/-- `∑[round(xor(n, n+1)/2)]` -/
def P9493822121592577745.Spec : Prop :=
  ∀ n, P9493822121592577745.a n = A006520 (n + 1)

end A006520

/-! ## A006520.P2341576517632602446

`∑[(xor(n, n+1)+1)/2]`
-/

namespace A006520.P2341576517632602446
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor n (n + 1) + 1 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006520.P2341576517632602446

namespace A006520

/-- `∑[(xor(n, n+1)+1)/2]` -/
def P2341576517632602446.Spec : Prop :=
  ∀ n, P2341576517632602446.a n = (A006520 (n + 1) : ℚ)

end A006520

/-! ## A006520.P4384423594939344721

`∑[gcd(n+1, (3-n)^10)]`
-/

namespace A006520.P4384423594939344721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) ((3 - (n : ℤ)) ^ 10)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006520.P4384423594939344721

namespace A006520

/-- `∑[gcd(n+1, (3-n)^10)]` -/
def P4384423594939344721.Spec : Prop :=
  ∀ n, (P4384423594939344721.a n : ℤ) = A006520 (n + 1)

end A006520

/-! ## A006520.P18378312095636259458

`∑[1-and(n, n+1)+n]`
-/

namespace A006520.P18378312095636259458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.land n (n + 1) : ℤ) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006520.P18378312095636259458

namespace A006520

/-- `∑[1-and(n, n+1)+n]` -/
def P18378312095636259458.Spec : Prop :=
  ∀ n, P18378312095636259458.a n = A006520 (n + 1)

end A006520

/-! ## A006520.P1082431332147480222

`∑[abs(or(n+1, -(n+1)))]`
-/

namespace A006520.P1082431332147480222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor (n + 1 : ℤ) (-(n + 1 : ℤ))|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006520.P1082431332147480222

namespace A006520

/-- `∑[abs(or(n+1, -(n+1)))]` -/
def P1082431332147480222.Spec : Prop :=
  ∀ n, P1082431332147480222.a n = A006520 (n + 1)

end A006520

/-! ## A006520.P13489832525482737384

`∑[-or(n+1, -(n+1))]`
-/

namespace A006520.P13489832525482737384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor (n + 1 : ℤ) (-(n + 1 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006520.P13489832525482737384

namespace A006520

/-- `∑[-or(n+1, -(n+1))]` -/
def P13489832525482737384.Spec : Prop :=
  ∀ n, P13489832525482737384.a n = A006520 (n + 1)

end A006520

/-! ## A006520.P13361798728851987362

`∑[(n+1)%xor(n, -(n+2))]`
-/

namespace A006520.P13361798728851987362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (Int.xor (n : ℤ) (-(n + 2 : ℤ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006520.P13361798728851987362

namespace A006520

/-- `∑[(n+1)%xor(n, -(n+2))]` -/
def P13361798728851987362.Spec : Prop :=
  ∀ n, P13361798728851987362.a n = A006520 (n + 1)

end A006520

/-! ## A006520.P6641881287013312762

`∑[or(n, n+1)%(n+1)+1]`
-/

namespace A006520.P6641881287013312762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (n + 1) % (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006520.P6641881287013312762

namespace A006520

/-- `∑[or(n, n+1)%(n+1)+1]` -/
def P6641881287013312762.Spec : Prop :=
  ∀ n, (P6641881287013312762.a n : ℤ) = A006520 (n + 1)

end A006520

/-! ## A006520.P16732257139038992599

`a(n-1)+2^val(n+1, 2)` with `a(0)=1`
-/

namespace A006520.P16732257139038992599
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 2 ^ SequenceMachineLib.valuation (n + 1) 2

end

end A006520.P16732257139038992599

namespace A006520

/-- `a(n-1)+2^val(n+1, 2)` -/
def P16732257139038992599.Spec : Prop :=
  ∀ n, (P16732257139038992599.a n : ℤ) = A006520 (n + 1)

end A006520

/-! ## A006520.P4526448179594819198

`a(n-1)+or(n, n+1)-n` with `a(0)=1`
-/

namespace A006520.P4526448179594819198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ((Nat.lor n (n + 1) : ℤ) - (n : ℤ))

end

end A006520.P4526448179594819198

namespace A006520

/-- `a(n-1)+or(n, n+1)-n` -/
def P4526448179594819198.Spec : Prop :=
  ∀ n, P4526448179594819198.a n = A006520 (n + 1)

end A006520

/-! ## A006520.P8185098695010224766

`a(n-1)+and(n+1, -(n+1))` with `a(0)=1`
-/

namespace A006520.P8185098695010224766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.land (n + 1 : ℤ) (-(n + 1 : ℤ))

end

end A006520.P8185098695010224766

namespace A006520

/-- `a(n-1)+and(n+1, -(n+1))` -/
def P8185098695010224766.Spec : Prop :=
  ∀ n, P8185098695010224766.a n = A006520 (n + 1)

end A006520

/-! ## A006520.P16932096844932761454

`a(n-1)+n+1-and(n, n+1)` with `a(0)=1`
-/

namespace A006520.P16932096844932761454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ((n + 1 : ℤ) - (Nat.land n (n + 1) : ℤ))

end

end A006520.P16932096844932761454

namespace A006520

/-- `a(n-1)+n+1-and(n, n+1)` -/
def P16932096844932761454.Spec : Prop :=
  ∀ n, P16932096844932761454.a n = A006520 (n + 1)

end A006520

/-!
# A006521: Numbers k such that k divides 2^k + 1.

The programs for A006521, there is no canonical definition to state claims against.
-/

/-! ## A006521.P11371316728418729983

`∪[3^n, A016057(n+1)]`
-/

namespace A006521.P11371316728418729983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016057 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A006521.P11371316728418729983

/-! ## A006521.P8868328991134110314

`∩[A014945(n+1), A093546(n+1)]`
-/

namespace A006521.P8868328991134110314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014945 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093546 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006521.P8868328991134110314

/-! ## A006521.P5524864699844660060

`∩[A014945(n+1), A045577(n+1)]`
-/

namespace A006521.P5524864699844660060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014945 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045577 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006521.P5524864699844660060

/-! ## A006521.P17273538177216598933

`∩[A045577(n+1), A093546(n+1)]`
-/

namespace A006521.P17273538177216598933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045577 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093546 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006521.P17273538177216598933

/-! ## A006521.P17800274577942414121

`∩[A045577(n+1), A125227(n+3)]`
-/

namespace A006521.P17800274577942414121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045577 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125227 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006521.P17800274577942414121

/-! ## A006521.P13633577228314959426

`∩[A014945(n+1), A015955(n+1)]`
-/

namespace A006521.P13633577228314959426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014945 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015955 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006521.P13633577228314959426

/-! ## A006521.P1952607269045347420

`∩[A015955(n+1), A045577(n+1)]`
-/

namespace A006521.P1952607269045347420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045577 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006521.P1952607269045347420

/-! ## A006521.P4152226360351128553

`∩[A014945(n+1), A045599(n+1)]`
-/

namespace A006521.P4152226360351128553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014945 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045599 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006521.P4152226360351128553

/-! ## A006521.P15801923016453541367

`∩[A015955(n+1), A045599(n+1)]`
-/

namespace A006521.P15801923016453541367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045599 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006521.P15801923016453541367

/-! ## A006521.P5267837618063289190

`∩[A045577(n+1), A045599(n+1)]`
-/

namespace A006521.P5267837618063289190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045577 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045599 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006521.P5267837618063289190

/-!
# A006522: 4-dimensional analog of centered polygonal numbers. Also number of regions created by sides and diagonals of a convex n-gon in general position.

The programs for A006522, the canonical program `A006522.P47590687387500014` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006522 has offset 0).

The definition of A006522 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A006522.P47590687387500014

`ogf((1-5x+10x^2-9x^3+4x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006522

/-- `ogf((1-5x+10x^2-9x^3+4x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P47590687387500014.Spec : Prop :=
  ∀ n, P47590687387500014.a n = A006522 n

theorem P47590687387500014.correct : P47590687387500014.Spec := by
  intro n
  simp only [A006522]

end A006522

/-! ## A006522.P4859656747607922183

`1/24*(n-1)*(n-2)*(n²-3*n+12)`
-/

namespace A006522.P4859656747607922183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 24 * ((n : ℤ) - 1 : ℚ) * ((n : ℤ) - 2 : ℚ) * ((n ^ 2 : ℤ) - (3 * n : ℤ) + 12 : ℚ)

end

end A006522.P4859656747607922183

namespace A006522

/-- `1/24*(n-1)*(n-2)*(n²-3*n+12)` -/
def P4859656747607922183.Spec : Prop :=
  ∀ n, P4859656747607922183.a n = (A006522 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4859656747607922183.correct : P4859656747607922183.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006522, Nat.add_sub_cancel, A006522.P4859656747607922183.a, A006522.P47590687387500014.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A006522

/-! ## A006522.P7169663687814708237

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=4`
-/

namespace A006522.P7169663687814708237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 1, 4] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A006522.P7169663687814708237

namespace A006522

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P7169663687814708237.Spec : Prop :=
  ∀ n, P7169663687814708237.a n = A006522 n

/-- Found by the tactic `generating_function`. -/
theorem P7169663687814708237.correct : P7169663687814708237.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006522, Nat.add_sub_cancel, A006522.P7169663687814708237.a, A006522.P47590687387500014.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A006522

/-! ## A006522.P12398939377771642227

`∑{#}[2, C(n, 2*#)]-n`
-/

namespace A006522.P12398939377771642227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose n (2 * k) : ℕ) : ℤ) - (n : ℤ)

end

end A006522.P12398939377771642227

namespace A006522

/-- `∑{#}[2, C(n, 2*#)]-n` -/
def P12398939377771642227.Spec : Prop :=
  ∀ n, P12398939377771642227.a n = A006522 n

/-- Found by the tactic `generating_function`. -/
theorem P12398939377771642227.correct : P12398939377771642227.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006522, Nat.add_sub_cancel, A006522.P12398939377771642227.f1, A006522.P12398939377771642227.a, A006522.P47590687387500014.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A006522

/-! ## A006522.P16738935763140386312

`∑[n-2]+C(n, 4)+3`
-/

namespace A006522.P16738935763140386312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (Nat.choose n 4 + 3 : ℤ)

end

end A006522.P16738935763140386312

namespace A006522

/-- `∑[n-2]+C(n, 4)+3` -/
def P16738935763140386312.Spec : Prop :=
  ∀ n, P16738935763140386312.a n = A006522 n

/-- Found by the tactic `generating_function`. -/
theorem P16738935763140386312.correct : P16738935763140386312.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006522, Nat.add_sub_cancel, A006522.P16738935763140386312.f1, A006522.P16738935763140386312.a, A006522.P47590687387500014.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A006522

/-! ## A006522.P15541778580609029183

`C(n, 2)+C(n, 4)-n+1`
-/

namespace A006522.P15541778580609029183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 + Nat.choose n 4 : ℤ) - (n : ℤ) + 1

end

end A006522.P15541778580609029183

namespace A006522

/-- `C(n, 2)+C(n, 4)-n+1` -/
def P15541778580609029183.Spec : Prop :=
  ∀ n, P15541778580609029183.a n = A006522 n

/-- Found by the tactic `generating_function`. -/
theorem P15541778580609029183.correct : P15541778580609029183.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006522, Nat.add_sub_cancel, A006522.P15541778580609029183.a, A006522.P47590687387500014.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A006522

/-! ## A006522.P7971952135728862455

`∑[n-1]-(n-2-C(n, 4))`
-/

namespace A006522.P7971952135728862455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n : ℤ) - 2 - (Nat.choose n 4 : ℤ))

end

end A006522.P7971952135728862455

namespace A006522

/-- `∑[n-1]-(n-2-C(n, 4))` -/
def P7971952135728862455.Spec : Prop :=
  ∀ n, P7971952135728862455.a n = A006522 n

/-- Found by the tactic `generating_function`. -/
theorem P7971952135728862455.correct : P7971952135728862455.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006522, Nat.add_sub_cancel, A006522.P7971952135728862455.f1, A006522.P7971952135728862455.a, A006522.P47590687387500014.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A006522

/-! ## A006522.P10823625606541781435

`∑[∑[∑[a(n-1)+1]]]` with `a(0)=1, a(1)=-3, a(2)=3, a(3)=0`
-/

namespace A006522.P10823625606541781435
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [1, -3, 3, 0] fun n f3 =>
  f3 (n - 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006522.P10823625606541781435

namespace A006522

/-- `∑[∑[∑[a(n-1)+1]]]` -/
def P10823625606541781435.Spec : Prop :=
  ∀ n, P10823625606541781435.a n = A006522 n

end A006522

/-! ## A006522.P9209099412431488859

`∑[∑[a(n-1)-(3-n)]]` with `a(0)=1, a(1)=-2, a(2)=1`
-/

namespace A006522.P9209099412431488859
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, -2, 1] fun n f2 =>
  f2 (n - 1) - (3 - (n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006522.P9209099412431488859

namespace A006522

/-- `∑[∑[a(n-1)-(3-n)]]` -/
def P9209099412431488859.Spec : Prop :=
  ∀ n, P9209099412431488859.a n = A006522 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9209099412431488859.correct : P9209099412431488859.Spec := by
  sequence_tactic Tactics.keepers_merged [A006522] [A006522.P9209099412431488859.f2, A006522.P9209099412431488859.f1, A006522.P9209099412431488859.a, A006522.P47590687387500014.a] []

end A006522

/-! ## A006522.P13196182974343824324

`round(A059173(n)/2-n)`
-/

namespace A006522.P13196182974343824324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A059173 n : ℚ) / 2 - (n : ℚ))

end

end A006522.P13196182974343824324

namespace A006522

/-- `round(A059173(n)/2-n)` -/
def P13196182974343824324.Spec : Prop :=
  ∀ n, P13196182974343824324.a n = A006522 n

end A006522

/-! ## A006522.P12931433026657296393

`A058923(n)+n*(n-2)`
-/

namespace A006522.P12931433026657296393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058923 n + (n : ℤ) * ((n : ℤ) - 2)

end

end A006522.P12931433026657296393

namespace A006522

/-- `A058923(n)+n*(n-2)` -/
def P12931433026657296393.Spec : Prop :=
  ∀ n, P12931433026657296393.a n = A006522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12931433026657296393.correct : P12931433026657296393.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006522] [A006522.P12931433026657296393.a, A006522.P47590687387500014.a] [A058923, A058923.P10239066423386123872.a]

end A006522

/-! ## A006522.P2380826574661857001

`A000332(n)+∑[n]+1-2*n`
-/

namespace A006522.P2380826574661857001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 n + (((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ) - (2 * n : ℤ))

end

end A006522.P2380826574661857001

namespace A006522

/-- `A000332(n)+∑[n]+1-2*n` -/
def P2380826574661857001.Spec : Prop :=
  ∀ n, P2380826574661857001.a n = A006522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2380826574661857001.correct : P2380826574661857001.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006522] [A006522.P2380826574661857001.f1, A006522.P2380826574661857001.a, A006522.P47590687387500014.a] [A000332, A000332.P5946310388023661265.a]

end A006522

/-! ## A006522.P13582364198475314251

`A067998(n)+A058923(n)`
-/

namespace A006522.P13582364198475314251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067998 n + A058923 n

end

end A006522.P13582364198475314251

namespace A006522

/-- `A067998(n)+A058923(n)` -/
def P13582364198475314251.Spec : Prop :=
  ∀ n, P13582364198475314251.a n = A006522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13582364198475314251.correct : P13582364198475314251.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006522] [A006522.P13582364198475314251.a, A006522.P47590687387500014.a] [A058923, A058923.P10239066423386123872.a, A067998, A067998.P12062298001294777272.a]

end A006522

/-! ## A006522.P5006328518309901245

`A000127(A028310(n))-n`
-/

namespace A006522.P5006328518309901245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000127 (A028310 n).toNat - (n : ℤ)

end

end A006522.P5006328518309901245

namespace A006522

/-- `A000127(A028310(n))-n` -/
def P5006328518309901245.Spec : Prop :=
  ∀ n, P5006328518309901245.a n = A006522 n

end A006522

/-! ## A006522.P2178754587864161412

`A119327(n)-A000566(n)`
-/

namespace A006522.P2178754587864161412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119327 n - A000566 n

end

end A006522.P2178754587864161412

namespace A006522

/-- `A119327(n)-A000566(n)` -/
def P2178754587864161412.Spec : Prop :=
  ∀ n, P2178754587864161412.a n = A006522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2178754587864161412.correct : P2178754587864161412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006522] [A006522.P2178754587864161412.a, A006522.P47590687387500014.a] [A000566, A000566.P16729495925051193587.a, A119327, A119327.P13126675522747056635.a]

end A006522

/-! ## A006522.P3718412903243365723

`A101338(n)-A046127(n)`
-/

namespace A006522.P3718412903243365723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101338 n - A046127 n

end

end A006522.P3718412903243365723

namespace A006522

/-- `A101338(n)-A046127(n)` -/
def P3718412903243365723.Spec : Prop :=
  ∀ n, P3718412903243365723.a n = A006522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3718412903243365723.correct : P3718412903243365723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006522] [A006522.P3718412903243365723.a, A006522.P47590687387500014.a] [A046127, A046127.P10871150297714877059.a, A101338, A101338.P18232808018276030738.a]

end A006522

/-! ## A006522.P11160113984143983643

`A152947(n+1)+A000332(n)-n`
-/

namespace A006522.P11160113984143983643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152947 (n + 1) + (A000332 n - (n : ℤ))

end

end A006522.P11160113984143983643

namespace A006522

/-- `A152947(n+1)+A000332(n)-n` -/
def P11160113984143983643.Spec : Prop :=
  ∀ n, P11160113984143983643.a n = A006522 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11160113984143983643.correct : P11160113984143983643.Spec := by
  sequence_tactic Tactics.window7_closers_references [A006522] [A006522.P11160113984143983643.a, A006522.P47590687387500014.a] [A000332, A000332.P5946310388023661265.a, A152947, A152947.P16367813442806996368.a]

end A006522

/-! ## A006522.P16175525237654380083

`A000124(n)+A000332(n)-A005843(n)`
-/

namespace A006522.P16175525237654380083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n + (A000332 n - A005843 n)

end

end A006522.P16175525237654380083

namespace A006522

/-- `A000124(n)+A000332(n)-A005843(n)` -/
def P16175525237654380083.Spec : Prop :=
  ∀ n, P16175525237654380083.a n = A006522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16175525237654380083.correct : P16175525237654380083.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006522] [A006522.P16175525237654380083.a, A006522.P47590687387500014.a] [A000124, A000124.P675563980313077261.a, A000332, A000332.P5946310388023661265.a, A005843, A005843.P3167286115683555970.a]

end A006522

/-! ## A006522.P14155029008223705795

`A000217(n+1)+A000332(n)-A008585(n)`
-/

namespace A006522.P14155029008223705795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + (A000332 n - A008585 n)

end

end A006522.P14155029008223705795

namespace A006522

/-- `A000217(n+1)+A000332(n)-A008585(n)` -/
def P14155029008223705795.Spec : Prop :=
  ∀ n, P14155029008223705795.a n = A006522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14155029008223705795.correct : P14155029008223705795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006522] [A006522.P14155029008223705795.a, A006522.P47590687387500014.a] [A000217, A000217.P10269402890581615239.a, A000332, A000332.P5946310388023661265.a, A008585, A008585.P13732812384316341435.a]

end A006522

/-! ## A006522.P14756058122580572585

`Δ[A050407(n)]+C(n, 4)`
-/

namespace A006522.P14756058122580572585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050407 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (Nat.choose n 4 : ℤ)

end

end A006522.P14756058122580572585

namespace A006522

/-- `Δ[A050407(n)]+C(n, 4)` -/
def P14756058122580572585.Spec : Prop :=
  ∀ n, P14756058122580572585.a n = A006522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14756058122580572585.correct : P14756058122580572585.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006522] [A006522.P14756058122580572585.f1, A006522.P14756058122580572585.a, A006522.P47590687387500014.a] [A050407, A050407.P1701616867197434212.a]

end A006522

/-!
# A006523: Sum ((-1)^(i+1)*binomial(n,i)*2^i*(2*n-1)!,i=1..n) for n odd.

The programs for A006523, the canonical program `A006523.P3990086829389569105` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006523 has offset 1).

The definition of A006523 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A006523.P3990086829389569105

`2*(4*(n+1)-3)!`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006523

/-- `2*(4*(n+1)-3)!` -/
def P3990086829389569105.Spec : Prop :=
  ∀ n, (P3990086829389569105.a n : ℤ) = A006523 (n + 1)

theorem P3990086829389569105.correct : P3990086829389569105.Spec := by
  intro n
  simp only [A006523, Nat.add_sub_cancel]

end A006523

/-! ## A006523.P3911371389471279173

`A098558(4*n+1)`
-/

namespace A006523.P3911371389471279173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098558 (4 * n + 1)

end

end A006523.P3911371389471279173

namespace A006523

/-- `A098558(4*n+1)` -/
def P3911371389471279173.Spec : Prop :=
  ∀ n, P3911371389471279173.a n = A006523 (n + 1)

end A006523

/-! ## A006523.P18024302585258437107

`2*A009445(2*n)`
-/

namespace A006523.P18024302585258437107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A009445 (2 * n)

end

end A006523.P18024302585258437107

namespace A006523

/-- `2*A009445(2*n)` -/
def P18024302585258437107.Spec : Prop :=
  ∀ n, P18024302585258437107.a n = A006523 (n + 1)

end A006523

/-! ## A006523.P15963018396972450547

`record[2*A266072(n)!]`
-/

namespace A006523.P15963018396972450547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.factorial (A266072 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006523.P15963018396972450547

namespace A006523

/-- `record[2*A266072(n)!]` -/
def P15963018396972450547.Spec : Prop :=
  ∀ n, (P15963018396972450547.a n : ℤ) = A006523 (n + 1)

end A006523

/-! ## A006523.P3625533273528205099

`A052898(4*n+1)-1`
-/

namespace A006523.P3625533273528205099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052898 (4 * n + 1) - 1

end

end A006523.P3625533273528205099

namespace A006523

/-- `A052898(4*n+1)-1` -/
def P3625533273528205099.Spec : Prop :=
  ∀ n, P3625533273528205099.a n = A006523 (n + 1)

end A006523

/-!
# A006525: Denominators of greedy Egyptian fraction for e - 2.

The programs for A006525, there is no canonical definition to state claims against.
-/

/-! ## A006525.P12717576834774553469

`A073422(A034448(n+1))+A035444(n)`
-/

namespace A006525.P12717576834774553469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073422 (A034448 (n + 1)).toNat + A035444 n

end

end A006525.P12717576834774553469

/-!
# A006527: a(n) = (n^3 + 2*n)/3.

The programs for A006527, the canonical program `A006527.P9716304181650537426` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006527 has offset 0).

The definition of A006527 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n^3+2*n)/3` (program `A006527.P15701773079670920191`, by `A006527.P15701773079670920191.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006527.P5106322537938939196

`n*(n²+2)/3`
-/

namespace A006527.P5106322537938939196
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n ^ 2 + 2) : ℚ) / 3

end

end A006527.P5106322537938939196

namespace A006527

/-- `n*(n²+2)/3` -/
def P5106322537938939196.Spec : Prop :=
  ∀ n, P5106322537938939196.a n = (A006527 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5106322537938939196.correct : P5106322537938939196.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A006527, Nat.add_sub_cancel, A006527.P5106322537938939196.a, A006527.P9716304181650537426.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A006527, Nat.add_sub_cancel, A006527.P5106322537938939196.a, A006527.P9716304181650537426.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A006527

/-! ## A006527.P15701773079670920191

`(n^3+2*n)/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A006527.P15701773079670920191
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 3 + 2 * n : ℚ) / 3

end

end A006527.P15701773079670920191

namespace A006527

/-- `(n^3+2*n)/3` -/
def P15701773079670920191.Spec : Prop :=
  ∀ n, P15701773079670920191.a n = (A006527 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15701773079670920191.correct : P15701773079670920191.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A006527, Nat.add_sub_cancel, A006527.P15701773079670920191.a, A006527.P9716304181650537426.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A006527, Nat.add_sub_cancel, A006527.P15701773079670920191.a, A006527.P9716304181650537426.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A006527

/-! ## A006527.P7602576890986292642

`C(n+2, 3)+C(n, 3)`
-/

namespace A006527.P7602576890986292642
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 3 + Nat.choose n 3

end

end A006527.P7602576890986292642

namespace A006527

/-- `C(n+2, 3)+C(n, 3)` -/
def P7602576890986292642.Spec : Prop :=
  ∀ n, (P7602576890986292642.a n : ℤ) = A006527 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P7602576890986292642.correct : P7602576890986292642.Spec := by
  sequence_tactic Tactics.offset_window_closers [A006527] [A006527.P7602576890986292642.a, A006527.P9716304181650537426.a] []

end A006527

/-! ## A006527.P8281320152532812707

`ogf((x+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A006527.P8281320152532812707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 1] [1, -4, 6, -4, 1] n

end

end A006527.P8281320152532812707

namespace A006527

/-- `ogf((x+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P8281320152532812707.Spec : Prop :=
  ∀ n, P8281320152532812707.a n = A006527 n

/-- Found by the tactic `generating_function`. -/
theorem P8281320152532812707.correct : P8281320152532812707.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006527, Nat.add_sub_cancel, A006527.P8281320152532812707.a, A006527.P9716304181650537426.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A006527

/-! ## A006527.P9716304181650537426

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=11`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006527

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P9716304181650537426.Spec : Prop :=
  ∀ n, P9716304181650537426.a n = A006527 n

theorem P9716304181650537426.correct : P9716304181650537426.Spec := by
  intro n
  simp only [A006527]

end A006527

/-! ## A006527.P18433021413305238612

`2*A000292(n)-A000290(n)`
-/

namespace A006527.P18433021413305238612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000292 n - A000290 n

end

end A006527.P18433021413305238612

namespace A006527

/-- `2*A000292(n)-A000290(n)` -/
def P18433021413305238612.Spec : Prop :=
  ∀ n, P18433021413305238612.a n = A006527 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18433021413305238612.correct : P18433021413305238612.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006527] [A006527.P18433021413305238612.a, A006527.P9716304181650537426.a] [A000290, A000290.P12206242496348924484.a, A000292, A000292.P18322089543142633594.a]

end A006527

/-! ## A006527.P7736252671188849451

`∑[n²]-C(n, 2)`
-/

namespace A006527.P7736252671188849451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.choose n 2 : ℤ)

end

end A006527.P7736252671188849451

namespace A006527

/-- `∑[n²]-C(n, 2)` -/
def P7736252671188849451.Spec : Prop :=
  ∀ n, P7736252671188849451.a n = A006527 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7736252671188849451.correct : P7736252671188849451.Spec := by
  sequence_tactic Tactics.keepers_merged [A006527] [A006527.P7736252671188849451.f1, A006527.P7736252671188849451.a, A006527.P9716304181650537426.a] []

end A006527

/-! ## A006527.P14460854574443935513

`n*or(2, n²)/3`
-/

namespace A006527.P14460854574443935513
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((Nat.lor 2 (n ^ 2) : ℚ) / 3)

end

end A006527.P14460854574443935513

namespace A006527

/-- `n*or(2, n²)/3` -/
def P14460854574443935513.Spec : Prop :=
  ∀ n, P14460854574443935513.a n = (A006527 n : ℚ)

end A006527

/-! ## A006527.P8124421964925378231

`n*xor(2, n²)/3`
-/

namespace A006527.P8124421964925378231
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((Nat.xor 2 (n ^ 2) : ℚ) / 3)

end

end A006527.P8124421964925378231

namespace A006527

/-- `n*xor(2, n²)/3` -/
def P8124421964925378231.Spec : Prop :=
  ∀ n, P8124421964925378231.a n = (A006527 n : ℚ)

end A006527

/-! ## A006527.P10057192633752531392

`n+2*∑[C(n, 2)]`
-/

namespace A006527.P10057192633752531392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006527.P10057192633752531392

namespace A006527

/-- `n+2*∑[C(n, 2)]` -/
def P10057192633752531392.Spec : Prop :=
  ∀ n, (P10057192633752531392.a n : ℤ) = A006527 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10057192633752531392.correct : P10057192633752531392.Spec := by
  sequence_tactic Tactics.keepers_merged [A006527] [A006527.P10057192633752531392.f1, A006527.P10057192633752531392.a, A006527.P9716304181650537426.a] []

end A006527

/-! ## A006527.P12107633353247428789

`∑[∑[comp[lcm(2, n)+3]]]`
-/

namespace A006527.P12107633353247428789
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n + 3

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006527.P12107633353247428789

namespace A006527

/-- `∑[∑[comp[lcm(2, n)+3]]]` -/
def P12107633353247428789.Spec : Prop :=
  ∀ n, (P12107633353247428789.a n : ℤ) = A006527 n

end A006527

/-! ## A006527.P15965923383481585923

`∑[∑[comp[or(1, n+2)]]]`
-/

namespace A006527.P15965923383481585923
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n + 2)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006527.P15965923383481585923

namespace A006527

/-- `∑[∑[comp[or(1, n+2)]]]` -/
def P15965923383481585923.Spec : Prop :=
  ∀ n, (P15965923383481585923.a n : ℤ) = A006527 n

end A006527

/-! ## A006527.P16183641567728998886

`∑[ceil(n/acot(n-1))]`
-/

namespace A006527.P16183641567728998886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / SequenceMachineLib.acot ((n : ℤ) - 1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006527.P16183641567728998886

namespace A006527

/-- `∑[ceil(n/acot(n-1))]` -/
def P16183641567728998886.Spec : Prop :=
  ∀ n, P16183641567728998886.a n = A006527 n

end A006527

/-! ## A006527.P7084274180162556269

`2*C(n+1, 3)+n`
-/

namespace A006527.P7084274180162556269
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (n + 1) 3 + n

end

end A006527.P7084274180162556269

namespace A006527

/-- `2*C(n+1, 3)+n` -/
def P7084274180162556269.Spec : Prop :=
  ∀ n, (P7084274180162556269.a n : ℤ) = A006527 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7084274180162556269.correct : P7084274180162556269.Spec := by
  sequence_tactic Tactics.keepers_merged [A006527] [A006527.P7084274180162556269.a, A006527.P9716304181650537426.a] []

end A006527

/-! ## A006527.P18276638145048639492

`∑[∑[∪[2*n, 2^n]]]`
-/

namespace A006527.P18276638145048639492
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f3 j = x) ∨ ∃ j, f4 j = x) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006527.P18276638145048639492

namespace A006527

/-- `∑[∑[∪[2*n, 2^n]]]` -/
def P18276638145048639492.Spec : Prop :=
  ∀ n, (P18276638145048639492.a n : ℤ) = A006527 n

end A006527

/-! ## A006527.P9870011461696560952

`∑[∑[comp[xor(1, 2*(n+1))]]]`
-/

namespace A006527.P9870011461696560952
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * (n + 1))

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006527.P9870011461696560952

namespace A006527

/-- `∑[∑[comp[xor(1, 2*(n+1))]]]` -/
def P9870011461696560952.Spec : Prop :=
  ∀ n, (P9870011461696560952.a n : ℤ) = A006527 n

end A006527

/-! ## A006527.P5291001099799191626

`∑[∑[comp[a(n-1)+2]]]` with `a(0)=3`
-/

namespace A006527.P5291001099799191626
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f3 =>
  f3 (n - 1) + 2

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006527.P5291001099799191626

namespace A006527

/-- `∑[∑[comp[a(n-1)+2]]]` -/
def P5291001099799191626.Spec : Prop :=
  ∀ n, (P5291001099799191626.a n : ℤ) = A006527 n

end A006527

/-! ## A006527.P13375740291310746359

`xor(-1, ∑[n-1-n²])`
-/

namespace A006527.P13375740291310746359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1 - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-1) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006527.P13375740291310746359

namespace A006527

/-- `xor(-1, ∑[n-1-n²])` -/
def P13375740291310746359.Spec : Prop :=
  ∀ n, P13375740291310746359.a n = A006527 n

end A006527

/-! ## A006527.P12069874082866609275

`∑[∑[comp[gcd(2, n)+n+1]]]`
-/

namespace A006527.P12069874082866609275
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n + (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006527.P12069874082866609275

namespace A006527

/-- `∑[∑[comp[gcd(2, n)+n+1]]]` -/
def P12069874082866609275.Spec : Prop :=
  ∀ n, (P12069874082866609275.a n : ℤ) = A006527 n

end A006527

/-!
# A006528: a(n) = (n^4 + n^2 + 2*n)/4.

The programs for A006528, the canonical program `A006528.P15588600356386765546` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006528 has offset 0).

The definition of A006528 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n^4+n²+2*n)/4` (program `A006528.P11208595863898043976`, by `A006528.P11208595863898043976.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006528.P11208595863898043976

`(n^4+n²+2*n)/4`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A006528.P11208595863898043976
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 4 + n ^ 2 + 2 * n : ℚ) / 4

end

end A006528.P11208595863898043976

namespace A006528

/-- `(n^4+n²+2*n)/4` -/
def P11208595863898043976.Spec : Prop :=
  ∀ n, P11208595863898043976.a n = (A006528 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11208595863898043976.correct : P11208595863898043976.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A006528, Nat.add_sub_cancel, A006528.P11208595863898043976.a, A006528.P15588600356386765546.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A006528, Nat.add_sub_cancel, A006528.P11208595863898043976.a, A006528.P15588600356386765546.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A006528

/-! ## A006528.P10159601539271437258

`ogf((x+x^2+4x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A006528.P10159601539271437258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 4] [1, -5, 10, -10, 5, -1] n

end

end A006528.P10159601539271437258

namespace A006528

/-- `ogf((x+x^2+4x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P10159601539271437258.Spec : Prop :=
  ∀ n, P10159601539271437258.a n = A006528 n

/-- Found by the tactic `generating_function`. -/
theorem P10159601539271437258.correct : P10159601539271437258.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006528, Nat.add_sub_cancel, A006528.P10159601539271437258.a, A006528.P15588600356386765546.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A006528

/-! ## A006528.P15588600356386765546

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=6, a(3)=24, a(4)=70`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006528

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P15588600356386765546.Spec : Prop :=
  ∀ n, P15588600356386765546.a n = A006528 n

theorem P15588600356386765546.correct : P15588600356386765546.Spec := by
  intro n
  simp only [A006528]

end A006528

/-! ## A006528.P2294574464377920162

`(1+C(n, 2))*∑[n]`
-/

namespace A006528.P2294574464377920162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + Nat.choose n 2) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006528.P2294574464377920162

namespace A006528

/-- `(1+C(n, 2))*∑[n]` -/
def P2294574464377920162.Spec : Prop :=
  ∀ n, (P2294574464377920162.a n : ℤ) = A006528 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2294574464377920162.correct : P2294574464377920162.Spec := by
  sequence_tactic Tactics.keepers_merged [A006528] [A006528.P2294574464377920162.f1, A006528.P2294574464377920162.a, A006528.P15588600356386765546.a] []

end A006528

/-! ## A006528.P9328128122713825924

`∑[n]+C(n², 2)/2`
-/

namespace A006528.P9328128122713825924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) + (Nat.choose (n ^ 2) 2 : ℚ) / 2

end

end A006528.P9328128122713825924

namespace A006528

/-- `∑[n]+C(n², 2)/2` -/
def P9328128122713825924.Spec : Prop :=
  ∀ n, P9328128122713825924.a n = (A006528 n : ℚ)

end A006528

/-! ## A006528.P6224686026230119644

`∑[n]²-∑[3*C(n, 2)]`
-/

namespace A006528.P6224686026230119644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A006528.P6224686026230119644

namespace A006528

/-- `∑[n]²-∑[3*C(n, 2)]` -/
def P6224686026230119644.Spec : Prop :=
  ∀ n, P6224686026230119644.a n = A006528 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6224686026230119644.correct : P6224686026230119644.Spec := by
  sequence_tactic Tactics.keepers_merged [A006528] [A006528.P6224686026230119644.f1, A006528.P6224686026230119644.f2, A006528.P6224686026230119644.a, A006528.P15588600356386765546.a] []

end A006528

/-! ## A006528.P1052232361079296795

`∑[∑[n]+lcm(n, (1-n)²)]`
-/

namespace A006528.P1052232361079296795
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + Int.lcm (n : ℤ) ((1 - (n : ℤ)) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006528.P1052232361079296795

namespace A006528

/-- `∑[∑[n]+lcm(n, (1-n)²)]` -/
def P1052232361079296795.Spec : Prop :=
  ∀ n, (P1052232361079296795.a n : ℤ) = A006528 n

end A006528

/-! ## A006528.P11605603634334395713

`∑[∑[∑[a(n-1)+6]]]` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A006528.P11605603634334395713
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3] fun n f3 =>
  f3 (n - 1) + 6

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006528.P11605603634334395713

namespace A006528

/-- `∑[∑[∑[a(n-1)+6]]]` -/
def P11605603634334395713.Spec : Prop :=
  ∀ n, (P11605603634334395713.a n : ℤ) = A006528 n

end A006528

/-! ## A006528.P13436732281669329061

`∑[∑[∑[ogf((x+x^2+4x^3)/(1-2x+x^2))]]]`
-/

namespace A006528.P13436732281669329061
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 4] [1, -2, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006528.P13436732281669329061

namespace A006528

/-- `∑[∑[∑[ogf((x+x^2+4x^3)/(1-2x+x^2))]]]` -/
def P13436732281669329061.Spec : Prop :=
  ∀ n, P13436732281669329061.a n = A006528 n

end A006528

/-! ## A006528.P15250662214338468371

`(2-∑[a(n-1)-1])*∑[n]` with `a(0)=1`
-/

namespace A006528.P15250662214338468371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - ∑ j ∈ Finset.range (n + 1), f1 j) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A006528.P15250662214338468371

namespace A006528

/-- `(2-∑[a(n-1)-1])*∑[n]` -/
def P15250662214338468371.Spec : Prop :=
  ∀ n, P15250662214338468371.a n = A006528 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15250662214338468371.correct : P15250662214338468371.Spec := by
  sequence_tactic Tactics.keepers_merged [A006528] [A006528.P15250662214338468371.f1, A006528.P15250662214338468371.f2, A006528.P15250662214338468371.a, A006528.P15588600356386765546.a] []

end A006528

/-! ## A006528.P5908658490263118826

`A006011(n)+∑[n]`
-/

namespace A006528.P5908658490263118826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006011 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A006528.P5908658490263118826

namespace A006528

/-- `A006011(n)+∑[n]` -/
def P5908658490263118826.Spec : Prop :=
  ∀ n, P5908658490263118826.a n = A006528 n

end A006528

/-! ## A006528.P16630218500359641617

`A071237(n)-∑[n]²`
-/

namespace A006528.P16630218500359641617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071237 n - (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ)

end

end A006528.P16630218500359641617

namespace A006528

/-- `A071237(n)-∑[n]²` -/
def P16630218500359641617.Spec : Prop :=
  ∀ n, P16630218500359641617.a n = A006528 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16630218500359641617.correct : P16630218500359641617.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006528] [A006528.P16630218500359641617.f1, A006528.P16630218500359641617.a, A006528.P15588600356386765546.a] [A071237, A071237.P17628112169901081038.a]

end A006528

/-! ## A006528.P4344090343554586268

`∑[n]²-A135503(n)`
-/

namespace A006528.P4344090343554586268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - A135503 n

end

end A006528.P4344090343554586268

namespace A006528

/-- `∑[n]²-A135503(n)` -/
def P4344090343554586268.Spec : Prop :=
  ∀ n, P4344090343554586268.a n = A006528 n

end A006528

/-! ## A006528.P10664978810143504214

`A006003(n)+C(n, 2)²`
-/

namespace A006528.P10664978810143504214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006003 n + (Nat.choose n 2 ^ 2 : ℤ)

end

end A006528.P10664978810143504214

namespace A006528

/-- `A006003(n)+C(n, 2)²` -/
def P10664978810143504214.Spec : Prop :=
  ∀ n, P10664978810143504214.a n = A006528 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10664978810143504214.correct : P10664978810143504214.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006528] [A006528.P10664978810143504214.a, A006528.P15588600356386765546.a] [A006003, A006003.P11212673743670392388.a]

end A006528

/-! ## A006528.P14883801068785645988

`A352405(n+1)-∑[n]`
-/

namespace A006528.P14883801068785645988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352405 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A006528.P14883801068785645988

namespace A006528

/-- `A352405(n+1)-∑[n]` -/
def P14883801068785645988.Spec : Prop :=
  ∀ n, P14883801068785645988.a n = A006528 n

end A006528

/-! ## A006528.P9142864386082695948

`∑[n]*A152947(n+1)`
-/

namespace A006528.P9142864386082695948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A152947 (n + 1)

end

end A006528.P9142864386082695948

namespace A006528

/-- `∑[n]*A152947(n+1)` -/
def P9142864386082695948.Spec : Prop :=
  ∀ n, P9142864386082695948.a n = A006528 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9142864386082695948.correct : P9142864386082695948.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006528] [A006528.P9142864386082695948.f1, A006528.P9142864386082695948.a, A006528.P15588600356386765546.a] [A152947, A152947.P16367813442806996368.a]

end A006528

/-! ## A006528.P406118803699273115

`∑[(A212133(n)+n)/2]`
-/

namespace A006528.P406118803699273115
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212133 n + (n : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006528.P406118803699273115

namespace A006528

/-- `∑[(A212133(n)+n)/2]` -/
def P406118803699273115.Spec : Prop :=
  ∀ n, P406118803699273115.a n = (A006528 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P406118803699273115.correct : P406118803699273115.Spec := by
  sequence_tactic Tactics.window7_closers_references [A006528] [A006528.P406118803699273115.f1, A006528.P406118803699273115.a, A006528.P15588600356386765546.a] [A212133, A212133.P14369258408973180320.a]

end A006528

/-! ## A006528.P1109672745498421157

`A001621(n)-n*∑[n]`
-/

namespace A006528.P1109672745498421157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001621 n - ((n * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ)

end

end A006528.P1109672745498421157

namespace A006528

/-- `A001621(n)-n*∑[n]` -/
def P1109672745498421157.Spec : Prop :=
  ∀ n, P1109672745498421157.a n = A006528 n

end A006528

/-! ## A006528.P7452241548183138014

`∑[A081441(n)-(1-n)²]`
-/

namespace A006528.P7452241548183138014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081441 n - (1 - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006528.P7452241548183138014

namespace A006528

/-- `∑[A081441(n)-(1-n)²]` -/
def P7452241548183138014.Spec : Prop :=
  ∀ n, P7452241548183138014.a n = A006528 n

end A006528

/-! ## A006528.P12686168535147890965

`∑[n+1]²-A100175(n+1)`
-/

namespace A006528.P12686168535147890965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - A100175 (n + 1)

end

end A006528.P12686168535147890965

namespace A006528

/-- `∑[n+1]²-A100175(n+1)` -/
def P12686168535147890965.Spec : Prop :=
  ∀ n, P12686168535147890965.a n = A006528 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12686168535147890965.correct : P12686168535147890965.Spec := by
  sequence_tactic Tactics.window7_closers_references [A006528] [A006528.P12686168535147890965.f1, A006528.P12686168535147890965.a, A006528.P15588600356386765546.a] [A100175, A100175.P7516576353575271630.a]

end A006528

/-!
# A006529: a(n) = (25*n^4-120*n^3+209*n^2-108*n)/6.

The programs for A006529, the canonical program `A006529.P8819128863113426911` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006529 has offset 0).

The definition of A006529 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(25*n^4-120*n^3+209*n²-108*n)/6` (program `A006529.P8019181300342137930`, by `A006529.P8019181300342137930.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006529.P12316239540846670205

`ogf((x+5x^2+17x^3+77x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A006529.P12316239540846670205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 5, 17, 77] [1, -5, 10, -10, 5, -1] n

end

end A006529.P12316239540846670205

namespace A006529

/-- `ogf((x+5x^2+17x^3+77x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P12316239540846670205.Spec : Prop :=
  ∀ n, P12316239540846670205.a n = A006529 n

/-- Found by the tactic `generating_function`. -/
theorem P12316239540846670205.correct : P12316239540846670205.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006529, Nat.add_sub_cancel, A006529.P12316239540846670205.a, A006529.P8819128863113426911.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A006529

/-! ## A006529.P8019181300342137930

`(25*n^4-120*n^3+209*n²-108*n)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A006529.P8019181300342137930
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((25 * n ^ 4 : ℤ) - (120 * n ^ 3 : ℤ) + (209 * n ^ 2 : ℤ) - (108 * n : ℤ) : ℚ) / 6

end

end A006529.P8019181300342137930

namespace A006529

/-- `(25*n^4-120*n^3+209*n²-108*n)/6` -/
def P8019181300342137930.Spec : Prop :=
  ∀ n, P8019181300342137930.a n = (A006529 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8019181300342137930.correct : P8019181300342137930.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A006529, Nat.add_sub_cancel, A006529.P8019181300342137930.a, A006529.P8819128863113426911.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A006529, Nat.add_sub_cancel, A006529.P8019181300342137930.a, A006529.P8819128863113426911.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A006529

/-! ## A006529.P8819128863113426911

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=10, a(3)=57, a(4)=272`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006529

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P8819128863113426911.Spec : Prop :=
  ∀ n, P8819128863113426911.a n = A006529 n

theorem P8819128863113426911.correct : P8819128863113426911.Spec := by
  intro n
  simp only [A006529]

end A006529

/-!
# A006530: Gpf(n): greatest prime dividing n, for n >= 2; a(1)=1.

The programs for A006530, the canonical program `A006530.P7497384957521200611` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006530 has offset 1).

The definition of A006530 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A006530.anchor (n : ℕ) (hn : 1 ≤ n) : A006530 n = ((n.primeFactors.sup id ⊔ 1 : ℕ) : ℤ)` in `Proof.A006.A006530`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006530.P1672070627513556543

`(n+1)/A052126(n+1)`
-/

namespace A006530.P1672070627513556543
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A052126 (n + 1) : ℚ)

end

end A006530.P1672070627513556543

namespace A006530

/-- `(n+1)/A052126(n+1)` -/
def P1672070627513556543.Spec : Prop :=
  ∀ n, P1672070627513556543.a n = (A006530 (n + 1) : ℚ)

end A006530

/-! ## A006530.P10806016737165920137

`A002034(∏{p}[1+n, #])`
-/

namespace A006530.P10806016737165920137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A006530.P10806016737165920137

namespace A006530

/-- `A002034(∏{p}[1+n, #])` -/
def P10806016737165920137.Spec : Prop :=
  ∀ n, P10806016737165920137.a n = A006530 (n + 1)

end A006530

/-! ## A006530.P10815017482337415599

`A025492(∏{p}[1+n, #])`
-/

namespace A006530.P10815017482337415599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025492 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A006530.P10815017482337415599

namespace A006530

/-- `A025492(∏{p}[1+n, #])` -/
def P10815017482337415599.Spec : Prop :=
  ∀ n, P10815017482337415599.a n = A006530 (n + 1)

end A006530

/-! ## A006530.P9173245224897470367

`A034699(∏{p}[1+n, #])`
-/

namespace A006530.P9173245224897470367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A006530.P9173245224897470367

namespace A006530

/-- `A034699(∏{p}[1+n, #])` -/
def P9173245224897470367.Spec : Prop :=
  ∀ n, P9173245224897470367.a n = A006530 (n + 1)

end A006530

/-! ## A006530.P5036249820983162358

`A053585(∏{p}[n+1, #])`
-/

namespace A006530.P5036249820983162358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053585 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A006530.P5036249820983162358

namespace A006530

/-- `A053585(∏{p}[n+1, #])` -/
def P5036249820983162358.Spec : Prop :=
  ∀ n, P5036249820983162358.a n = A006530 (n + 1)

end A006530

/-! ## A006530.P439063565750405063

`A088387(∏{p}[n+1, #])`
-/

namespace A006530.P439063565750405063
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088387 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A006530.P439063565750405063

namespace A006530

/-- `A088387(∏{p}[n+1, #])` -/
def P439063565750405063.Spec : Prop :=
  ∀ n, P439063565750405063.a n = A006530 (n + 1)

end A006530

/-! ## A006530.P13940300934593175720

`A217434(∏{p}[n+1, #])`
-/

namespace A006530.P13940300934593175720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217434 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A006530.P13940300934593175720

namespace A006530

/-- `A217434(∏{p}[n+1, #])` -/
def P13940300934593175720.Spec : Prop :=
  ∀ n, P13940300934593175720.a n = A006530 (n + 1)

end A006530

/-! ## A006530.P3785260814491634389

`A223491(∏{p}[n+1, #])`
-/

namespace A006530.P3785260814491634389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223491 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A006530.P3785260814491634389

namespace A006530

/-- `A223491(∏{p}[n+1, #])` -/
def P3785260814491634389.Spec : Prop :=
  ∀ n, P3785260814491634389.a n = A006530 (n + 1)

end A006530

/-! ## A006530.P14211923815897695953

`A284695(∏{p}[n+1, #])`
-/

namespace A006530.P14211923815897695953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284695 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A006530.P14211923815897695953

namespace A006530

/-- `A284695(∏{p}[n+1, #])` -/
def P14211923815897695953.Spec : Prop :=
  ∀ n, P14211923815897695953.a n = A006530 (n + 1)

end A006530

/-! ## A006530.P6914732257210488466

`A300518(∏{p}[n+1, #])`
-/

namespace A006530.P6914732257210488466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300518 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A006530.P6914732257210488466

namespace A006530

/-- `A300518(∏{p}[n+1, #])` -/
def P6914732257210488466.Spec : Prop :=
  ∀ n, P6914732257210488466.a n = A006530 (n + 1)

end A006530

/-! ## A006530.P5558166851708781949

`A304180(∏{p}[n+1, #])`
-/

namespace A006530.P5558166851708781949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304180 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A006530.P5558166851708781949

namespace A006530

/-- `A304180(∏{p}[n+1, #])` -/
def P5558166851708781949.Spec : Prop :=
  ∀ n, P5558166851708781949.a n = A006530 (n + 1)

end A006530

/-! ## A006530.P18183301821298778797

`A323129(∏{p}[n+1, #])`
-/

namespace A006530.P18183301821298778797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323129 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A006530.P18183301821298778797

namespace A006530

/-- `A323129(∏{p}[n+1, #])` -/
def P18183301821298778797.Spec : Prop :=
  ∀ n, P18183301821298778797.a n = A006530 (n + 1)

end A006530

/-! ## A006530.P7840359022930742759

`A338668(∏{p}[n+1, #])`
-/

namespace A006530.P7840359022930742759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338668 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A006530.P7840359022930742759

namespace A006530

/-- `A338668(∏{p}[n+1, #])` -/
def P7840359022930742759.Spec : Prop :=
  ∀ n, P7840359022930742759.a n = A006530 (n + 1)

end A006530

/-! ## A006530.P8381703920492978317

`A345941(∏{p}[n+1, #])`
-/

namespace A006530.P8381703920492978317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345941 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A006530.P8381703920492978317

namespace A006530

/-- `A345941(∏{p}[n+1, #])` -/
def P8381703920492978317.Spec : Prop :=
  ∀ n, P8381703920492978317.a n = A006530 (n + 1)

end A006530

/-! ## A006530.P13372528560459906635

`A070229(n+1)-(n+1)`
-/

namespace A006530.P13372528560459906635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070229 (n + 1) - (n + 1 : ℤ)

end

end A006530.P13372528560459906635

namespace A006530

/-- `A070229(n+1)-(n+1)` -/
def P13372528560459906635.Spec : Prop :=
  ∀ n, P13372528560459906635.a n = A006530 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13372528560459906635.correct : P13372528560459906635.Spec := by
  intro n
  simp only [A006530, Nat.add_sub_cancel, A006530.P13372528560459906635.a, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A070229, A070229.P11682460205273147938.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A006530

/-! ## A006530.P10214954723483157600

`A253560(n+1)/(n+1)`
-/

namespace A006530.P10214954723483157600
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253560 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A006530.P10214954723483157600

namespace A006530

/-- `A253560(n+1)/(n+1)` -/
def P10214954723483157600.Spec : Prop :=
  ∀ n, P10214954723483157600.a n = (A006530 (n + 1) : ℚ)

end A006530

/-! ## A006530.P12867157355800406043

`gcd(n+1, A083717(n+1))`
-/

namespace A006530.P12867157355800406043
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A083717 (n + 1))

end

end A006530.P12867157355800406043

namespace A006530

/-- `gcd(n+1, A083717(n+1))` -/
def P12867157355800406043.Spec : Prop :=
  ∀ n, (P12867157355800406043.a n : ℤ) = A006530 (n + 1)

end A006530

/-! ## A006530.P10568940313759004230

`min(A111089(n+1), n+1)`
-/

namespace A006530.P10568940313759004230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A111089 (n + 1)) (n + 1 : ℤ)

end

end A006530.P10568940313759004230

namespace A006530

/-- `min(A111089(n+1), n+1)` -/
def P10568940313759004230.Spec : Prop :=
  ∀ n, P10568940313759004230.a n = A006530 (n + 1)

end A006530

/-! ## A006530.P1675747226733494294

`A070221(n)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A006530.P1675747226733494294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A070221 n + a (n - 1)

end

end A006530.P1675747226733494294

namespace A006530

/-- `A070221(n)+a(n-1)` -/
def P1675747226733494294.Spec : Prop :=
  ∀ n, P1675747226733494294.a n = A006530 (n + 1)

end A006530

/-! ## A006530.P9195382951259215892

`(n+1)²/A342768(n+1)`
-/

namespace A006530.P9195382951259215892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / (A342768 (n + 1) : ℚ)

end

end A006530.P9195382951259215892

namespace A006530

/-- `(n+1)²/A342768(n+1)` -/
def P9195382951259215892.Spec : Prop :=
  ∀ n, P9195382951259215892.a n = (A006530 (n + 1) : ℚ)

end A006530

/-! ## A006530.P7497384957521200611

`max(A020639(n+1), a(floor((n+1)/A020639(n+1))-1))` with `a(0)=1`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A006530

/-- `max(A020639(n+1), a(floor((n+1)/A020639(n+1))-1))` -/
def P7497384957521200611.Spec : Prop :=
  ∀ n, P7497384957521200611.a n = A006530 (n + 1)

theorem P7497384957521200611.correct : P7497384957521200611.Spec := by
  intro n
  simp only [A006530, Nat.add_sub_cancel]

end A006530

/-!
# A006531: Number of semiorders on n labeled elements.

The programs for A006531, there is no canonical definition to state claims against.
-/

/-! ## A006531.P17714666852819701786

`A004709(A060419(n!))`
-/

namespace A006531.P17714666852819701786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (A060419 (Nat.factorial n)).toNat

end

end A006531.P17714666852819701786

/-! ## A006531.P6659228525341539542

`A056911(A392703(∑[n]))`
-/

namespace A006531.P6659228525341539542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056911 (A392703 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A006531.P6659228525341539542

/-!
# A006532: Numbers whose sum of divisors is a square.

The programs for A006532, the canonical program `A006532.P9061832762431259574` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006532 has offset 1).

The definition of A006532 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 564 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A006532.P9061832762431259574

`lt[A007913(A000203(n+1)), 2]+1`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A006532

/-- `lt[A007913(A000203(n+1)), 2]+1` -/
def P9061832762431259574.Spec : Prop :=
  ∀ n, (P9061832762431259574.a n : ℤ) = A006532 (n + 1)

theorem P9061832762431259574.correct : P9061832762431259574.Spec := by
  intro n
  simp only [A006532, Nat.add_sub_cancel]

end A006532

/-! ## A006532.P4028082044914351315

`∩[A234638(n+1), A358767(n+1)]`
-/

namespace A006532.P4028082044914351315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234638 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358767 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006532.P4028082044914351315

namespace A006532

/-- `∩[A234638(n+1), A358767(n+1)]` -/
def P4028082044914351315.Spec : Prop :=
  ∀ n, (P4028082044914351315.a n : ℤ) = A006532 (n + 1)

end A006532

/-! ## A006532.P16018209592923239190

`eq[1, A355928(n+1)]+1`
-/

namespace A006532.P16018209592923239190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355928 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A006532.P16018209592923239190

namespace A006532

/-- `eq[1, A355928(n+1)]+1` -/
def P16018209592923239190.Spec : Prop :=
  ∀ n, (P16018209592923239190.a n : ℤ) = A006532 (n + 1)

end A006532

/-! ## A006532.P14261175112427679718

`lt[A326040(n+1), 1]+1`
-/

namespace A006532.P14261175112427679718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326040 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A006532.P14261175112427679718

namespace A006532

/-- `lt[A326040(n+1), 1]+1` -/
def P14261175112427679718.Spec : Prop :=
  ∀ n, (P14261175112427679718.a n : ℤ) = A006532 (n + 1)

end A006532

/-! ## A006532.P7158818569419229734

`filter[A363967(n+1), A355928(#)]`
-/

namespace A006532.P7158818569419229734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363967 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355928 (f1 j).toNat = 1) n)

end

end A006532.P7158818569419229734

namespace A006532

/-- `filter[A363967(n+1), A355928(#)]` -/
def P7158818569419229734.Spec : Prop :=
  ∀ n, P7158818569419229734.a n = A006532 (n + 1)

end A006532

/-! ## A006532.P1357297446016509688

`eq[0, A001221(A326040(n+1)+1)]+1`
-/

namespace A006532.P1357297446016509688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A326040 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A006532.P1357297446016509688

namespace A006532

/-- `eq[0, A001221(A326040(n+1)+1)]+1` -/
def P1357297446016509688.Spec : Prop :=
  ∀ n, (P1357297446016509688.a n : ℤ) = A006532 (n + 1)

end A006532

/-! ## A006532.P4283295708755441568

`record[A000027(n+1)-A326040(n+1)²]`
-/

namespace A006532.P4283295708755441568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) - A326040 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006532.P4283295708755441568

namespace A006532

/-- `record[A000027(n+1)-A326040(n+1)²]` -/
def P4283295708755441568.Spec : Prop :=
  ∀ n, P4283295708755441568.a n = A006532 (n + 1)

end A006532

/-! ## A006532.P11505448812533354959

`record[A326045(n+1)/(A326045(n+1)+n)]`
-/

namespace A006532.P11505448812533354959
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326045 (n + 1) : ℚ) / (A326045 (n + 1) + (n : ℤ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006532.P11505448812533354959

namespace A006532

/-- `record[A326045(n+1)/(A326045(n+1)+n)]` -/
def P11505448812533354959.Spec : Prop :=
  ∀ n, P11505448812533354959.a n = (A006532 (n + 1) : ℚ)

end A006532

/-! ## A006532.P5063026253500972903

`eq[1, A003285(A000203(n+1)+1)]+1`
-/

namespace A006532.P5063026253500972903
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (A000203 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A006532.P5063026253500972903

namespace A006532

/-- `eq[1, A003285(A000203(n+1)+1)]+1` -/
def P5063026253500972903.Spec : Prop :=
  ∀ n, (P5063026253500972903.a n : ℤ) = A006532 (n + 1)

end A006532

/-! ## A006532.P12956505607393653727

`record[(n+1)*A010052(A000203(n+2))+1]`
-/

namespace A006532.P12956505607393653727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A010052 (A000203 (n + 2)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006532.P12956505607393653727

namespace A006532

/-- `record[(n+1)*A010052(A000203(n+2))+1]` -/
def P12956505607393653727.Spec : Prop :=
  ∀ n, P12956505607393653727.a n = A006532 (n + 1)

end A006532

/-!
# A006533: Place n equally-spaced points around a circle and join every pair of points by a chord; this divides the circle into a(n) regions.

The programs for A006533, there is no canonical definition to state claims against.
-/

/-! ## A006533.P9125243007099810614

`A007678(n+1)+n+1`
-/

namespace A006533.P9125243007099810614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007678 (n + 1) + (n + 1 : ℤ)

end

end A006533.P9125243007099810614

/-! ## A006533.P13764874264259923055

`1+A007678(1+n)+n`
-/

namespace A006533.P13764874264259923055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (A007678 (1 + n) + (n : ℤ))

end

end A006533.P13764874264259923055

/-! ## A006533.P5987781469459638381

`A135565(n+1)+1-A006561(n+1)`
-/

namespace A006533.P5987781469459638381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135565 (n + 1) + (1 - A006561 (n + 1))

end

end A006533.P5987781469459638381

/-! ## A006533.P16243660943312259259

`A135565(n+1)-A007569(n+1)+n+2`
-/

namespace A006533.P16243660943312259259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135565 (n + 1) - A007569 (n + 1) + (n + 2 : ℤ)

end

end A006533.P16243660943312259259

/-! ## A006533.P6465007079981075343

`A135565(n+1)+A024000(A006561(n+1))`
-/

namespace A006533.P6465007079981075343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135565 (n + 1) + A024000 (A006561 (n + 1)).toNat

end

end A006533.P6465007079981075343

/-!
# A006534: Number of one-sided triangular polyominoes (n-iamonds) with n cells; turning over not allowed, holes are allowed.

The programs for A006534, there is no canonical definition to state claims against.
-/

/-! ## A006534.P16203884182879279271

`A030224(1+n)+A000577(n+1)`
-/

namespace A006534.P16203884182879279271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030224 (1 + n) + A000577 (n + 1)

end

end A006534.P16203884182879279271

/-! ## A006534.P17361652398423485729

`A030223(1+n)+2*A030224(n+1)`
-/

namespace A006534.P17361652398423485729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030223 (1 + n) + 2 * A030224 (n + 1)

end

end A006534.P17361652398423485729

/-! ## A006534.P6084034537627859264

`2*A000577(n+1)-A030223(n+1)`
-/

namespace A006534.P6084034537627859264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000577 (n + 1) - A030223 (n + 1)

end

end A006534.P6084034537627859264

/-! ## A006534.P2219011882584933532

`A030224(n+1)+A030224(n+1)+A030223(n+1)`
-/

namespace A006534.P2219011882584933532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030224 (n + 1) + A030224 (n + 1) + A030223 (n + 1)

end

end A006534.P2219011882584933532

/-!
# A006535: Number of one-sided hexagonal polyominoes with n cells.

The programs for A006535, there is no canonical definition to state claims against.
-/

/-! ## A006535.P1758012602847402102

`2*A000228(n+1)-A030225(n+1)`
-/

namespace A006535.P1758012602847402102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000228 (n + 1) - A030225 (n + 1)

end

end A006535.P1758012602847402102

/-! ## A006535.P14147286570333793205

`A030226(n+1)+A000228(n+1)`
-/

namespace A006535.P14147286570333793205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030226 (n + 1) + A000228 (n + 1)

end

end A006535.P14147286570333793205

/-! ## A006535.P8025107351669381233

`A030225(n+1)+2*A030226(n+1)`
-/

namespace A006535.P8025107351669381233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030225 (n + 1) + 2 * A030226 (n + 1)

end

end A006535.P8025107351669381233

/-! ## A006535.P17091456635819107027

`A018190(n+1)+A038144(n+1)+A030226(n+1)`
-/

namespace A006535.P17091456635819107027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018190 (n + 1) + (A038144 (n + 1) + A030226 (n + 1))

end

end A006535.P17091456635819107027

/-! ## A006535.P9699382703257664996

`A030226(n+1)+A137193(n+1)+A038142(n+1)`
-/

namespace A006535.P9699382703257664996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030226 (n + 1) + (A137193 (n + 1) + A038142 (n + 1))

end

end A006535.P9699382703257664996

/-!
# A006537: Worst cases for Pierce expansions (numerators).

The programs for A006537, there is no canonical definition to state claims against.
-/

/-! ## A006537.P6431124982229379388

`∑[A057217(A300439(n+1)²)]`
-/

namespace A006537.P6431124982229379388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057217 (A300439 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006537.P6431124982229379388

/-! ## A006537.P7184226078347218553

`∪[A152605(n+1), A354839(A060669(n+1))]`
-/

namespace A006537.P7184226078347218553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152605 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354839 (A060669 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A006537.P7184226078347218553

/-! ## A006537.P390482148340102144

`eq[A290262(n+1), A345141(A000005(2*(n+1)))]`
-/

namespace A006537.P390482148340102144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290262 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345141 (A000005 (2 * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A006537.P390482148340102144

/-!
# A006538: Worst cases for Pierce expansions (denominators).

The programs for A006538, there is no canonical definition to state claims against.
-/

/-! ## A006538.P3771782873069781481

`fp[A268058(n+1)]+1`
-/

namespace A006538.P3771782873069781481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268058 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A006538.P3771782873069781481

/-!
# A006540: Denominators of worst case for Engel expansion.

The programs for A006540, there is no canonical definition to state claims against.
-/

/-! ## A006540.P12918549037086047549

`A094802(A295362(n))`
-/

namespace A006540.P12918549037086047549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094802 (A295362 n).toNat

end

end A006540.P12918549037086047549

/-! ## A006540.P1344724974666189274

`or(A026741(n), A325611(A052955(n)))`
-/

namespace A006540.P1344724974666189274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A026741 n) (A325611 (A052955 n).toNat)

end

end A006540.P1344724974666189274

/-! ## A006540.P16217382456796122787

`A265783(n+3)%record[A359294(n+2)]`
-/

namespace A006540.P16217382456796122787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359294 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A265783 (n + 3)) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A006540.P16217382456796122787

/-! ## A006540.P16224419222760669019

`A006530(A385653(7+a(n-1)*∑[n]))` with `a(0)=1`
-/

namespace A006540.P16224419222760669019
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006530 (A385653 (7 + a (n - 1) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat).toNat

end

end A006540.P16224419222760669019

/-!
# A006541: Number of dissimilarity relations on an n-set.

The programs for A006541, the canonical program `A006541.P2342259313587018791` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006541 has offset 1).

The definition of A006541 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A006541.P2342259313587018791

`A000670((n+1)*n/2)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A006541

/-- `A000670((n+1)*n/2)` -/
def P2342259313587018791.Spec : Prop :=
  ∀ n, P2342259313587018791.a n = A006541 (n + 1)

theorem P2342259313587018791.correct : P2342259313587018791.Spec := by
  intro n
  simp only [A006541, Nat.add_sub_cancel]

end A006541

/-! ## A006541.P6584937124671375003

`A052875(∑[n])+1`
-/

namespace A006541.P6584937124671375003
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052875 (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A006541.P6584937124671375003

namespace A006541

/-- `A052875(∑[n])+1` -/
def P6584937124671375003.Spec : Prop :=
  ∀ n, P6584937124671375003.a n = A006541 (n + 1)

end A006541

/-! ## A006541.P3109424038714355826

`A076726(∑[n])/2`
-/

namespace A006541.P3109424038714355826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076726 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 2

end

end A006541.P3109424038714355826

namespace A006541

/-- `A076726(∑[n])/2` -/
def P3109424038714355826.Spec : Prop :=
  ∀ n, P3109424038714355826.a n = (A006541 (n + 1) : ℚ)

end A006541

/-! ## A006541.P624971247539813663

`A000670(C(n+1, 2))`
-/

namespace A006541.P624971247539813663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000670 (Nat.choose (n + 1) 2)

end

end A006541.P624971247539813663

namespace A006541

/-- `A000670(C(n+1, 2))` -/
def P624971247539813663.Spec : Prop :=
  ∀ n, P624971247539813663.a n = A006541 (n + 1)

end A006541

/-! ## A006541.P9768290232181272388

`A073146(A002817(n))`
-/

namespace A006541.P9768290232181272388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073146 (A002817 n).toNat

end

end A006541.P9768290232181272388

namespace A006541

/-- `A073146(A002817(n))` -/
def P9768290232181272388.Spec : Prop :=
  ∀ n, P9768290232181272388.a n = A006541 (n + 1)

end A006541

/-!
# A006542: a(n) = binomial(n,3)*binomial(n-1,3)/4.

The programs for A006542, the canonical program `A006542.P5900216254948083579` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006542 has offset 4).

The definition of A006542 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A006542.P5900216254948083579

`∑[∑[∑[∑[1+∑[5*n]]]]]`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006542

/-- `∑[∑[∑[∑[1+∑[5*n]]]]]` -/
def P5900216254948083579.Spec : Prop :=
  ∀ n, (P5900216254948083579.a n : ℤ) = A006542 (n + 4)

theorem P5900216254948083579.correct : P5900216254948083579.Spec := by
  intro n
  simp only [A006542, Nat.add_sub_cancel]

end A006542

/-! ## A006542.P12858208603315601753

`C(n+4, 3)*C(n+3, 3)/4`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A006542.P12858208603315601753
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 4) 3 * Nat.choose (n + 3) 3 : ℚ) / 4

end

end A006542.P12858208603315601753

namespace A006542

/-- `C(n+4, 3)*C(n+3, 3)/4` -/
def P12858208603315601753.Spec : Prop :=
  ∀ n, P12858208603315601753.a n = (A006542 (n + 4) : ℚ)

end A006542

/-! ## A006542.P7431377308389341369

`ogf((1+3x+x^2)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A006542.P7431377308389341369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 1] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A006542.P7431377308389341369

namespace A006542

/-- `ogf((1+3x+x^2)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P7431377308389341369.Spec : Prop :=
  ∀ n, P7431377308389341369.a n = A006542 (n + 4)

end A006542

/-! ## A006542.P11106642922242265307

`C(n+3, 3)²-C(n+3, 2)*C(n+3, 4)`
-/

namespace A006542.P11106642922242265307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 3) 3 ^ 2 : ℤ) - (Nat.choose (n + 3) 2 * Nat.choose (n + 3) 4 : ℤ)

end

end A006542.P11106642922242265307

namespace A006542

/-- `C(n+3, 3)²-C(n+3, 2)*C(n+3, 4)` -/
def P11106642922242265307.Spec : Prop :=
  ∀ n, P11106642922242265307.a n = A006542 (n + 4)

end A006542

/-! ## A006542.P17195156444571425517

`C(n+4, 6)+3*C(n+5, 6)+C(n+6, 6)`
-/

namespace A006542.P17195156444571425517
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 4) 6 + 3 * Nat.choose (n + 5) 6 + Nat.choose (n + 6) 6

end

end A006542.P17195156444571425517

namespace A006542

/-- `C(n+4, 6)+3*C(n+5, 6)+C(n+6, 6)` -/
def P17195156444571425517.Spec : Prop :=
  ∀ n, (P17195156444571425517.a n : ℤ) = A006542 (n + 4)

end A006542

/-! ## A006542.P15240852621099832058

`A000332(n+4)+5*A000579(n+5)`
-/

namespace A006542.P15240852621099832058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (n + 4) + 5 * A000579 (n + 5)

end

end A006542.P15240852621099832058

namespace A006542

/-- `A000332(n+4)+5*A000579(n+5)` -/
def P15240852621099832058.Spec : Prop :=
  ∀ n, P15240852621099832058.a n = A006542 (n + 4)

end A006542

/-! ## A006542.P4534225683805183243

`A000292(A000217(n+3))-A000217(A000292(n+3))`
-/

namespace A006542.P4534225683805183243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (A000217 (n + 3)).toNat - A000217 (A000292 (n + 3)).toNat

end

end A006542.P4534225683805183243

namespace A006542

/-- `A000292(A000217(n+3))-A000217(A000292(n+3))` -/
def P4534225683805183243.Spec : Prop :=
  ∀ n, P4534225683805183243.a n = A006542 (n + 4)

end A006542

/-! ## A006542.P17634470749375730093

`∑[∑[∑[∑[∑[a(n-1)+5]]]]]` with `a(0)=1, a(1)=5`
-/

namespace A006542.P17634470749375730093
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f5 =>
  f5 (n - 1) + 5

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006542.P17634470749375730093

namespace A006542

/-- `∑[∑[∑[∑[∑[a(n-1)+5]]]]]` -/
def P17634470749375730093.Spec : Prop :=
  ∀ n, (P17634470749375730093.a n : ℤ) = A006542 (n + 4)

end A006542

/-! ## A006542.P18227269535852595561

`((n+3)²+n+3)*a(n-1)/n/(n+1)` with `a(0)=1`
-/

namespace A006542.P18227269535852595561
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  ((n + 3) ^ 2 + (n + 3) : ℚ) * (a (n - 1) / (n : ℚ)) / (n + 1 : ℚ)

end

end A006542.P18227269535852595561

namespace A006542

/-- `((n+3)²+n+3)*a(n-1)/n/(n+1)` -/
def P18227269535852595561.Spec : Prop :=
  ∀ n, P18227269535852595561.a n = (A006542 (n + 4) : ℚ)

end A006542

/-! ## A006542.P11876253118216801872

`A108647(n)/(n+1)`
-/

namespace A006542.P11876253118216801872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108647 n : ℚ) / (n + 1 : ℚ)

end

end A006542.P11876253118216801872

namespace A006542

/-- `A108647(n)/(n+1)` -/
def P11876253118216801872.Spec : Prop :=
  ∀ n, P11876253118216801872.a n = (A006542 (n + 4) : ℚ)

end A006542

/-! ## A006542.P16910411291806350513

`A244864(n)+a(n-2)` with `a(0)=1, a(1)=10`
-/

namespace A006542.P16910411291806350513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  A244864 n + a (n - 2)

end

end A006542.P16910411291806350513

namespace A006542

/-- `A244864(n)+a(n-2)` -/
def P16910411291806350513.Spec : Prop :=
  ∀ n, P16910411291806350513.a n = A006542 (n + 4)

end A006542

/-! ## A006542.P12480789613239236148

`(n+2)/6*A006411(n+1)`
-/

namespace A006542.P12480789613239236148
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / 6 * (A006411 (n + 1) : ℚ)

end

end A006542.P12480789613239236148

namespace A006542

/-- `(n+2)/6*A006411(n+1)` -/
def P12480789613239236148.Spec : Prop :=
  ∀ n, P12480789613239236148.a n = (A006542 (n + 4) : ℚ)

end A006542

/-! ## A006542.P17393286367845458259

`A093567(n+2)+∑[n+1]²`
-/

namespace A006542.P17393286367845458259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093567 (n + 2) + (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ)

end

end A006542.P17393286367845458259

namespace A006542

/-- `A093567(n+2)+∑[n+1]²` -/
def P17393286367845458259.Spec : Prop :=
  ∀ n, P17393286367845458259.a n = A006542 (n + 4)

end A006542

/-! ## A006542.P6416099564816206734

`A034264(n)+A034263(n)`
-/

namespace A006542.P6416099564816206734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034264 n + A034263 n

end

end A006542.P6416099564816206734

namespace A006542

/-- `A034264(n)+A034263(n)` -/
def P6416099564816206734.Spec : Prop :=
  ∀ n, P6416099564816206734.a n = A006542 (n + 4)

end A006542

/-! ## A006542.P16846269992496232507

`A291288(n)+A174002(n)`
-/

namespace A006542.P16846269992496232507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291288 n + A174002 n

end

end A006542.P16846269992496232507

namespace A006542

/-- `A291288(n)+A174002(n)` -/
def P16846269992496232507.Spec : Prop :=
  ∀ n, P16846269992496232507.a n = A006542 (n + 4)

end A006542

/-! ## A006542.P2409940497107352595

`A198833(n+1)-A054563(n)`
-/

namespace A006542.P2409940497107352595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198833 (n + 1) - A054563 n

end

end A006542.P2409940497107352595

namespace A006542

/-- `A198833(n+1)-A054563(n)` -/
def P2409940497107352595.Spec : Prop :=
  ∀ n, P2409940497107352595.a n = A006542 (n + 4)

end A006542

/-! ## A006542.P5174556683818813461

`A027626(n)*A067047(n+1)`
-/

namespace A006542.P5174556683818813461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027626 n * A067047 (n + 1)

end

end A006542.P5174556683818813461

namespace A006542

/-- `A027626(n)*A067047(n+1)` -/
def P5174556683818813461.Spec : Prop :=
  ∀ n, P5174556683818813461.a n = A006542 (n + 4)

end A006542

/-! ## A006542.P10497902485852899155

`A291288(n+1)-A000292(n+2)`
-/

namespace A006542.P10497902485852899155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291288 (n + 1) - A000292 (n + 2)

end

end A006542.P10497902485852899155

namespace A006542

/-- `A291288(n+1)-A000292(n+2)` -/
def P10497902485852899155.Spec : Prop :=
  ∀ n, P10497902485852899155.a n = A006542 (n + 4)

end A006542

/-! ## A006542.P1756965463651048581

`A108647(n+1)-(A108648(n+1)+A108647(n))`
-/

namespace A006542.P1756965463651048581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108647 (n + 1) - (A108648 (n + 1) + A108647 n)

end

end A006542.P1756965463651048581

namespace A006542

/-- `A108647(n+1)-(A108648(n+1)+A108647(n))` -/
def P1756965463651048581.Spec : Prop :=
  ∀ n, P1756965463651048581.a n = A006542 (n + 4)

end A006542

/-! ## A006542.P12853351321588453056

`A001249(n+1)-A001297(n+2)`
-/

namespace A006542.P12853351321588453056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001249 (n + 1) - A001297 (n + 2)

end

end A006542.P12853351321588453056

namespace A006542

/-- `A001249(n+1)-A001297(n+2)` -/
def P12853351321588453056.Spec : Prop :=
  ∀ n, P12853351321588453056.a n = A006542 (n + 4)

end A006542

/-!
# A006543: Maximal iterated binomial coefficients.

The programs for A006543, there is no canonical definition to state claims against.
-/

/-! ## A006543.P16404554972498664231

`A018412(A056239(n+1)+A039822(n))`
-/

namespace A006543.P16404554972498664231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018412 (A056239 (n + 1) + A039822 n).toNat

end

end A006543.P16404554972498664231

/-! ## A006543.P15620418821887337563

`record[C(val(n+1, 2)+1, A106602(n))]`
-/

namespace A006543.P15620418821887337563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.valuation (n + 1) 2 + 1) (A106602 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006543.P15620418821887337563

/-! ## A006543.P7683461683452987824

`record[A181386(a(n-1)+2*(n+1))]` with `a(0)=1, a(1)=0`
-/

namespace A006543.P7683461683452987824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  A181386 (f1 (n - 1) + (2 * (n + 1) : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006543.P7683461683452987824

/-! ## A006543.P8657263591761733586

`A290144(A078931(n+1))`
-/

namespace A006543.P8657263591761733586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290144 (A078931 (n + 1)).toNat

end

end A006543.P8657263591761733586

/-! ## A006543.P13742402554148902651

`eq[A258579(n), A353640(n)]`
-/

namespace A006543.P13742402554148902651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258579 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353640 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A006543.P13742402554148902651

/-!
# A006544: Number of stable forests with n nodes.

The programs for A006544, there is no canonical definition to state claims against.
-/

/-! ## A006544.P4895073871013647968

`ceil(root(A066951(n+1), ϕ))`
-/

namespace A006544.P4895073871013647968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A066951 (n + 1) : ℝ) ^ (1 / Real.goldenRatio)⌉

end

end A006544.P4895073871013647968

/-! ## A006544.P625398497861868555

`A003056(A005001(n))+A002865(n)`
-/

namespace A006544.P625398497861868555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A005001 n).toNat + A002865 n

end

end A006544.P625398497861868555

/-! ## A006544.P3763863751098174253

`A261104(A320807(n)+A000045(n))`
-/

namespace A006544.P3763863751098174253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261104 (A320807 n + A000045 n).toNat

end

end A006544.P3763863751098174253

/-! ## A006544.P2316116156345724665

`A003059(A148405(n))`
-/

namespace A006544.P2316116156345724665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003059 (A148405 n).toNat

end

end A006544.P2316116156345724665

/-! ## A006544.P16422608058386537240

`A120401(A079500(n))`
-/

namespace A006544.P16422608058386537240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120401 (A079500 n).toNat

end

end A006544.P16422608058386537240

/-!
# A006546: Number of elements (a b, c d) in SL(2,Z) with trace n and 0 <= a <= {b, c} <= d.

The programs for A006546, there is no canonical definition to state claims against.
-/

/-! ## A006546.P11441637985742681895

`A007203(n+3)-A007104(n+3)`
-/

namespace A006546.P11441637985742681895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007203 (n + 3) - A007104 (n + 3)

end

end A006546.P11441637985742681895

/-! ## A006546.P17461739157686274725

`Δ[A007295(n+2)]-A007104(n+3)`
-/

namespace A006546.P17461739157686274725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007295 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A007104 (n + 3)

end

end A006546.P17461739157686274725

/-! ## A006546.P9720846761378455925

`A264597(∑[n+1]+3)`
-/

namespace A006546.P9720846761378455925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264597 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A006546.P9720846761378455925

/-!
# A006547: Sum ((-1)^(i+1)*binomial(n,i)*2^i*(2*i-1)!,i=1..n).

The programs for A006547, there is no canonical definition to state claims against.
-/

/-! ## A006547.P13368699037858170908

`A010050(n)-A006563(n)`
-/

namespace A006547.P13368699037858170908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010050 n - A006563 n

end

end A006547.P13368699037858170908

/-! ## A006547.P1200344500393109591

`A004277(n)!-A006563(n)`
-/

namespace A006547.P1200344500393109591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A004277 n).toNat : ℤ) - A006563 n

end

end A006547.P1200344500393109591

/-! ## A006547.P8480097681565859345

`A005843(n)!-A006563(n)`
-/

namespace A006547.P8480097681565859345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A005843 n).toNat : ℤ) - A006563 n

end

end A006547.P8480097681565859345

/-!
# A006548: (2*n)!-Sum ((-1)^(i+1)*binomial(n,i)*2^i*(2*n-1)!,i=1..n).

The programs for A006548, the canonical program `A006548.P539324371915391262` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006548 has offset 1).

The definition of A006548 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A006548.P539324371915391262

`4*floor((n+1)/2)*(2*(n+1)-1)!`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006548

/-- `4*floor((n+1)/2)*(2*(n+1)-1)!` -/
def P539324371915391262.Spec : Prop :=
  ∀ n, P539324371915391262.a n = A006548 (n + 1)

theorem P539324371915391262.correct : P539324371915391262.Spec := by
  intro n
  simp only [A006548, Nat.add_sub_cancel]

end A006548

/-! ## A006548.P17430188107548126646

`(2*n+1)!*Δ[or(1, n²)]`
-/

namespace A006548.P17430188107548126646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * n + 1) : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A006548.P17430188107548126646

namespace A006548

/-- `(2*n+1)!*Δ[or(1, n²)]` -/
def P17430188107548126646.Spec : Prop :=
  ∀ n, P17430188107548126646.a n = A006548 (n + 1)

end A006548

/-! ## A006548.P3935952395112231472

`(2*n+1)!*∑[4*and(1, n)]`
-/

namespace A006548.P3935952395112231472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.land 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006548.P3935952395112231472

namespace A006548

/-- `(2*n+1)!*∑[4*and(1, n)]` -/
def P3935952395112231472.Spec : Prop :=
  ∀ n, (P3935952395112231472.a n : ℤ) = A006548 (n + 1)

end A006548

/-! ## A006548.P2538310926936742778

`(xor(1, n+1)+n)*(2*n+1)!`
-/

namespace A006548.P2538310926936742778
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (n + 1) + n) * Nat.factorial (2 * n + 1)

end

end A006548.P2538310926936742778

namespace A006548

/-- `(xor(1, n+1)+n)*(2*n+1)!` -/
def P2538310926936742778.Spec : Prop :=
  ∀ n, (P2538310926936742778.a n : ℤ) = A006548 (n + 1)

end A006548

/-! ## A006548.P5062229556197224906

`(2*n+1)!*∑[4-a(n-1)]` with `a(0)=0`
-/

namespace A006548.P5062229556197224906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  4 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * n + 1) : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006548.P5062229556197224906

namespace A006548

/-- `(2*n+1)!*∑[4-a(n-1)]` -/
def P5062229556197224906.Spec : Prop :=
  ∀ n, P5062229556197224906.a n = A006548 (n + 1)

end A006548

/-!
# A006549: Numbers k such that k and k+1 are prime powers.

The programs for A006549, there is no canonical definition to state claims against.
-/

/-! ## A006549.P10985853969884207641

`A120430(1+n)-1`
-/

namespace A006549.P10985853969884207641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120430 (1 + n) - 1

end

end A006549.P10985853969884207641

/-! ## A006549.P11278495129958769838

`∏{e}[2^n, A134459(#)]`
-/

namespace A006549.P11278495129958769838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A134459 (Nat.factorization (f1 n) p)

end

end A006549.P11278495129958769838

/-! ## A006549.P8538540892417910856

`A164512(A004277(n))-1`
-/

namespace A006549.P8538540892417910856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164512 (A004277 n).toNat - 1

end

end A006549.P8538540892417910856

/-! ## A006549.P6586766611471963407

`A164512(A004275(n+1))-1`
-/

namespace A006549.P6586766611471963407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164512 (A004275 (n + 1)).toNat - 1

end

end A006549.P6586766611471963407

/-! ## A006549.P17253896503223711183

`A164512(A092535(n+1))-1`
-/

namespace A006549.P17253896503223711183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164512 (A092535 (n + 1)).toNat - 1

end

end A006549.P17253896503223711183

/-!
# A006550: n+8*C(n,2)+30*C(n,3)+62*C(n,4)+75*C(n,5)+30*C(n,6).

The programs for A006550, the canonical program `A006550.P4770188471656622868` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006550 has offset 1).

The definition of A006550 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+8*C(n, 2)+30*C(n, 3)+62*C(n, 4)+75*C(n, 5)+30*C(n, 6)` (program `A006550.P4770188471656622868`, by `A006550.P4770188471656622868.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006550.P4770188471656622868

`n+8*C(n, 2)+30*C(n, 3)+62*C(n, 4)+75*C(n, 5)+30*C(n, 6)`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006550

/-- `n+8*C(n, 2)+30*C(n, 3)+62*C(n, 4)+75*C(n, 5)+30*C(n, 6)` -/
def P4770188471656622868.Spec : Prop :=
  ∀ n, (P4770188471656622868.a n : ℤ) = A006550 (n + 1)

theorem P4770188471656622868.correct : P4770188471656622868.Spec := by
  intro n
  simp only [A006550, Nat.add_sub_cancel]

end A006550

/-! ## A006550.P2484684013478154955

`(C(n², 3)+∑[2*n]²)/4-6*C(n, 4)`
-/

namespace A006550.P2484684013478154955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (n ^ 2) 3 + (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℚ) / 4 - (6 * Nat.choose n 4 : ℚ)

end

end A006550.P2484684013478154955

namespace A006550

/-- `(C(n², 3)+∑[2*n]²)/4-6*C(n, 4)` -/
def P2484684013478154955.Spec : Prop :=
  ∀ n, P2484684013478154955.a n = (A006550 (n + 1) : ℚ)

end A006550

/-! ## A006550.P2738041995398489261

`A047780(n)-3*A034827(n)`
-/

namespace A006550.P2738041995398489261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047780 n - 3 * A034827 n

end

end A006550.P2738041995398489261

namespace A006550

/-- `A047780(n)-3*A034827(n)` -/
def P2738041995398489261.Spec : Prop :=
  ∀ n, P2738041995398489261.a n = A006550 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2738041995398489261.correct : P2738041995398489261.Spec := by
  intro n
  simp only [A006550, Nat.add_sub_cancel, A006550.P2738041995398489261.a, A006550.P4770188471656622868.a, A034827, A034827.P5779717595868083396.a, A047780, A047780.P242356902050001316.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A006550

/-! ## A006550.P12313417116020125861

`A047780(n)-6*A000332(n)`
-/

namespace A006550.P12313417116020125861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047780 n - 6 * A000332 n

end

end A006550.P12313417116020125861

namespace A006550

/-- `A047780(n)-6*A000332(n)` -/
def P12313417116020125861.Spec : Prop :=
  ∀ n, P12313417116020125861.a n = A006550 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12313417116020125861.correct : P12313417116020125861.Spec := by
  intro n
  simp only [A006550, Nat.add_sub_cancel, A006550.P12313417116020125861.a, A006550.P4770188471656622868.a, A000332, A000332.P5946310388023661265.a, A047780, A047780.P242356902050001316.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A006550

/-!
# A006551: Maximal Eulerian numbers.

The programs for A006551, there is no canonical definition to state claims against.
-/

/-! ## A006551.P10035657309197080196

`A008292(∑[or(1, n)])`
-/

namespace A006551.P10035657309197080196
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008292 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006551.P10035657309197080196

/-! ## A006551.P1091621759265526223

`A173018(∑[or(1, 1+n)])`
-/

namespace A006551.P1091621759265526223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173018 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006551.P1091621759265526223

/-! ## A006551.P8824461907015608684

`A123125(ceil((n+2)²/2))`
-/

namespace A006551.P8824461907015608684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123125 ⌈((n + 2) ^ 2 : ℚ) / 2⌉.toNat

end

end A006551.P8824461907015608684

/-! ## A006551.P12875755747611469028

`A014630(A033638(n))`
-/

namespace A006551.P12875755747611469028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014630 (A033638 n).toNat

end

end A006551.P12875755747611469028

/-! ## A006551.P7733820937152922328

`A154413(n)+A018224(n)`
-/

namespace A006551.P7733820937152922328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154413 n + A018224 n

end

end A006551.P7733820937152922328

/-! ## A006551.P10319453992547891143

`∑{#}[floor((n+1)/2), (-1)^#*C(n+2, #)*(floor((n+1)/2)-#+1)^(n+1)]`
-/

namespace A006551.P10319453992547891143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (-1) ^ k * (Nat.choose (n + 2) k : ℤ) * (⌊(n + 1 : ℚ) / 2⌋ - (k : ℤ) + 1) ^ (n + 1)

end

end A006551.P10319453992547891143

/-!
# A006552: Numbers k such that k*3^k + 1 is prime.

The programs for A006552, there is no canonical definition to state claims against.
-/

/-! ## A006552.P5930978894055856043

`A331823(A377272(n+1))`
-/

namespace A006552.P5930978894055856043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331823 (A377272 (n + 1)).toNat

end

end A006552.P5930978894055856043

/-!
# A006553: Numbers k such that k*3^k - 1 is prime.

The programs for A006553, there is no canonical definition to state claims against.
-/

/-! ## A006553.P7395910384718537113

`eq[3, A281141(n+1)]+1`
-/

namespace A006553.P7395910384718537113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281141 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A006553.P7395910384718537113

/-! ## A006553.P12956391386365681832

`eq[A122553(n), A281141(A028310(n))]`
-/

namespace A006553.P12956391386365681832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122553 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281141 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A006553.P12956391386365681832

/-!
# A006554: Minimal discriminant of totally real number field of degree n.

The programs for A006554, there is no canonical definition to state claims against.
-/

/-! ## A006554.P16759426550936004292

`record[A343290(n+1)]`
-/

namespace A006554.P16759426550936004292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343290 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006554.P16759426550936004292

/-! ## A006554.P10399758376019878243

`A343290(∑[floor(n/2)+1])`
-/

namespace A006554.P10399758376019878243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343290 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A006554.P10399758376019878243

/-! ## A006554.P11534325437211707195

`record[abs(A343290(A008620(n)))]`
-/

namespace A006554.P11534325437211707195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A343290 (A008620 n).toNat|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006554.P11534325437211707195

/-!
# A006555: Minimal absolute value of discriminants of number fields of degree n with exactly 2 (1 pair of) complex embeddings.

The programs for A006555, there is no canonical definition to state claims against.
-/

/-! ## A006555.P17839674536088077530

`record[-A343290(n+3)]`
-/

namespace A006555.P17839674536088077530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A343290 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006555.P17839674536088077530

/-!
# A006556: Number of different cycles of digits in the decimal expansions of 1/p, 2/p, ..., (p-1)/p where p = n-th prime different from 2 or 5.

The programs for A006556, there is no canonical definition to state claims against.
-/

/-! ## A006556.P7757786586084649383

`A060370(2+round(sqrt((n+2)*n)))`
-/

namespace A006556.P7757786586084649383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060370 (2 + SequenceMachineLib.roundAway (Real.sqrt ((n + 2) * n : ℝ))).toNat

end

end A006556.P7757786586084649383

/-! ## A006556.P12436378830187712993

`A060370(n+3)/gcd(2, A000040(n+1))`
-/

namespace A006556.P12436378830187712993
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060370 (n + 3) : ℚ) / (Int.gcd 2 (A000040 (n + 1)) : ℚ)

end

end A006556.P12436378830187712993

/-! ## A006556.P13815352572138917681

`A023142(A004139(n+1))-1`
-/

namespace A006556.P13815352572138917681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023142 (A004139 (n + 1)).toNat - 1

end

end A006556.P13815352572138917681

/-!
# A006557: Minimal absolute value of discriminants of number fields of degree n.

The programs for A006557, there is no canonical definition to state claims against.
-/

/-! ## A006557.P2998275592482952354

`abs(A343290(∑[A001462(n+1)]))`
-/

namespace A006557.P2998275592482952354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A343290 (∑ j ∈ Finset.range (n + 1), f1 j).toNat|

end

end A006557.P2998275592482952354

/-! ## A006557.P11569678906889052398

`abs(A343290(∑[A008619(n+1)]))`
-/

namespace A006557.P11569678906889052398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A343290 (∑ j ∈ Finset.range (n + 1), f1 j).toNat|

end

end A006557.P11569678906889052398

/-! ## A006557.P16479523430431179744

`abs(A343290(∑[A055086(n+1)]))`
-/

namespace A006557.P16479523430431179744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A343290 (∑ j ∈ Finset.range (n + 1), f1 j).toNat|

end

end A006557.P16479523430431179744

/-!
# A006558: Start of first run of n consecutive integers with same number of divisors.

The programs for A006558, there is no canonical definition to state claims against.
-/

/-! ## A006558.P15102429683774311969

`A019273(1+n)-n`
-/

namespace A006558.P15102429683774311969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019273 (1 + n) - (n : ℤ)

end

end A006558.P15102429683774311969

/-! ## A006558.P12563214271557146209

`record[A019273(A065648(n))]-n`
-/

namespace A006558.P12563214271557146209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019273 (A065648 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A006558.P12563214271557146209

/-! ## A006558.P2209538005212263648

`record[A019273(A152271(n))]-n`
-/

namespace A006558.P2209538005212263648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019273 (A152271 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A006558.P2209538005212263648

/-! ## A006558.P17746914987934248757

`record[A019273(A193592(n))]-n`
-/

namespace A006558.P17746914987934248757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019273 (A193592 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A006558.P17746914987934248757

/-! ## A006558.P8656621358200996428

`record[A019273(A304746(n))]-n`
-/

namespace A006558.P8656621358200996428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019273 (A304746 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A006558.P8656621358200996428

/-!
# A006559: Short period primes: the decimal expansion of 1/p has period less than p-1, but greater than zero.

The programs for A006559, there is no canonical definition to state claims against.
-/

/-! ## A006559.P2115747678419302783

`A045319(lt[A261143(n), A060370(n+1)])`
-/

namespace A006559.P2115747678419302783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261143 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060370 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A006559.P2115747678419302783

/-! ## A006559.P12690419851693150702

`∪[A097955(n+1), A186640(n+1)]`
-/

namespace A006559.P12690419851693150702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A006559.P12690419851693150702

/-! ## A006559.P8971187526502430451

`A045319(lt[A002371(n+1), A229511(n)])`
-/

namespace A006559.P8971187526502430451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002371 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229511 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A006559.P8971187526502430451

/-! ## A006559.P3572720124234481119

`A186641(n+3-C(2, n+2))`
-/

namespace A006559.P3572720124234481119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186641 (n + 3 - Nat.choose 2 (n + 2))

end

end A006559.P3572720124234481119

/-! ## A006559.P1071888667163028967

`p?[A186641(n+2)%(12*n-7)]`
-/

namespace A006559.P1071888667163028967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A186641 (n + 2)) ((12 * n : ℤ) - 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A006559.P1071888667163028967

/-! ## A006559.P13914744894080798906

`filter[A186641(n+1), A023532(#)]`
-/

namespace A006559.P13914744894080798906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186641 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (f1 j).toNat = 1) n)

end

end A006559.P13914744894080798906

/-! ## A006559.P6588218468965941918

`filter[A186641(n+2), A011558(#)]`
-/

namespace A006559.P6588218468965941918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186641 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011558 (f1 j).toNat = 1) n)

end

end A006559.P6588218468965941918

/-! ## A006559.P15863109406393912400

`filter[A186641(n+2), A276398(#)]`
-/

namespace A006559.P15863109406393912400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186641 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276398 (f1 j).toNat = 1) n)

end

end A006559.P15863109406393912400

/-! ## A006559.P14752971587243674598

`filter[A186641(n+2), A358847(#)]`
-/

namespace A006559.P14752971587243674598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186641 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358847 (f1 j).toNat = 1) n)

end

end A006559.P14752971587243674598

/-! ## A006559.P7970689019645880088

`∩[A004139(n+1), A186641(n+1)]`
-/

namespace A006559.P7970689019645880088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006559.P7970689019645880088

/-!
# A006561: Number of intersections of diagonals in the interior of a regular n-gon.

The programs for A006561, there is no canonical definition to state claims against.
-/

/-! ## A006561.P4160490426858374350

`A007569(n+1)-(n+1)`
-/

namespace A006561.P4160490426858374350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007569 (n + 1) - (n + 1 : ℤ)

end

end A006561.P4160490426858374350

/-! ## A006561.P3480735488713306808

`A135565(n+1)+1-A006533(n+1)`
-/

namespace A006561.P3480735488713306808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135565 (n + 1) + (1 - A006533 (n + 1))

end

end A006561.P3480735488713306808

/-! ## A006561.P899007060497857274

`A135565(n+1)-(A007678(n+1)+n)`
-/

namespace A006561.P899007060497857274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135565 (n + 1) - (A007678 (n + 1) + (n : ℤ))

end

end A006561.P899007060497857274

/-! ## A006561.P7665454859630726954

`(A007678(n+1)+A007569(n+1))%A006533(n+1)`
-/

namespace A006561.P7665454859630726954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007678 (n + 1) + A007569 (n + 1)) (A006533 (n + 1))

end

end A006561.P7665454859630726954

/-! ## A006561.P7801526105640282484

`A024000(n+2)+A007569(n+1)`
-/

namespace A006561.P7801526105640282484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (n + 2) + A007569 (n + 1)

end

end A006561.P7801526105640282484

/-! ## A006561.P17743055594705655038

`A290465(n+1)+A290447(n+1)`
-/

namespace A006561.P17743055594705655038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290465 (n + 1) + A290447 (n + 1)

end

end A006561.P17743055594705655038

/-! ## A006561.P14536053182277017385

`A000332(n+1)+A290465(n+1)-A290461(n+1)`
-/

namespace A006561.P14536053182277017385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (n + 1) + (A290465 (n + 1) - A290461 (n + 1))

end

end A006561.P14536053182277017385

/-! ## A006561.P5935002769021547022

`A290465(n+1)+A290866(n+1)-A290865(n+1)`
-/

namespace A006561.P5935002769021547022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290465 (n + 1) + (A290866 (n + 1) - A290865 (n + 1))

end

end A006561.P5935002769021547022

/-!
# A006562: Balanced primes (of order one): primes which are the average of the previous prime and the following prime.

The programs for A006562, there is no canonical definition to state claims against.
-/

/-! ## A006562.P1142829206744090433

`A122535(n+1)+A117217(n+1)`
-/

namespace A006562.P1142829206744090433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122535 (n + 1) + A117217 (n + 1)

end

end A006562.P1142829206744090433

/-! ## A006562.P15817541523351460587

`(A122535(n+1)+A181424(n+1))/2`
-/

namespace A006562.P15817541523351460587
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122535 (n + 1) + A181424 (n + 1) : ℚ) / 2

end

end A006562.P15817541523351460587

/-! ## A006562.P7571606871274751169

`A000040(A064113(n+1)+1)`
-/

namespace A006562.P7571606871274751169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A064113 (n + 1) + 1).toNat

end

end A006562.P7571606871274751169

/-! ## A006562.P1429331033624468084

`A181424(n+1)-A117217(n+1)`
-/

namespace A006562.P1429331033624468084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181424 (n + 1) - A117217 (n + 1)

end

end A006562.P1429331033624468084

/-! ## A006562.P307077359881694719

`∩[A071680(n+1), A225494(n+1)]`
-/

namespace A006562.P307077359881694719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071680 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225494 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006562.P307077359881694719

/-! ## A006562.P4929401844288659176

`∩[A071680(n+1), A173970(n+1)]`
-/

namespace A006562.P4929401844288659176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071680 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173970 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006562.P4929401844288659176

/-! ## A006562.P13623478802487356049

`∩[A173970(n+1), A225494(n+1)]`
-/

namespace A006562.P13623478802487356049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173970 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225494 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006562.P13623478802487356049

/-! ## A006562.P8423274348429544080

`∩[A071680(n+1), A125830(n+1)]`
-/

namespace A006562.P8423274348429544080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071680 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125830 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006562.P8423274348429544080

/-! ## A006562.P9241980345907264662

`∩[A125830(n+1), A225494(n+1)]`
-/

namespace A006562.P9241980345907264662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125830 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225494 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006562.P9241980345907264662

/-! ## A006562.P4123012751174677440

`A122535(n+1)+A001223(A064113(n+1))`
-/

namespace A006562.P4123012751174677440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122535 (n + 1) + A001223 (A064113 (n + 1)).toNat

end

end A006562.P4123012751174677440

/-! ## A006562.P1850270872672579773

`A122535(n+1)+A001223(A066875(n+1))`
-/

namespace A006562.P1850270872672579773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122535 (n + 1) + A001223 (A066875 (n + 1)).toNat

end

end A006562.P1850270872672579773

/-! ## A006562.P14382649206303209546

`A181424(n+1)-A001223(A064113(n+1))`
-/

namespace A006562.P14382649206303209546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181424 (n + 1) - A001223 (A064113 (n + 1)).toNat

end

end A006562.P14382649206303209546

/-! ## A006562.P10014507372890331607

`A117646(3*n+2)`
-/

namespace A006562.P10014507372890331607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117646 (3 * n + 2)

end

end A006562.P10014507372890331607

/-! ## A006562.P11837806973334505703

`p?[A225494(n+1)]`
-/

namespace A006562.P11837806973334505703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225494 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A006562.P11837806973334505703

/-! ## A006562.P6302792181879302493

`p?[A075540(n+1)]`
-/

namespace A006562.P6302792181879302493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075540 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A006562.P6302792181879302493

/-! ## A006562.P6218548195858560044

`∩[A071680(n+1), A075540(n+1)]`
-/

namespace A006562.P6218548195858560044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071680 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006562.P6218548195858560044

/-! ## A006562.P3404431588872628171

`∩[A075540(n+1), A125830(n+1)]`
-/

namespace A006562.P3404431588872628171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125830 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006562.P3404431588872628171

/-! ## A006562.P2198151892642682430

`∩[A075540(n+1), A173970(n+1)]`
-/

namespace A006562.P2198151892642682430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173970 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006562.P2198151892642682430

/-! ## A006562.P4005775347486175006

`∩[A075540(n+1), A090403(n+1)]`
-/

namespace A006562.P4005775347486175006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090403 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006562.P4005775347486175006

/-! ## A006562.P2896507458161017529

`∩[A090403(n+1), A225494(n+1)]`
-/

namespace A006562.P2896507458161017529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090403 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225494 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006562.P2896507458161017529

/-!
# A006563: (2*n)!-Sum ((-1)^(i+1)*binomial(n,i)*2^i*(2*i-1)!,i=1..n).

The programs for A006563, there is no canonical definition to state claims against.
-/

/-! ## A006563.P4230399641284209878

`A010050(n)-A006547(n)`
-/

namespace A006563.P4230399641284209878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010050 n - A006547 n

end

end A006563.P4230399641284209878

/-! ## A006563.P11529066480387642678

`A004277(n)!-A006547(n)`
-/

namespace A006563.P11529066480387642678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A004277 n).toNat : ℤ) - A006547 n

end

end A006563.P11529066480387642678

/-! ## A006563.P1067592568597190605

`A005843(n)!-A006547(n)`
-/

namespace A006563.P1067592568597190605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A005843 n).toNat : ℤ) - A006547 n

end

end A006563.P1067592568597190605

/-!
# A006564: Icosahedral numbers: a(n) = n*(5*n^2 - 5*n + 2)/2.

The programs for A006564, the canonical program `A006564.P15430177408506957222` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006564 has offset 1).

The definition of A006564 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*(5*(n+1)²-5*(n+1)+2)/2` (program `A006564.P1948426109748242896`, by `A006564.P1948426109748242896.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006564.P16547388229773283285

`ogf((1+8x+6x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A006564.P16547388229773283285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8, 6] [1, -4, 6, -4, 1] n

end

end A006564.P16547388229773283285

namespace A006564

/-- `ogf((1+8x+6x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P16547388229773283285.Spec : Prop :=
  ∀ n, P16547388229773283285.a n = A006564 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16547388229773283285.correct : P16547388229773283285.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006564, Nat.add_sub_cancel, A006564.P16547388229773283285.a, A006564.P15430177408506957222.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A006564

/-! ## A006564.P5446387321558545467

`5*(n+1)²*n/2+n+1`
-/

namespace A006564.P5446387321558545467
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * (n + 1) ^ 2 * n : ℚ) / 2 + (n + 1 : ℚ)

end

end A006564.P5446387321558545467

namespace A006564

/-- `5*(n+1)²*n/2+n+1` -/
def P5446387321558545467.Spec : Prop :=
  ∀ n, P5446387321558545467.a n = (A006564 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5446387321558545467.correct : P5446387321558545467.Spec := by
  intro n
  simp only [A006564, Nat.add_sub_cancel, A006564.P5446387321558545467.a, A006564.P15430177408506957222.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A006564

/-! ## A006564.P1948426109748242896

`(n+1)*(5*(n+1)²-5*(n+1)+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A006564.P1948426109748242896
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * ((5 * (n + 1) ^ 2 : ℤ) - (5 * (n + 1) : ℤ) + 2) : ℚ) / 2

end

end A006564.P1948426109748242896

namespace A006564

/-- `(n+1)*(5*(n+1)²-5*(n+1)+2)/2` -/
def P1948426109748242896.Spec : Prop :=
  ∀ n, P1948426109748242896.a n = (A006564 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1948426109748242896.correct : P1948426109748242896.Spec := by
  intro n
  simp only [A006564, Nat.add_sub_cancel, A006564.P1948426109748242896.a, A006564.P15430177408506957222.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A006564

/-! ## A006564.P17653309506947808142

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=12, a(2)=48, a(3)=124`
-/

namespace A006564.P17653309506947808142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12, 48, 124] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A006564.P17653309506947808142

namespace A006564

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P17653309506947808142.Spec : Prop :=
  ∀ n, P17653309506947808142.a n = A006564 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17653309506947808142.correct : P17653309506947808142.Spec := by
  sequence_tactic Tactics.keepers_merged [A006564] [A006564.P17653309506947808142.a, A006564.P15430177408506957222.a] []

end A006564

/-! ## A006564.P15277704747197354002

`∑[∑[15+a(n-1)]]` with `a(0)=1, a(1)=10`
-/

namespace A006564.P15277704747197354002
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 10] fun n f2 =>
  15 + f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006564.P15277704747197354002

namespace A006564

/-- `∑[∑[15+a(n-1)]]` -/
def P15277704747197354002.Spec : Prop :=
  ∀ n, (P15277704747197354002.a n : ℤ) = A006564 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15277704747197354002.correct : P15277704747197354002.Spec := by
  sequence_tactic Tactics.offset_window_closers [A006564] [A006564.P15277704747197354002.f2, A006564.P15277704747197354002.f1, A006564.P15277704747197354002.a, A006564.P15430177408506957222.a] []

end A006564

/-! ## A006564.P15430177408506957222

`(5*C(n+1, 2)+1)*(n+1)`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006564

/-- `(5*C(n+1, 2)+1)*(n+1)` -/
def P15430177408506957222.Spec : Prop :=
  ∀ n, (P15430177408506957222.a n : ℤ) = A006564 (n + 1)

theorem P15430177408506957222.correct : P15430177408506957222.Spec := by
  intro n
  simp only [A006564, Nat.add_sub_cancel]

end A006564

/-! ## A006564.P9847075715347785491

`(5*∑[n%Δ[n²]]+1)*(n+1)`
-/

namespace A006564.P9847075715347785491
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * (∑ j ∈ Finset.range (n + 1), f1 j) + 1) * (n + 1 : ℤ)

end

end A006564.P9847075715347785491

namespace A006564

/-- `(5*∑[n%Δ[n²]]+1)*(n+1)` -/
def P9847075715347785491.Spec : Prop :=
  ∀ n, P9847075715347785491.a n = A006564 (n + 1)

end A006564

/-! ## A006564.P1393285606342103948

`(n+1)*(a(n-1)/n+5*n)` with `a(0)=1`
-/

namespace A006564.P1393285606342103948
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℚ) * (a (n - 1) / (n : ℚ) + (5 * n : ℚ))

end

end A006564.P1393285606342103948

namespace A006564

/-- `(n+1)*(a(n-1)/n+5*n)` -/
def P1393285606342103948.Spec : Prop :=
  ∀ n, P1393285606342103948.a n = (A006564 (n + 1) : ℚ)

end A006564

/-! ## A006564.P5614834397593011015

`(n+1)*A005891(n)`
-/

namespace A006564.P5614834397593011015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A005891 n

end

end A006564.P5614834397593011015

namespace A006564

/-- `(n+1)*A005891(n)` -/
def P5614834397593011015.Spec : Prop :=
  ∀ n, P5614834397593011015.a n = A006564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5614834397593011015.correct : P5614834397593011015.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006564] [A006564.P5614834397593011015.a, A006564.P15430177408506957222.a] [A005891, A005891.P7384459603047225477.a]

end A006564

/-! ## A006564.P2625535047797446536

`∑[A236267(n)-∑[n]]`
-/

namespace A006564.P2625535047797446536
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236267 n - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006564.P2625535047797446536

namespace A006564

/-- `∑[A236267(n)-∑[n]]` -/
def P2625535047797446536.Spec : Prop :=
  ∀ n, P2625535047797446536.a n = A006564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2625535047797446536.correct : P2625535047797446536.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006564] [A006564.P2625535047797446536.f2, A006564.P2625535047797446536.f1, A006564.P2625535047797446536.a, A006564.P15430177408506957222.a] [A236267, A236267.P9314982073022898083.a]

end A006564

/-! ## A006564.P6240097165800350880

`(n+1)*∑[A008706(n)]`
-/

namespace A006564.P6240097165800350880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008706 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006564.P6240097165800350880

namespace A006564

/-- `(n+1)*∑[A008706(n)]` -/
def P6240097165800350880.Spec : Prop :=
  ∀ n, P6240097165800350880.a n = A006564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6240097165800350880.correct : P6240097165800350880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006564] [A006564.P6240097165800350880.f1, A006564.P6240097165800350880.a, A006564.P15430177408506957222.a] [A008706, A008706.P1571514609299617601.a]

end A006564

/-! ## A006564.P4217952404602325246

`∑[A220083(n)-2*n]`
-/

namespace A006564.P4217952404602325246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220083 n - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006564.P4217952404602325246

namespace A006564

/-- `∑[A220083(n)-2*n]` -/
def P4217952404602325246.Spec : Prop :=
  ∀ n, P4217952404602325246.a n = A006564 (n + 1)

end A006564

/-! ## A006564.P10943322765313675136

`(n+1)*(A028895(n)+1)`
-/

namespace A006564.P10943322765313675136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A028895 n + 1)

end

end A006564.P10943322765313675136

namespace A006564

/-- `(n+1)*(A028895(n)+1)` -/
def P10943322765313675136.Spec : Prop :=
  ∀ n, P10943322765313675136.a n = A006564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10943322765313675136.correct : P10943322765313675136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006564] [A006564.P10943322765313675136.a, A006564.P15430177408506957222.a] [A028895, A028895.P13551597639118349483.a]

end A006564

/-! ## A006564.P4533895425550995007

`A093500(n)+a(n-1)` with `a(0)=1`
-/

namespace A006564.P4533895425550995007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A093500 n + a (n - 1)

end

end A006564.P4533895425550995007

namespace A006564

/-- `A093500(n)+a(n-1)` -/
def P4533895425550995007.Spec : Prop :=
  ∀ n, P4533895425550995007.a n = A006564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4533895425550995007.correct : P4533895425550995007.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006564] [A006564.P4533895425550995007.a, A006564.P15430177408506957222.a] [A093500, A093500.P2482358223903963986.a]

end A006564

/-! ## A006564.P562853361879372177

`∑[A022271(n)+(n+1)²]`
-/

namespace A006564.P562853361879372177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022271 n + ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006564.P562853361879372177

namespace A006564

/-- `∑[A022271(n)+(n+1)²]` -/
def P562853361879372177.Spec : Prop :=
  ∀ n, P562853361879372177.a n = A006564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P562853361879372177.correct : P562853361879372177.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006564] [A006564.P562853361879372177.f1, A006564.P562853361879372177.a, A006564.P15430177408506957222.a] [A022271, A022271.P11082766484875666443.a]

end A006564

/-! ## A006564.P2324925897204320752

`∑[5*(A104249(n)-1)+1]`
-/

namespace A006564.P2324925897204320752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (A104249 n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006564.P2324925897204320752

namespace A006564

/-- `∑[5*(A104249(n)-1)+1]` -/
def P2324925897204320752.Spec : Prop :=
  ∀ n, P2324925897204320752.a n = A006564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2324925897204320752.correct : P2324925897204320752.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006564] [A006564.P2324925897204320752.f1, A006564.P2324925897204320752.a, A006564.P15430177408506957222.a] [A104249, A104249.P14664189962821564658.a]

end A006564

/-! ## A006564.P17660281552619300628

`(n+1)/2*A386485(n+1)`
-/

namespace A006564.P17660281552619300628
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A386485 (n + 1) : ℚ)

end

end A006564.P17660281552619300628

namespace A006564

/-- `(n+1)/2*A386485(n+1)` -/
def P17660281552619300628.Spec : Prop :=
  ∀ n, P17660281552619300628.a n = (A006564 (n + 1) : ℚ)

end A006564

/-! ## A006564.P17866657707183640246

`(n+1)*(A134238(n+1)+n)`
-/

namespace A006564.P17866657707183640246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A134238 (n + 1) + (n : ℤ))

end

end A006564.P17866657707183640246

namespace A006564

/-- `(n+1)*(A134238(n+1)+n)` -/
def P17866657707183640246.Spec : Prop :=
  ∀ n, P17866657707183640246.a n = A006564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17866657707183640246.correct : P17866657707183640246.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006564] [A006564.P17866657707183640246.a, A006564.P15430177408506957222.a] [A134238, A134238.P11991933842446616285.a]

end A006564

/-! ## A006564.P9233127716244641397

`(n+1)*(A147875(n)+n+1)`
-/

namespace A006564.P9233127716244641397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A147875 n + (n + 1 : ℤ))

end

end A006564.P9233127716244641397

namespace A006564

/-- `(n+1)*(A147875(n)+n+1)` -/
def P9233127716244641397.Spec : Prop :=
  ∀ n, P9233127716244641397.a n = A006564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9233127716244641397.correct : P9233127716244641397.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006564] [A006564.P9233127716244641397.a, A006564.P15430177408506957222.a] [A147875, A147875.P2074133665203692447.a]

end A006564

/-! ## A006564.P13137952402590107243

`(n+1)*(A000566(n+1)-n)`
-/

namespace A006564.P13137952402590107243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A000566 (n + 1) - (n : ℤ))

end

end A006564.P13137952402590107243

namespace A006564

/-- `(n+1)*(A000566(n+1)-n)` -/
def P13137952402590107243.Spec : Prop :=
  ∀ n, P13137952402590107243.a n = A006564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13137952402590107243.correct : P13137952402590107243.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006564] [A006564.P13137952402590107243.a, A006564.P15430177408506957222.a] [A000566, A000566.P16729495925051193587.a]

end A006564

/-!
# A006565: Number of ways to color vertices of a hexagon using <= n colors, allowing only rotations.

The programs for A006565, the canonical program `A006565.P11183135571327563868` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006565 has offset 0).

The definition of A006565 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A006565.P17348147524342592603

`n*(n*(n^4+n+2)+2)/6`
-/

namespace A006565.P17348147524342592603
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n * (n ^ 4 + n + 2) + 2) : ℚ) / 6

end

end A006565.P17348147524342592603

namespace A006565

/-- `n*(n*(n^4+n+2)+2)/6` -/
def P17348147524342592603.Spec : Prop :=
  ∀ n, P17348147524342592603.a n = (A006565 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17348147524342592603.correct : P17348147524342592603.Spec := by
  intro n
  simp only [A006565, Nat.add_sub_cancel, A006565.P17348147524342592603.a, A006565.P11183135571327563868.a, A000125, A000125.P10762125132202112265.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A006565

/-! ## A006565.P6711504721495054898

`A000292(A232423(2*n+1))+A000292(n)`
-/

namespace A006565.P6711504721495054898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (A232423 (2 * n + 1)).toNat + A000292 n

end

end A006565.P6711504721495054898

namespace A006565

/-- `A000292(A232423(2*n+1))+A000292(n)` -/
def P6711504721495054898.Spec : Prop :=
  ∀ n, P6711504721495054898.a n = A006565 n

end A006565

/-! ## A006565.P11183135571327563868

`A000125(n²)+C(n, 3)-1`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A006565

/-- `A000125(n²)+C(n, 3)-1` -/
def P11183135571327563868.Spec : Prop :=
  ∀ n, P11183135571327563868.a n = A006565 n

theorem P11183135571327563868.correct : P11183135571327563868.Spec := by
  intro n
  simp only [A006565]

end A006565

/-! ## A006565.P7497327142694789028

`A004006(n²)+A004006(n)-A000217(n)`
-/

namespace A006565.P7497327142694789028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004006 (n ^ 2) + (A004006 n - A000217 n)

end

end A006565.P7497327142694789028

namespace A006565

/-- `A004006(n²)+A004006(n)-A000217(n)` -/
def P7497327142694789028.Spec : Prop :=
  ∀ n, P7497327142694789028.a n = A006565 n

/-- Found by the tactic `unfold_references`. -/
theorem P7497327142694789028.correct : P7497327142694789028.Spec := by
  intro n
  simp only [A006565, Nat.add_sub_cancel, A006565.P7497327142694789028.a, A006565.P11183135571327563868.a, A000125, A000125.P10762125132202112265.a, A000217, A000217.P10269402890581615239.a, A004006, A004006.P3732720668660365450.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A006565

/-! ## A006565.P6681688181299537747

`A208535(A000217(n+6)-n)`
-/

namespace A006565.P6681688181299537747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208535 (A000217 (n + 6) - (n : ℤ)).toNat

end

end A006565.P6681688181299537747

namespace A006565

/-- `A208535(A000217(n+6)-n)` -/
def P6681688181299537747.Spec : Prop :=
  ∀ n, P6681688181299537747.a n = A006565 n

end A006565

/-!
# A006566: Dodecahedral numbers: a(n) = n*(3*n - 1)*(3*n - 2)/2.

The programs for A006566, the canonical program `A006566.P13353886380037678795` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006566 has offset 0).

The definition of A006566 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(3*n-1)*(3*n-2)/2` (program `A006566.P17333395099923373687`, by `A006566.P17333395099923373687.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006566.P14740310256823873685

`C(3*n, 3)`
-/

namespace A006566.P14740310256823873685
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 * n) 3

end

end A006566.P14740310256823873685

namespace A006566

/-- `C(3*n, 3)` -/
def P14740310256823873685.Spec : Prop :=
  ∀ n, (P14740310256823873685.a n : ℤ) = A006566 n

end A006566

/-! ## A006566.P672041909453409632

`ogf((x+16x^2+10x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A006566.P672041909453409632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 16, 10] [1, -4, 6, -4, 1] n

end

end A006566.P672041909453409632

namespace A006566

/-- `ogf((x+16x^2+10x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P672041909453409632.Spec : Prop :=
  ∀ n, P672041909453409632.a n = A006566 n

/-- Found by the tactic `generating_function`. -/
theorem P672041909453409632.correct : P672041909453409632.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006566, Nat.add_sub_cancel, A006566.P672041909453409632.a, A006566.P13353886380037678795.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A006566

/-! ## A006566.P17333395099923373687

`n*(3*n-1)*(3*n-2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A006566.P17333395099923373687
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((3 * n : ℤ) - 1) * ((3 * n : ℤ) - 2) : ℚ) / 2

end

end A006566.P17333395099923373687

namespace A006566

/-- `n*(3*n-1)*(3*n-2)/2` -/
def P17333395099923373687.Spec : Prop :=
  ∀ n, P17333395099923373687.a n = (A006566 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17333395099923373687.correct : P17333395099923373687.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A006566, Nat.add_sub_cancel, A006566.P17333395099923373687.a, A006566.P13353886380037678795.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A006566, Nat.add_sub_cancel, A006566.P17333395099923373687.a, A006566.P13353886380037678795.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A006566

/-! ## A006566.P13353886380037678795

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=20, a(3)=84`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006566

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P13353886380037678795.Spec : Prop :=
  ∀ n, P13353886380037678795.a n = A006566 n

theorem P13353886380037678795.correct : P13353886380037678795.Spec := by
  intro n
  simp only [A006566]

end A006566

/-! ## A006566.P1386253820804814711

`record[C(gcd(n%3, n), 3)]`
-/

namespace A006566.P1386253820804814711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.gcd (n % 3) n) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006566.P1386253820804814711

namespace A006566

/-- `record[C(gcd(n%3, n), 3)]` -/
def P1386253820804814711.Spec : Prop :=
  ∀ n, (P1386253820804814711.a n : ℤ) = A006566 n

end A006566

/-! ## A006566.P12146482372303546180

`∑[9+a(n-1)]*n` with `a(0)=1, a(1)=0`
-/

namespace A006566.P12146482372303546180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  9 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * n

end

end A006566.P12146482372303546180

namespace A006566

/-- `∑[9+a(n-1)]*n` -/
def P12146482372303546180.Spec : Prop :=
  ∀ n, (P12146482372303546180.a n : ℤ) = A006566 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12146482372303546180.correct : P12146482372303546180.Spec := by
  sequence_tactic Tactics.keepers_merged [A006566] [A006566.P12146482372303546180.f1, A006566.P12146482372303546180.a, A006566.P13353886380037678795.a] []

end A006566

/-! ## A006566.P13509084768268645030

`Δ[C(C(n, 2)+(1-n)², 2)]`
-/

namespace A006566.P13509084768268645030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((Nat.choose n 2 : ℤ) + (1 - (n : ℤ)) ^ 2).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A006566.P13509084768268645030

namespace A006566

/-- `Δ[C(C(n, 2)+(1-n)², 2)]` -/
def P13509084768268645030.Spec : Prop :=
  ∀ n, P13509084768268645030.a n = A006566 n

end A006566

/-! ## A006566.P12544010671078230171

`record[C(gcd(3, 1-n)-1+n, 3)]`
-/

namespace A006566.P12544010671078230171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((Int.gcd 3 (1 - (n : ℤ)) : ℤ) - 1 + (n : ℤ)).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006566.P12544010671078230171

namespace A006566

/-- `record[C(gcd(3, 1-n)-1+n, 3)]` -/
def P12544010671078230171.Spec : Prop :=
  ∀ n, (P12544010671078230171.a n : ℤ) = A006566 n

end A006566

/-! ## A006566.P3399939468685184834

`n*A117625(n)-n²`
-/

namespace A006566.P3399939468685184834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A117625 n - (n ^ 2 : ℤ)

end

end A006566.P3399939468685184834

namespace A006566

/-- `n*A117625(n)-n²` -/
def P3399939468685184834.Spec : Prop :=
  ∀ n, P3399939468685184834.a n = A006566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3399939468685184834.correct : P3399939468685184834.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006566] [A006566.P3399939468685184834.a, A006566.P13353886380037678795.a] [A117625, A117625.P16162906607060122270.a]

end A006566

/-! ## A006566.P17526586142694287132

`A329530(n)+A045991(n)`
-/

namespace A006566.P17526586142694287132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329530 n + A045991 n

end

end A006566.P17526586142694287132

namespace A006566

/-- `A329530(n)+A045991(n)` -/
def P17526586142694287132.Spec : Prop :=
  ∀ n, P17526586142694287132.a n = A006566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17526586142694287132.correct : P17526586142694287132.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006566] [A006566.P17526586142694287132.a, A006566.P13353886380037678795.a] [A045991, A045991.P16915764248010155243.a, A329530, A329530.P1955603069220622707.a]

end A006566

/-! ## A006566.P17024539548658554032

`A081583(n)-A081267(n)`
-/

namespace A006566.P17024539548658554032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081583 n - A081267 n

end

end A006566.P17024539548658554032

namespace A006566

/-- `A081583(n)-A081267(n)` -/
def P17024539548658554032.Spec : Prop :=
  ∀ n, P17024539548658554032.a n = A006566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17024539548658554032.correct : P17024539548658554032.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006566] [A006566.P17024539548658554032.a, A006566.P13353886380037678795.a] [A081267, A081267.P9406323780234199555.a, A081583, A081583.P4042158773291235052.a]

end A006566

/-! ## A006566.P10295551477107316989

`lcm(A000326(n), A329404(n))`
-/

namespace A006566.P10295551477107316989
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000326 n) (A329404 n)

end

end A006566.P10295551477107316989

namespace A006566

/-- `lcm(A000326(n), A329404(n))` -/
def P10295551477107316989.Spec : Prop :=
  ∀ n, (P10295551477107316989.a n : ℤ) = A006566 n

end A006566

/-! ## A006566.P5319906114944445208

`∑[A093485(n)]-A093485(n)`
-/

namespace A006566.P5319906114944445208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093485 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A093485 n

end

end A006566.P5319906114944445208

namespace A006566

/-- `∑[A093485(n)]-A093485(n)` -/
def P5319906114944445208.Spec : Prop :=
  ∀ n, P5319906114944445208.a n = A006566 n

end A006566

/-! ## A006566.P16635857001463597998

`A134171(n+1)+A051872(n)`
-/

namespace A006566.P16635857001463597998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134171 (n + 1) + A051872 n

end

end A006566.P16635857001463597998

namespace A006566

/-- `A134171(n+1)+A051872(n)` -/
def P16635857001463597998.Spec : Prop :=
  ∀ n, P16635857001463597998.a n = A006566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16635857001463597998.correct : P16635857001463597998.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006566] [A006566.P16635857001463597998.a, A006566.P13353886380037678795.a] [A051872, A051872.P14981514250328426150.a, A134171, A134171.P14887031206563154770.a]

end A006566

/-! ## A006566.P15948930006962106654

`A086605(n)-A134171(n+1)`
-/

namespace A006566.P15948930006962106654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086605 n - A134171 (n + 1)

end

end A006566.P15948930006962106654

namespace A006566

/-- `A086605(n)-A134171(n+1)` -/
def P15948930006962106654.Spec : Prop :=
  ∀ n, P15948930006962106654.a n = A006566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15948930006962106654.correct : P15948930006962106654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006566] [A006566.P15948930006962106654.a, A006566.P13353886380037678795.a] [A086605, A086605.P4140281209324293466.a, A134171, A134171.P14887031206563154770.a]

end A006566

/-! ## A006566.P2044970443758794088

`2*A051673(n)-A000292(n)`
-/

namespace A006566.P2044970443758794088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051673 n - A000292 n

end

end A006566.P2044970443758794088

namespace A006566

/-- `2*A051673(n)-A000292(n)` -/
def P2044970443758794088.Spec : Prop :=
  ∀ n, P2044970443758794088.a n = A006566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2044970443758794088.correct : P2044970443758794088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006566] [A006566.P2044970443758794088.a, A006566.P13353886380037678795.a] [A000292, A000292.P18322089543142633594.a, A051673, A051673.P2146519150277777514.a]

end A006566

/-! ## A006566.P14670798001794751535

`n*A062741(n)-A049450(n)`
-/

namespace A006566.P14670798001794751535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A062741 n - A049450 n

end

end A006566.P14670798001794751535

namespace A006566

/-- `n*A062741(n)-A049450(n)` -/
def P14670798001794751535.Spec : Prop :=
  ∀ n, P14670798001794751535.a n = A006566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14670798001794751535.correct : P14670798001794751535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006566] [A006566.P14670798001794751535.a, A006566.P13353886380037678795.a] [A049450, A049450.P1815257678583562472.a, A062741, A062741.P8795457046949095258.a]

end A006566

/-! ## A006566.P4635163065659425751

`A000578(n)+A262000(n)-A000384(n)`
-/

namespace A006566.P4635163065659425751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n + (A262000 n - A000384 n)

end

end A006566.P4635163065659425751

namespace A006566

/-- `A000578(n)+A262000(n)-A000384(n)` -/
def P4635163065659425751.Spec : Prop :=
  ∀ n, P4635163065659425751.a n = A006566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4635163065659425751.correct : P4635163065659425751.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006566] [A006566.P4635163065659425751.a, A006566.P13353886380037678795.a] [A000384, A000384.P5392390561999168282.a, A000578, A000578.P12162961755414704816.a, A262000, A262000.P9398281205895535941.a]

end A006566

/-! ## A006566.P4277003692671796175

`A051673(n)+A262000(n)-A000447(n)`
-/

namespace A006566.P4277003692671796175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051673 n + (A262000 n - A000447 n)

end

end A006566.P4277003692671796175

namespace A006566

/-- `A051673(n)+A262000(n)-A000447(n)` -/
def P4277003692671796175.Spec : Prop :=
  ∀ n, P4277003692671796175.a n = A006566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4277003692671796175.correct : P4277003692671796175.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006566] [A006566.P4277003692671796175.a, A006566.P13353886380037678795.a] [A000447, A000447.P17250821094733215500.a, A051673, A051673.P2146519150277777514.a, A262000, A262000.P9398281205895535941.a]

end A006566

/-! ## A006566.P2574332827368145852

`A262000(n)+A329530(n)-A006597(n)`
-/

namespace A006566.P2574332827368145852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262000 n + (A329530 n - A006597 n)

end

end A006566.P2574332827368145852

namespace A006566

/-- `A262000(n)+A329530(n)-A006597(n)` -/
def P2574332827368145852.Spec : Prop :=
  ∀ n, P2574332827368145852.a n = A006566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2574332827368145852.correct : P2574332827368145852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006566] [A006566.P2574332827368145852.a, A006566.P13353886380037678795.a] [A006597, A006597.P2209000041902773856.a, A262000, A262000.P9398281205895535941.a, A329530, A329530.P1955603069220622707.a]

end A006566

/-!
# A006567: Emirps (primes whose reversal is a different prime).

The programs for A006567, there is no canonical definition to state claims against.
-/

/-! ## A006567.P468245066529861584

`∩[A085869(n+1), A334321(n+1)]`
-/

namespace A006567.P468245066529861584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085869 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334321 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006567.P468245066529861584

/-! ## A006567.P468436783407241374

`∩[A095179(n+1), A334321(n+1)]`
-/

namespace A006567.P468436783407241374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334321 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A006567.P468436783407241374

/-! ## A006567.P4313205579305834081

`A000040(A156793(1+n))`
-/

namespace A006567.P4313205579305834081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A156793 (1 + n)).toNat

end

end A006567.P4313205579305834081

/-! ## A006567.P13020870808386037262

`A006093(A156793(n+1))+1`
-/

namespace A006567.P13020870808386037262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A156793 (n + 1)).toNat + 1

end

end A006567.P13020870808386037262

/-! ## A006567.P2987706592758410391

`A008578(A156793(n+1)+1)`
-/

namespace A006567.P2987706592758410391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A156793 (n + 1) + 1).toNat

end

end A006567.P2987706592758410391

/-! ## A006567.P2341453420792261183

`p?[A068893(n+1)]`
-/

namespace A006567.P2341453420792261183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068893 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A006567.P2341453420792261183

/-! ## A006567.P13167877396735220021

`p?[A109019(n+1)]`
-/

namespace A006567.P13167877396735220021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109019 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A006567.P13167877396735220021

/-! ## A006567.P499503387671488168

`p?[A350867(n+1)]`
-/

namespace A006567.P499503387671488168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350867 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A006567.P499503387671488168

/-! ## A006567.P3227520122341758809

`A162753(2*A156793(n+1))`
-/

namespace A006567.P3227520122341758809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162753 (2 * A156793 (n + 1)).toNat

end

end A006567.P3227520122341758809

/-! ## A006567.P13326981489431877293

`filter[A068893(n+1), A010051(#)]`
-/

namespace A006567.P13326981489431877293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068893 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A006567.P13326981489431877293

/-! ## A006567.P14915788425617813179

`filter[A109019(n+1), A010051(#)]`
-/

namespace A006567.P14915788425617813179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109019 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A006567.P14915788425617813179

/-! ## A006567.P564506707606872163

`filter[A350867(n+1), A010051(#)]`
-/

namespace A006567.P564506707606872163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350867 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A006567.P564506707606872163

/-! ## A006567.P14183421016593346310

`filter[A068893(n+1), A323152(#)]`
-/

namespace A006567.P14183421016593346310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068893 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A006567.P14183421016593346310

/-! ## A006567.P12984835511544813957

`filter[A068893(n+1), A323153(#)]`
-/

namespace A006567.P12984835511544813957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068893 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A006567.P12984835511544813957

/-! ## A006567.P12807543016628160312

`filter[A068893(n+1), A353787(#)]`
-/

namespace A006567.P12807543016628160312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068893 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353787 (f1 j).toNat = 1) n)

end

end A006567.P12807543016628160312

/-! ## A006567.P13400006670173713237

`filter[A068893(n+1), A353817(#)]`
-/

namespace A006567.P13400006670173713237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068893 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353817 (f1 j).toNat = 1) n)

end

end A006567.P13400006670173713237

/-! ## A006567.P10732615896565168584

`filter[A109019(n+1), A323152(#)]`
-/

namespace A006567.P10732615896565168584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109019 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A006567.P10732615896565168584

/-! ## A006567.P8439798686055402272

`filter[A109019(n+1), A323153(#)]`
-/

namespace A006567.P8439798686055402272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109019 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A006567.P8439798686055402272

/-! ## A006567.P6791587272810366325

`filter[A109019(n+1), A353817(#)]`
-/

namespace A006567.P6791587272810366325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109019 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353817 (f1 j).toNat = 1) n)

end

end A006567.P6791587272810366325

/-! ## A006567.P5689368412851739439

`filter[A350867(n+1), A323152(#)]`
-/

namespace A006567.P5689368412851739439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350867 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A006567.P5689368412851739439

/-!
# A006568: Denominators of generalized Bernoulli numbers.

The programs for A006568, there is no canonical definition to state claims against.
-/

/-! ## A006568.P12343434112925357511

`A000034(A002583(n))*A224085(n)`
-/

namespace A006568.P12343434112925357511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A002583 n).toNat * A224085 n

end

end A006568.P12343434112925357511

/-! ## A006568.P17791024503092011161

`A020639(A001472(n))*A224085(n)`
-/

namespace A006568.P17791024503092011161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A001472 n).toNat * A224085 n

end

end A006568.P17791024503092011161

/-! ## A006568.P13326109110691912279

`A020639(A053498(n))*A224085(n)`
-/

namespace A006568.P13326109110691912279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A053498 n).toNat * A224085 n

end

end A006568.P13326109110691912279

/-! ## A006568.P4151090474522299589

`A224085(n)*A227481(A000079(n))`
-/

namespace A006568.P4151090474522299589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224085 n * A227481 (A000079 n).toNat

end

end A006568.P4151090474522299589

/-! ## A006568.P1840400046668335287

`A020639(A264868(n+1))*A224085(n)`
-/

namespace A006568.P1840400046668335287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A264868 (n + 1)).toNat * A224085 n

end

end A006568.P1840400046668335287

/-!
# A006570: From trees with valency <= 3.

The programs for A006570, there is no canonical definition to state claims against.
-/

/-! ## A006570.P7870380339912245357

`A214701(A149938(n))`
-/

namespace A006570.P7870380339912245357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214701 (A149938 n).toNat

end

end A006570.P7870380339912245357

/-! ## A006570.P720898102014607107

`∑[A008617(A216508(n))]`
-/

namespace A006570.P720898102014607107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008617 (A216508 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006570.P720898102014607107

/-! ## A006570.P3334772426480209143

`A220658(A083424(n))-char[4]`
-/

namespace A006570.P3334772426480209143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220658 (A083424 n).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A006570.P3334772426480209143

/-!
# A006571: Expansion of q*Product_{k>=1} (1-q^k)^2*(1-q^(11*k))^2.

The programs for A006571, there is no canonical definition to state claims against.
-/

/-! ## A006571.P15855923307311462829

`A226075(2*(n+1))+A226075(n+1)`
-/

namespace A006571.P15855923307311462829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226075 (2 * (n + 1)) + A226075 (n + 1)

end

end A006571.P15855923307311462829

/-! ## A006571.P4898917131646984719

`∑{#}[n, A030200(#)*A030200(n-#)]`
-/

namespace A006571.P4898917131646984719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A030200 k * A030200 (n - k)

end

end A006571.P4898917131646984719

/-! ## A006571.P15122464345277755928

`A378125(∑[n]+n)`
-/

namespace A006571.P15122464345277755928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378125 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A006571.P15122464345277755928

/-! ## A006571.P3361646366446866896

`A002107(n^A068045(n))`
-/

namespace A006571.P3361646366446866896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002107 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A068045 n : ℤ))).toNat

end

end A006571.P3361646366446866896

/-!
# A006572: Numerators of an asymptotic expansion for the number of forests on n nodes (A001858).

The programs for A006572, there is no canonical definition to state claims against.
-/

/-! ## A006572.P9053310664851889721

`A003418(n)-A146433(A006573(n))`
-/

namespace A006572.P9053310664851889721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 n - A146433 (A006573 n).toNat

end

end A006572.P9053310664851889721

/-! ## A006572.P8391953464706568248

`A000142(n)-A312209(A120053(n))`
-/

namespace A006572.P8391953464706568248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A312209 (A120053 n).toNat

end

end A006572.P8391953464706568248

/-!
# A006573: Denominators of an asymptotic expansion for the number of forests on n nodes (A001858).

The programs for A006573, there is no canonical definition to state claims against.
-/

/-! ## A006573.P10308353028904511069

`A000010(∏[A000010(n+1)]*A273104(3*n+2))`
-/

namespace A006573.P10308353028904511069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 ((∏ j ∈ Finset.range (n + 1), f1 j) * A273104 (3 * n + 2)).toNat

end

end A006573.P10308353028904511069

/-! ## A006573.P13230227796951271875

`A056061(A149930(n))`
-/

namespace A006573.P13230227796951271875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056061 (A149930 n).toNat

end

end A006573.P13230227796951271875

/-! ## A006573.P6153253295977963080

`A000010(∏[A077462(n)!])`
-/

namespace A006573.P6153253295977963080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A077462 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A006573.P6153253295977963080

/-! ## A006573.P16238483531894843838

`A293482(∏[A077462(n)!])`
-/

namespace A006573.P16238483531894843838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A077462 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293482 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A006573.P16238483531894843838

/-!
# A006574: Number of domino n-tuples.

The programs for A006574, there is no canonical definition to state claims against.
-/

/-! ## A006574.P10981276345777606732

`Δ[round(60^(n/4))]`
-/

namespace A006574.P10981276345777606732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((60 : ℝ) ^ ((n : ℚ) / 4 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A006574.P10981276345777606732

/-!
# A006575: Number of primitive (aperiodic, or Lyndon) asymmetric rhythm cycles: ones having no nontrivial shift automorphism.

The programs for A006575, there is no canonical definition to state claims against.
-/

/-! ## A006575.P3716627962295763189

`A115114(n+1)-A115116(n+1)`
-/

namespace A006575.P3716627962295763189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115114 (n + 1) - A115116 (n + 1)

end

end A006575.P3716627962295763189

/-! ## A006575.P18061829603486618012

`A000007(n)+2*A136704(n+1)`
-/

namespace A006575.P18061829603486618012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + 2 * A136704 (n + 1)

end

end A006575.P18061829603486618012

/-! ## A006575.P9283041264778046491

`2*A136704(n+1)-T(A124897(n+1)-3, col(n))` with `a(0)=1`
-/

namespace A006575.P9283041264778046491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A136704 (n + 1) - SequenceMachineLib.triAt a (A124897 (n + 1) - 3) (SequenceMachineLib.triCol n : ℤ)

end

end A006575.P9283041264778046491

/-! ## A006575.P2501296228114625353

`A296992(A000040(n+4))+2*A136704(n+1)`
-/

namespace A006575.P2501296228114625353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296992 (A000040 (n + 4)).toNat + 2 * A136704 (n + 1)

end

end A006575.P2501296228114625353

/-! ## A006575.P7191474532658539360

`A002075(n+1)+A046209(n+1)-A000007(n)`
-/

namespace A006575.P7191474532658539360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002075 (n + 1) + (A046209 (n + 1) - A000007 n)

end

end A006575.P7191474532658539360

/-! ## A006575.P5759376639923851528

`A002075(n+1)-A046209(n+1)*A057428(n)`
-/

namespace A006575.P5759376639923851528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002075 (n + 1) - A046209 (n + 1) * A057428 n

end

end A006575.P5759376639923851528

/-! ## A006575.P11608205054996816342

`A002075(n+1)+A046209(n+1)%A027376(n)`
-/

namespace A006575.P11608205054996816342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002075 (n + 1) + Int.tmod (A046209 (n + 1)) (A027376 n)

end

end A006575.P11608205054996816342

/-! ## A006575.P10058039464529231576

`A027376(n+1)-A133267(n+1)`
-/

namespace A006575.P10058039464529231576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027376 (n + 1) - A133267 (n + 1)

end

end A006575.P10058039464529231576

/-!
# A006576: Primitive repfigit numbers.

The programs for A006576, there is no canonical definition to state claims against.
-/

/-! ## A006576.P3046332781670628284

`A007629(lt[A003269(n+2), A257506(n+1)])`
-/

namespace A006576.P3046332781670628284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257506 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007629 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A006576.P3046332781670628284

/-! ## A006576.P16474830307084344060

`A007629(∑[A110123(n+1)^A251751(n)])`
-/

namespace A006576.P16474830307084344060
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110123 (n + 1) : ℚ) ^ (A251751 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007629 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A006576.P16474830307084344060

/-!
# A006577: Number of halving and tripling steps to reach 1 in '3x+1' problem, or -1 if 1 is never reached.

The programs for A006577, there is no canonical definition to state claims against.
-/

/-! ## A006577.P10997673030535336928

`A008908(n+1)-1`
-/

namespace A006577.P10997673030535336928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008908 (n + 1) - 1

end

end A006577.P10997673030535336928

/-! ## A006577.P10151568698528898363

`ceil(log2(n+1)+A006667(n+1)*log2(6))`
-/

namespace A006577.P10151568698528898363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (n + 1 : ℝ) + (A006667 (n + 1) : ℝ) * Real.logb 2 (6 : ℝ)⌉

end

end A006577.P10151568698528898363

/-! ## A006577.P16499052620352016083

`A006666(n+1)+A006667(n+1)`
-/

namespace A006577.P16499052620352016083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006666 (n + 1) + A006667 (n + 1)

end

end A006577.P16499052620352016083

/-! ## A006577.P7555917987143833544

`A135282(n+1)+A208981(n+1)`
-/

namespace A006577.P7555917987143833544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135282 (n + 1) + A208981 (n + 1)

end

end A006577.P7555917987143833544

/-! ## A006577.P1947943795771988275

`A058261(n)/(1+n)`
-/

namespace A006577.P1947943795771988275
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A058261 n : ℚ) / (1 + n : ℚ)

end

end A006577.P1947943795771988275

/-! ## A006577.P989894322745521800

`floor(log2(A125711(n+1)))`
-/

namespace A006577.P989894322745521800
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A125711 (n + 1)).toNat

end

end A006577.P989894322745521800

/-! ## A006577.P12690372903809746704

`floor(log2(A221468(n+1)))`
-/

namespace A006577.P12690372903809746704
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A221468 (n + 1)).toNat

end

end A006577.P12690372903809746704

/-! ## A006577.P10866213275970865521

`A023443(A008908(n+1))`
-/

namespace A006577.P10866213275970865521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A008908 (n + 1)).toNat

end

end A006577.P10866213275970865521

/-! ## A006577.P3522342736505012922

`∑[A153330(A028310(n))]-1`
-/

namespace A006577.P3522342736505012922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153330 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A006577.P3522342736505012922

/-! ## A006577.P11643689915055878227

`A023444(A008908(n+1)+1)`
-/

namespace A006577.P11643689915055878227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A008908 (n + 1) + 1).toNat

end

end A006577.P11643689915055878227

/-! ## A006577.P6767879041821750266

`A289207(A008908(n+1)+1)`
-/

namespace A006577.P6767879041821750266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A008908 (n + 1) + 1).toNat

end

end A006577.P6767879041821750266

/-! ## A006577.P10009966088289696583

`A139399(n+1)+A130130(n)`
-/

namespace A006577.P10009966088289696583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139399 (n + 1) + A130130 n

end

end A006577.P10009966088289696583

/-! ## A006577.P58620918280702152

`A222597(n+1)+A076228(n+1)`
-/

namespace A006577.P58620918280702152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222597 (n + 1) + A076228 (n + 1)

end

end A006577.P58620918280702152

/-! ## A006577.P9068035067489133400

`A222641(n+1)+A220421(n+1)`
-/

namespace A006577.P9068035067489133400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222641 (n + 1) + A220421 (n + 1)

end

end A006577.P9068035067489133400

/-! ## A006577.P15883724246900803684

`A139399(n+1)+A158799(n)-1`
-/

namespace A006577.P15883724246900803684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139399 (n + 1) + (A158799 n - 1)

end

end A006577.P15883724246900803684

/-! ## A006577.P6161877870180951758

`∑[A153330(n+1)]-A153330(n+1)`
-/

namespace A006577.P6161877870180951758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153330 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A153330 (n + 1)

end

end A006577.P6161877870180951758

/-! ## A006577.P9724369439617913482

`A006666(n+1)+A078719(n+1)-1`
-/

namespace A006577.P9724369439617913482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006666 (n + 1) + (A078719 (n + 1) - 1)

end

end A006577.P9724369439617913482

/-! ## A006577.P15716940189285495479

`A076228(n+1)+A213204(n+1)-1`
-/

namespace A006577.P15716940189285495479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076228 (n + 1) + (A213204 (n + 1) - 1)

end

end A006577.P15716940189285495479

/-! ## A006577.P16184506451318712713

`A087225(n+1)+A222641(n+1)-1`
-/

namespace A006577.P16184506451318712713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087225 (n + 1) + (A222641 (n + 1) - 1)

end

end A006577.P16184506451318712713

/-! ## A006577.P13948290750711901597

`A006667(n+1)+A064433(n+2)-1`
-/

namespace A006577.P13948290750711901597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006667 (n + 1) + (A064433 (n + 2) - 1)

end

end A006577.P13948290750711901597

/-!
# A006578: Triangular numbers plus quarter squares: n*(n+1)/2 + floor(n^2/4) (i.e., A000217(n) + A002620(n)).

The programs for A006578, the canonical program `A006578.P1959475043781476166` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006578 has offset 0).

The definition of A006578 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n+1)/2+floor(n²/4)` (program `A006578.P12178988065684166753`, by `A006578.P12178988065684166753.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006578.P12178988065684166753

`n*(n+1)/2+floor(n²/4)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A006578.P12178988065684166753
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n + 1) : ℚ) / 2 + (⌊(n ^ 2 : ℚ) / 4⌋ : ℚ)

end

end A006578.P12178988065684166753

namespace A006578

/-- `n*(n+1)/2+floor(n²/4)` -/
def P12178988065684166753.Spec : Prop :=
  ∀ n, P12178988065684166753.a n = (A006578 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12178988065684166753.correct : P12178988065684166753.Spec := by
  intro n
  simp only [A006578, Nat.add_sub_cancel, A006578.P12178988065684166753.a, A006578.P1959475043781476166.a, A000217, A000217.P10269402890581615239.a, A002620, A002620.P9002536657626793813.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A006578

/-! ## A006578.P7574035985678529474

`(3*n²+2*n-n%2)/4`
-/

namespace A006578.P7574035985678529474
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * n ^ 2 + 2 * n : ℤ) - ((n % 2 : ℕ) : ℤ) : ℚ) / 4

end

end A006578.P7574035985678529474

namespace A006578

/-- `(3*n²+2*n-n%2)/4` -/
def P7574035985678529474.Spec : Prop :=
  ∀ n, P7574035985678529474.a n = (A006578 n : ℚ)

end A006578

/-! ## A006578.P13301556995016682459

`a(n-1)+a(n-2)-a(n-3)+3` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A006578.P13301556995016682459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4] fun n a =>
  a (n - 1) + a (n - 2) - a (n - 3) + 3

end

end A006578.P13301556995016682459

namespace A006578

/-- `a(n-1)+a(n-2)-a(n-3)+3` -/
def P13301556995016682459.Spec : Prop :=
  ∀ n, P13301556995016682459.a n = A006578 n

end A006578

/-! ## A006578.P1959475043781476166

`A000217(n)+A002620(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A006578

/-- `A000217(n)+A002620(n)` -/
def P1959475043781476166.Spec : Prop :=
  ∀ n, P1959475043781476166.a n = A006578 n

theorem P1959475043781476166.correct : P1959475043781476166.Spec := by
  intro n
  simp only [A006578]

end A006578

/-! ## A006578.P5044154520231625638

`(A002378(n)/2+A035608(n))/2`
-/

namespace A006578.P5044154520231625638
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A002378 n : ℚ) / 2 + (A035608 n : ℚ)) / 2

end

end A006578.P5044154520231625638

namespace A006578

/-- `(A002378(n)/2+A035608(n))/2` -/
def P5044154520231625638.Spec : Prop :=
  ∀ n, P5044154520231625638.a n = (A006578 n : ℚ)

end A006578

/-! ## A006578.P12797966312068078029

`∑[∑[gcd(2, n)]-2]`
-/

namespace A006578.P12797966312068078029
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006578.P12797966312068078029

namespace A006578

/-- `∑[∑[gcd(2, n)]-2]` -/
def P12797966312068078029.Spec : Prop :=
  ∀ n, P12797966312068078029.a n = A006578 n

end A006578

/-! ## A006578.P3841127145646939542

`∑[comp[2+lcm(n, 3)]]`
-/

namespace A006578.P3841127145646939542
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + Nat.lcm n 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006578.P3841127145646939542

namespace A006578

/-- `∑[comp[2+lcm(n, 3)]]` -/
def P3841127145646939542.Spec : Prop :=
  ∀ n, (P3841127145646939542.a n : ℤ) = A006578 n

end A006578

/-! ## A006578.P3228607516920342104

`∑[∑[∑{d}[n, round(1/#)]]]`
-/

namespace A006578.P3228607516920342104
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), SequenceMachineLib.roundAway (1 / (d : ℚ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006578.P3228607516920342104

namespace A006578

/-- `∑[∑[∑{d}[n, round(1/#)]]]` -/
def P3228607516920342104.Spec : Prop :=
  ∀ n, P3228607516920342104.a n = A006578 n

end A006578

/-! ## A006578.P6165912854521951293

`∑[and(3*n, -2)]/2`
-/

namespace A006578.P6165912854521951293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (3 * n : ℤ) (-2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A006578.P6165912854521951293

namespace A006578

/-- `∑[and(3*n, -2)]/2` -/
def P6165912854521951293.Spec : Prop :=
  ∀ n, P6165912854521951293.a n = (A006578 n : ℚ)

end A006578

/-! ## A006578.P6735196198191380890

`∑[a(n-2)+3]` with `a(0)=0, a(1)=1`
-/

namespace A006578.P6735196198191380890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 2) + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006578.P6735196198191380890

namespace A006578

/-- `∑[a(n-2)+3]` -/
def P6735196198191380890.Spec : Prop :=
  ∀ n, (P6735196198191380890.a n : ℤ) = A006578 n

end A006578

/-! ## A006578.P6692153939023250808

`∑[∑[C(2, a(n-1))]]` with `a(0)=0`
-/

namespace A006578.P6692153939023250808
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  Nat.choose 2 (f2 (n - 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006578.P6692153939023250808

namespace A006578

/-- `∑[∑[C(2, a(n-1))]]` -/
def P6692153939023250808.Spec : Prop :=
  ∀ n, (P6692153939023250808.a n : ℤ) = A006578 n

end A006578

/-! ## A006578.P10948661184384108287

`∑[or(1, 3*n)-1]/2`
-/

namespace A006578.P10948661184384108287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (3 * n) : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A006578.P10948661184384108287

namespace A006578

/-- `∑[or(1, 3*n)-1]/2` -/
def P10948661184384108287.Spec : Prop :=
  ∀ n, P10948661184384108287.a n = (A006578 n : ℚ)

end A006578

/-! ## A006578.P9747962017968964743

`∑[∑[3-a(n-1)]]` with `a(0)=0, a(1)=1`
-/

namespace A006578.P9747962017968964743
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  3 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006578.P9747962017968964743

namespace A006578

/-- `∑[∑[3-a(n-1)]]` -/
def P9747962017968964743.Spec : Prop :=
  ∀ n, P9747962017968964743.a n = A006578 n

end A006578

/-! ## A006578.P9480774262529194311

`∑[2*n]-∑[∑[n%2]]`
-/

namespace A006578.P9480774262529194311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A006578.P9480774262529194311

namespace A006578

/-- `∑[2*n]-∑[∑[n%2]]` -/
def P9480774262529194311.Spec : Prop :=
  ∀ n, P9480774262529194311.a n = A006578 n

end A006578

/-! ## A006578.P8909871610783234886

`∑[2*n]-∑[∑[and(1, n)]]`
-/

namespace A006578.P8909871610783234886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A006578.P8909871610783234886

namespace A006578

/-- `∑[2*n]-∑[∑[and(1, n)]]` -/
def P8909871610783234886.Spec : Prop :=
  ∀ n, P8909871610783234886.a n = A006578 n

end A006578

/-! ## A006578.P313561534377644953

`∑[∑[∑[ogf((x+2x^2)/(1+x))]]]`
-/

namespace A006578.P313561534377644953
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2] [1, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006578.P313561534377644953

namespace A006578

/-- `∑[∑[∑[ogf((x+2x^2)/(1+x))]]]` -/
def P313561534377644953.Spec : Prop :=
  ∀ n, P313561534377644953.a n = A006578 n

end A006578

/-! ## A006578.P13804962778287842267

`ogf((x+2x^2)/(1-2x+2x^3-x^4))`
-/

namespace A006578.P13804962778287842267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2] [1, -2, 0, 2, -1] n

end

end A006578.P13804962778287842267

namespace A006578

/-- `ogf((x+2x^2)/(1-2x+2x^3-x^4))` -/
def P13804962778287842267.Spec : Prop :=
  ∀ n, P13804962778287842267.a n = A006578 n

end A006578

/-! ## A006578.P10807831532088784645

`floor(C(n+1, 2)+(n/2)²)`
-/

namespace A006578.P10807831532088784645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (n + 1) 2 : ℚ) + ((n : ℚ) / 2) ^ 2⌋

end

end A006578.P10807831532088784645

namespace A006578

/-- `floor(C(n+1, 2)+(n/2)²)` -/
def P10807831532088784645.Spec : Prop :=
  ∀ n, P10807831532088784645.a n = A006578 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10807831532088784645.correct : P10807831532088784645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006578] [A006578.P10807831532088784645.a, A006578.P1959475043781476166.a] [A000217, A000217.P10269402890581615239.a, A002620, A002620.P9002536657626793813.a]

end A006578

/-! ## A006578.P13860602671779328509

`a(n-2)+3*n-2` with `a(0)=0, a(1)=1`
-/

namespace A006578.P13860602671779328509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + (3 * n : ℤ) - 2

end

end A006578.P13860602671779328509

namespace A006578

/-- `a(n-2)+3*n-2` -/
def P13860602671779328509.Spec : Prop :=
  ∀ n, P13860602671779328509.a n = A006578 n

end A006578

/-!
# A006579: a(n) = Sum_{k=1..n-1} gcd(n,k).

The programs for A006579, the canonical program `A006579.P11579705556022959308` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006579 has offset 1).

The definition of A006579 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n-1, gcd(n+1, #+1)]` (program `A006579.P11579705556022959308`, by `A006579.P11579705556022959308.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006579.P17134374714227435969

`A018804(n+1)-(n+1)`
-/

namespace A006579.P17134374714227435969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018804 (n + 1) - (n + 1 : ℤ)

end

end A006579.P17134374714227435969

namespace A006579

/-- `A018804(n+1)-(n+1)` -/
def P17134374714227435969.Spec : Prop :=
  ∀ n, P17134374714227435969.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P11579705556022959308

`∑{#}[n-1, gcd(n+1, #+1)]`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006579

/-- `∑{#}[n-1, gcd(n+1, #+1)]` -/
def P11579705556022959308.Spec : Prop :=
  ∀ n, (P11579705556022959308.a n : ℤ) = A006579 (n + 1)

theorem P11579705556022959308.correct : P11579705556022959308.Spec := by
  intro n
  simp only [A006579, Nat.add_sub_cancel]

end A006579

/-! ## A006579.P12032424147704884455

`A268631(1+n)+n`
-/

namespace A006579.P12032424147704884455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268631 (1 + n) + (n : ℤ)

end

end A006579.P12032424147704884455

namespace A006579

/-- `A268631(1+n)+n` -/
def P12032424147704884455.Spec : Prop :=
  ∀ n, P12032424147704884455.a n = A006579 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12032424147704884455.correct : P12032424147704884455.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006579] [A006579.P12032424147704884455.a, A006579.P11579705556022959308.f1, A006579.P11579705556022959308.a] [A268631, A268631.P11656545596258421338.a]

end A006579

/-! ## A006579.P14272192094436657399

`round(Δ[A134506(n)]/4)`
-/

namespace A006579.P14272192094436657399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134506 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((f1 (n + 1) - f1 n : ℚ) / 4)

end

end A006579.P14272192094436657399

namespace A006579

/-- `round(Δ[A134506(n)]/4)` -/
def P14272192094436657399.Spec : Prop :=
  ∀ n, P14272192094436657399.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P1794598553160813575

`∑[Δ[A209295(n)]-2]`
-/

namespace A006579.P1794598553160813575
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209295 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006579.P1794598553160813575

namespace A006579

/-- `∑[Δ[A209295(n)]-2]` -/
def P1794598553160813575.Spec : Prop :=
  ∀ n, P1794598553160813575.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P8603992391944064770

`floor((A344598(n+1)-n)/2)`
-/

namespace A006579.P8603992391944064770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A344598 (n + 1) - (n : ℤ) : ℚ) / 2⌋

end

end A006579.P8603992391944064770

namespace A006579

/-- `floor((A344598(n+1)-n)/2)` -/
def P8603992391944064770.Spec : Prop :=
  ∀ n, P8603992391944064770.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P5285056156514107975

`∑[2*n]-A344485(n+1)`
-/

namespace A006579.P5285056156514107975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A344485 (n + 1)

end

end A006579.P5285056156514107975

namespace A006579

/-- `∑[2*n]-A344485(n+1)` -/
def P5285056156514107975.Spec : Prop :=
  ∀ n, P5285056156514107975.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P10331478810663612854

`Δ[A209981(n)/32]-(1+n)`
-/

namespace A006579.P10331478810663612854
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209981 n : ℚ) / 32

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (1 + n : ℚ)

end

end A006579.P10331478810663612854

namespace A006579

/-- `Δ[A209981(n)/32]-(1+n)` -/
def P10331478810663612854.Spec : Prop :=
  ∀ n, P10331478810663612854.a n = (A006579 (n + 1) : ℚ)

end A006579

/-! ## A006579.P14896759958057434815

`A209295(n+1)-2*(n+1)`
-/

namespace A006579.P14896759958057434815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209295 (n + 1) - (2 * (n + 1) : ℤ)

end

end A006579.P14896759958057434815

namespace A006579

/-- `A209295(n+1)-2*(n+1)` -/
def P14896759958057434815.Spec : Prop :=
  ∀ n, P14896759958057434815.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P7132133241691976671

`∑{d}[n+1, (#-1)*A000010((n+1)/#)]`
-/

namespace A006579.P7132133241691976671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((d : ℤ) - 1) * A000010 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A006579.P7132133241691976671

namespace A006579

/-- `∑{d}[n+1, (#-1)*A000010((n+1)/#)]` -/
def P7132133241691976671.Spec : Prop :=
  ∀ n, P7132133241691976671.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P8779893036843170906

`A106474(n)-A368736(n+1)`
-/

namespace A006579.P8779893036843170906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106474 n - A368736 (n + 1)

end

end A006579.P8779893036843170906

namespace A006579

/-- `A106474(n)-A368736(n+1)` -/
def P8779893036843170906.Spec : Prop :=
  ∀ n, P8779893036843170906.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P9142859216572950741

`A396514(n+1)+A001065(n+1)`
-/

namespace A006579.P9142859216572950741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396514 (n + 1) + A001065 (n + 1)

end

end A006579.P9142859216572950741

namespace A006579

/-- `A396514(n+1)+A001065(n+1)` -/
def P9142859216572950741.Spec : Prop :=
  ∀ n, P9142859216572950741.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P5479355334222555665

`A344598(n+1)%A018804(n+1)`
-/

namespace A006579.P5479355334222555665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A344598 (n + 1)) (A018804 (n + 1))

end

end A006579.P5479355334222555665

namespace A006579

/-- `A344598(n+1)%A018804(n+1)` -/
def P5479355334222555665.Spec : Prop :=
  ∀ n, P5479355334222555665.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P4648038168088317175

`(n+1)²+A000217(n)-A382069(n+1)`
-/

namespace A006579.P4648038168088317175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) + (A000217 n - A382069 (n + 1))

end

end A006579.P4648038168088317175

namespace A006579

/-- `(n+1)²+A000217(n)-A382069(n+1)` -/
def P4648038168088317175.Spec : Prop :=
  ∀ n, P4648038168088317175.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P12758128891644979776

`∑{d}[n+1, A007431(#)*A065608((n+1)/#)]`
-/

namespace A006579.P12758128891644979776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007431 d * A065608 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A006579.P12758128891644979776

namespace A006579

/-- `∑{d}[n+1, A007431(#)*A065608((n+1)/#)]` -/
def P12758128891644979776.Spec : Prop :=
  ∀ n, P12758128891644979776.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P8226622967294906336

`∑{d}[n+1, A007427(#)*A069914((n+1)/#)]`
-/

namespace A006579.P8226622967294906336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A069914 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A006579.P8226622967294906336

namespace A006579

/-- `∑{d}[n+1, A007427(#)*A069914((n+1)/#)]` -/
def P8226622967294906336.Spec : Prop :=
  ∀ n, P8226622967294906336.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P7591762119532536100

`∑{d}[n+1, A007432(#)*A069913((n+1)/#)]`
-/

namespace A006579.P7591762119532536100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007432 d * A069913 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A006579.P7591762119532536100

namespace A006579

/-- `∑{d}[n+1, A007432(#)*A069913((n+1)/#)]` -/
def P7591762119532536100.Spec : Prop :=
  ∀ n, P7591762119532536100.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P4688309820522737619

`∑{d}[n+1, A029578(#)*A062570((n+1)/#)]`
-/

namespace A006579.P4688309820522737619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A029578 d * A062570 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A006579.P4688309820522737619

namespace A006579

/-- `∑{d}[n+1, A029578(#)*A062570((n+1)/#)]` -/
def P4688309820522737619.Spec : Prop :=
  ∀ n, P4688309820522737619.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P3343379493749219813

`∑{d}[n+1, A008683(#)*A094471((n+1)/#)]`
-/

namespace A006579.P3343379493749219813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A094471 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A006579.P3343379493749219813

namespace A006579

/-- `∑{d}[n+1, A008683(#)*A094471((n+1)/#)]` -/
def P3343379493749219813.Spec : Prop :=
  ∀ n, P3343379493749219813.a n = A006579 (n + 1)

end A006579

/-! ## A006579.P13553847826301511397

`A000290(n+1)+A000217(n)-A382069(n+1)`
-/

namespace A006579.P13553847826301511397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (n + 1) + A000217 n - A382069 (n + 1)

end

end A006579.P13553847826301511397

namespace A006579

/-- `A000290(n+1)+A000217(n)-A382069(n+1)` -/
def P13553847826301511397.Spec : Prop :=
  ∀ n, P13553847826301511397.a n = A006579 (n + 1)

end A006579

/-!
# A006580: a(n) = Sum_{k=1..n-1} lcm(k,n-k).

The programs for A006580, the canonical program `A006580.P13640263075032140246` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006580 has offset 0).

The definition of A006580 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n-1-1, lcm(#+1, n-(#+1))]` (program `A006580.P13640263075032140246`, by `A006580.P13640263075032140246.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006580.P3712300433686054028

`n/6*∑{d}[n, #*A000010(#)-A023900(#)]`
-/

namespace A006580.P3712300433686054028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 6 * ((∑ d ∈ Nat.divisors (f1 n), ((d : ℤ) * A000010 d - A023900 d) : ℤ) : ℚ)

end

end A006580.P3712300433686054028

namespace A006580

/-- `n/6*∑{d}[n, #*A000010(#)-A023900(#)]` -/
def P3712300433686054028.Spec : Prop :=
  ∀ n, P3712300433686054028.a n = (A006580 n : ℚ)

end A006580

/-! ## A006580.P13640263075032140246

`∑{#}[n-1-1, lcm(#+1, n-(#+1))]`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006580

/-- `∑{#}[n-1-1, lcm(#+1, n-(#+1))]` -/
def P13640263075032140246.Spec : Prop :=
  ∀ n, (P13640263075032140246.a n : ℤ) = A006580 n

theorem P13640263075032140246.correct : P13640263075032140246.Spec := by
  intro n
  simp only [A006580]

end A006580

/-! ## A006580.P4639447809420270278

`A181851(A089071(n+1))%(2^n)`
-/

namespace A006580.P4639447809420270278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A181851 (A089071 (n + 1)).toNat) (2 ^ n : ℤ)

end

end A006580.P4639447809420270278

namespace A006580

/-- `A181851(A089071(n+1))%(2^n)` -/
def P4639447809420270278.Spec : Prop :=
  ∀ n, P4639447809420270278.a n = A006580 n

end A006580

/-! ## A006580.P3304641312691452318

`A157928(n)*A181851(A238531(n))`
-/

namespace A006580.P3304641312691452318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 n * A181851 (A238531 n).toNat

end

end A006580.P3304641312691452318

namespace A006580

/-- `A157928(n)*A181851(A238531(n))` -/
def P3304641312691452318.Spec : Prop :=
  ∀ n, P3304641312691452318.a n = A006580 n

end A006580

/-! ## A006580.P13147946388827569299

`A181851(A238531(n))%A000108(n)`
-/

namespace A006580.P13147946388827569299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A181851 (A238531 n).toNat) (A000108 n)

end

end A006580.P13147946388827569299

namespace A006580

/-- `A181851(A238531(n))%A000108(n)` -/
def P13147946388827569299.Spec : Prop :=
  ∀ n, P13147946388827569299.a n = A006580 n

end A006580

/-! ## A006580.P17425104713090157766

`A181851(A238531(n))-A019590(n+1)`
-/

namespace A006580.P17425104713090157766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181851 (A238531 n).toNat - A019590 (n + 1)

end

end A006580.P17425104713090157766

namespace A006580

/-- `A181851(A238531(n))-A019590(n+1)` -/
def P17425104713090157766.Spec : Prop :=
  ∀ n, P17425104713090157766.a n = A006580 n

end A006580

/-!
# A006581: a(n) = Sum_{k=1..n-1} (k AND n-k).

The programs for A006581, the canonical program `A006581.P18062033798657677284` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006581 has offset 2).

The definition of A006581 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A006581.P7288848150275857935

`∑[2*(n+1)]-A006583(n+2)`
-/

namespace A006581.P7288848150275857935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A006583 (n + 2)

end

end A006581.P7288848150275857935

namespace A006581

/-- `∑[2*(n+1)]-A006583(n+2)` -/
def P7288848150275857935.Spec : Prop :=
  ∀ n, P7288848150275857935.a n = A006581 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P7288848150275857935.correct : P7288848150275857935.Spec := by
  intro n
  simp only [A006581, Nat.add_sub_cancel, A006581.P7288848150275857935.f1, A006581.P7288848150275857935.a, A006581.P18062033798657677284.a, A000292, A000292.P18322089543142633594.a, A006583, A006583.P17089448504759645171.f1, A006583.P17089448504759645171.a, A090889, A090889.P13733676400612938855.f3, A090889.P13733676400612938855.f2, A090889.P13733676400612938855.f1, A090889.P13733676400612938855.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A006581

/-! ## A006581.P11719517410525710068

`A006583(n+2)-A006582(n+2)`
-/

namespace A006581.P11719517410525710068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006583 (n + 2) - A006582 (n + 2)

end

end A006581.P11719517410525710068

namespace A006581

/-- `A006583(n+2)-A006582(n+2)` -/
def P11719517410525710068.Spec : Prop :=
  ∀ n, P11719517410525710068.a n = A006581 (n + 2)

end A006581

/-! ## A006581.P5435289455308379076

`A000217(n+1)-A006582(n+2)/2`
-/

namespace A006581.P5435289455308379076
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000217 (n + 1) : ℚ) - (A006582 (n + 2) : ℚ) / 2

end

end A006581.P5435289455308379076

namespace A006581

/-- `A000217(n+1)-A006582(n+2)/2` -/
def P5435289455308379076.Spec : Prop :=
  ∀ n, P5435289455308379076.a n = (A006581 (n + 2) : ℚ)

end A006581

/-! ## A006581.P7934213511563869272

`A000124(n)-A006582(n+2)/2+n`
-/

namespace A006581.P7934213511563869272
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000124 n : ℚ) - (A006582 (n + 2) : ℚ) / 2 + (n : ℚ)

end

end A006581.P7934213511563869272

namespace A006581

/-- `A000124(n)-A006582(n+2)/2+n` -/
def P7934213511563869272.Spec : Prop :=
  ∀ n, P7934213511563869272.a n = (A006581 (n + 2) : ℚ)

end A006581

/-! ## A006581.P18443931990106668242

`∑[∑[A091512(n+2)-(2*n+3)]]`
-/

namespace A006581.P18443931990106668242
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091512 (n + 2) - (2 * n + 3 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006581.P18443931990106668242

namespace A006581

/-- `∑[∑[A091512(n+2)-(2*n+3)]]` -/
def P18443931990106668242.Spec : Prop :=
  ∀ n, P18443931990106668242.a n = A006581 (n + 2)

end A006581

/-! ## A006581.P18062033798657677284

`A090889(n+2)-A000292(n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A006581

/-- `A090889(n+2)-A000292(n+1)` -/
def P18062033798657677284.Spec : Prop :=
  ∀ n, P18062033798657677284.a n = A006581 (n + 2)

theorem P18062033798657677284.correct : P18062033798657677284.Spec := by
  intro n
  simp only [A006581, Nat.add_sub_cancel]

end A006581

/-! ## A006581.P15540739125579786107

`A249152(n+2)-A099027(n+1)`
-/

namespace A006581.P15540739125579786107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249152 (n + 2) - A099027 (n + 1)

end

end A006581.P15540739125579786107

namespace A006581

/-- `A249152(n+2)-A099027(n+1)` -/
def P15540739125579786107.Spec : Prop :=
  ∀ n, P15540739125579786107.a n = A006581 (n + 2)

end A006581

/-! ## A006581.P1998492546427930331

`∑[A143157(n+2)-(n+2)²]`
-/

namespace A006581.P1998492546427930331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143157 (n + 2) - ((n + 2) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006581.P1998492546427930331

namespace A006581

/-- `∑[A143157(n+2)-(n+2)²]` -/
def P1998492546427930331.Spec : Prop :=
  ∀ n, P1998492546427930331.a n = A006581 (n + 2)

end A006581

/-! ## A006581.P967817622396934009

`record[A008795(n)]-A006582(n+2)/2`
-/

namespace A006581.P967817622396934009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008795 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) - (A006582 (n + 2) : ℚ) / 2

end

end A006581.P967817622396934009

namespace A006581

/-- `record[A008795(n)]-A006582(n+2)/2` -/
def P967817622396934009.Spec : Prop :=
  ∀ n, P967817622396934009.a n = (A006581 (n + 2) : ℚ)

end A006581

/-! ## A006581.P1657298166631228388

`A000096(n)+2-A008619(A006582(n+2))`
-/

namespace A006581.P1657298166631228388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 n + (2 - A008619 (A006582 (n + 2)).toNat)

end

end A006581.P1657298166631228388

namespace A006581

/-- `A000096(n)+2-A008619(A006582(n+2))` -/
def P1657298166631228388.Spec : Prop :=
  ∀ n, P1657298166631228388.a n = A006581 (n + 2)

end A006581

/-!
# A006582: a(n) = Sum_{k=1..n-1} k XOR n-k.

The programs for A006582, the canonical program `A006582.P15268451848719006347` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006582 has offset 2).

The definition of A006582 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A006582.P15268451848719006347

`2*(∑[n+1]-A006581(n+2))`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A006582

/-- `2*(∑[n+1]-A006581(n+2))` -/
def P15268451848719006347.Spec : Prop :=
  ∀ n, P15268451848719006347.a n = A006582 (n + 2)

theorem P15268451848719006347.correct : P15268451848719006347.Spec := by
  intro n
  simp only [A006582, Nat.add_sub_cancel]

end A006582

/-! ## A006582.P6643531630107057589

`A006583(n+2)-A006581(n+2)`
-/

namespace A006582.P6643531630107057589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006583 (n + 2) - A006581 (n + 2)

end

end A006582.P6643531630107057589

namespace A006582

/-- `A006583(n+2)-A006581(n+2)` -/
def P6643531630107057589.Spec : Prop :=
  ∀ n, P6643531630107057589.a n = A006582 (n + 2)

end A006582

/-! ## A006582.P5300266437491422929

`∑[∑[A005843(n+2)*A088705(n+2)]]`
-/

namespace A006582.P5300266437491422929
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (n + 2) * A088705 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006582.P5300266437491422929

namespace A006582

/-- `∑[∑[A005843(n+2)*A088705(n+2)]]` -/
def P5300266437491422929.Spec : Prop :=
  ∀ n, P5300266437491422929.a n = A006582 (n + 2)

end A006582

/-! ## A006582.P10981808406499057225

`2*(A099027(n+2)-(n+2))`
-/

namespace A006582.P10981808406499057225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A099027 (n + 2) - (n + 2 : ℤ))

end

end A006582.P10981808406499057225

namespace A006582

/-- `2*(A099027(n+2)-(n+2))` -/
def P10981808406499057225.Spec : Prop :=
  ∀ n, P10981808406499057225.a n = A006582 (n + 2)

end A006582

/-! ## A006582.P6491703574672260128

`A028387(n)+1-A005843(A006581(n+2))`
-/

namespace A006582.P6491703574672260128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028387 n + (1 - A005843 (A006581 (n + 2)).toNat)

end

end A006582.P6491703574672260128

namespace A006582

/-- `A028387(n)+1-A005843(A006581(n+2))` -/
def P6491703574672260128.Spec : Prop :=
  ∀ n, P6491703574672260128.a n = A006582 (n + 2)

end A006582

/-! ## A006582.P14345675457987906542

`∑[A005843(n+1)]-A005843(A006581(n+2))`
-/

namespace A006582.P14345675457987906542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A005843 (A006581 (n + 2)).toNat

end

end A006582.P14345675457987906542

namespace A006582

/-- `∑[A005843(n+1)]-A005843(A006581(n+2))` -/
def P14345675457987906542.Spec : Prop :=
  ∀ n, P14345675457987906542.a n = A006582 (n + 2)

end A006582

/-! ## A006582.P13861503978020054305

`n+1-(A005843(A006581(n+2))-Δ[A000330(n)])`
-/

namespace A006582.P13861503978020054305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (A005843 (A006581 (n + 2)).toNat - (f1 (n + 1) - f1 n))

end

end A006582.P13861503978020054305

namespace A006582

/-- `n+1-(A005843(A006581(n+2))-Δ[A000330(n)])` -/
def P13861503978020054305.Spec : Prop :=
  ∀ n, P13861503978020054305.a n = A006582 (n + 2)

end A006582

/-! ## A006582.P14213270483820245182

`A005843(∑[n+1]-A006581(n+2))`
-/

namespace A006582.P14213270483820245182
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A006581 (n + 2)).toNat

end

end A006582.P14213270483820245182

namespace A006582

/-- `A005843(∑[n+1]-A006581(n+2))` -/
def P14213270483820245182.Spec : Prop :=
  ∀ n, P14213270483820245182.a n = A006582 (n + 2)

end A006582

/-! ## A006582.P16783853903046627183

`A005818(A099027(n+2))-A005818(n+2)`
-/

namespace A006582.P16783853903046627183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005818 (A099027 (n + 2)).toNat - A005818 (n + 2)

end

end A006582.P16783853903046627183

namespace A006582

/-- `A005818(A099027(n+2))-A005818(n+2)` -/
def P16783853903046627183.Spec : Prop :=
  ∀ n, P16783853903046627183.a n = A006582 (n + 2)

end A006582

/-! ## A006582.P8672879142725977269

`A014681(A028387(n))-A005843(A006581(n+2))`
-/

namespace A006582.P8672879142725977269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A028387 n).toNat - A005843 (A006581 (n + 2)).toNat

end

end A006582.P8672879142725977269

namespace A006582

/-- `A014681(A028387(n))-A005843(A006581(n+2))` -/
def P8672879142725977269.Spec : Prop :=
  ∀ n, P8672879142725977269.a n = A006582 (n + 2)

end A006582

/-!
# A006583: a(n) = Sum_{k=1..n-1} (k OR n-k).

The programs for A006583, the canonical program `A006583.P17089448504759645171` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006583 has offset 2).

The definition of A006583 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A006583.P17089448504759645171

`∑[2*(n+1)]-A006581(n+2)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A006583

/-- `∑[2*(n+1)]-A006581(n+2)` -/
def P17089448504759645171.Spec : Prop :=
  ∀ n, P17089448504759645171.a n = A006583 (n + 2)

theorem P17089448504759645171.correct : P17089448504759645171.Spec := by
  intro n
  simp only [A006583, Nat.add_sub_cancel]

end A006583

/-! ## A006583.P12926421518794042864

`∑[n+1]+A006582(n+2)/2`
-/

namespace A006583.P12926421518794042864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) + (A006582 (n + 2) : ℚ) / 2

end

end A006583.P12926421518794042864

namespace A006583

/-- `∑[n+1]+A006582(n+2)/2` -/
def P12926421518794042864.Spec : Prop :=
  ∀ n, P12926421518794042864.a n = (A006583 (n + 2) : ℚ)

end A006583

/-! ## A006583.P3425788453565640895

`A028387(n)+1-A006581(n+2)`
-/

namespace A006583.P3425788453565640895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028387 n + (1 - A006581 (n + 2))

end

end A006583.P3425788453565640895

namespace A006583

/-- `A028387(n)+1-A006581(n+2)` -/
def P3425788453565640895.Spec : Prop :=
  ∀ n, P3425788453565640895.a n = A006583 (n + 2)

end A006583

/-! ## A006583.P11637909298349936701

`A006582(n+2)+A006581(n+2)%A278484(n+1)`
-/

namespace A006583.P11637909298349936701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006582 (n + 2) + Int.tmod (A006581 (n + 2)) (A278484 (n + 1))

end

end A006583.P11637909298349936701

namespace A006583

/-- `A006582(n+2)+A006581(n+2)%A278484(n+1)` -/
def P11637909298349936701.Spec : Prop :=
  ∀ n, P11637909298349936701.a n = A006583 (n + 2)

end A006583

/-! ## A006583.P1550220624210160730

`∑[Δ[A099027(n+1)]+n]`
-/

namespace A006583.P1550220624210160730
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099027 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006583.P1550220624210160730

namespace A006583

/-- `∑[Δ[A099027(n+1)]+n]` -/
def P1550220624210160730.Spec : Prop :=
  ∀ n, P1550220624210160730.a n = A006583 (n + 2)

end A006583

/-! ## A006583.P6274320128319722280

`A273943(A006582(n+2))+∑[n+1]`
-/

namespace A006583.P6274320128319722280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A006582 (n + 2)).toNat + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A006583.P6274320128319722280

namespace A006583

/-- `A273943(A006582(n+2))+∑[n+1]` -/
def P6274320128319722280.Spec : Prop :=
  ∀ n, P6274320128319722280.a n = A006583 (n + 2)

end A006583

/-! ## A006583.P7990475732343471142

`A008619(A006582(n+2))+A000096(n)`
-/

namespace A006583.P7990475732343471142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A006582 (n + 2)).toNat + A000096 n

end

end A006583.P7990475732343471142

namespace A006583

/-- `A008619(A006582(n+2))+A000096(n)` -/
def P7990475732343471142.Spec : Prop :=
  ∀ n, P7990475732343471142.a n = A006583 (n + 2)

end A006583

/-! ## A006583.P12012037296771962462

`A004525(A006582(n+2))+A000217(n+1)`
-/

namespace A006583.P12012037296771962462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A006582 (n + 2)).toNat + A000217 (n + 1)

end

end A006583.P12012037296771962462

namespace A006583

/-- `A004525(A006582(n+2))+A000217(n+1)` -/
def P12012037296771962462.Spec : Prop :=
  ∀ n, P12012037296771962462.a n = A006583 (n + 2)

end A006583

/-!
# A006584: If n mod 2 = 0 then n*(n^2-4)/12 else n*(n^2-1)/12.

The programs for A006584, the canonical program `A006584.P13803816958389081077` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006584 has offset 0).

The definition of A006584 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A006584.P13803816958389081077

`ogf(2x^3/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006584

/-- `ogf(2x^3/(1-2x-x^2+4x^3-x^4-2x^5+x^6))` -/
def P13803816958389081077.Spec : Prop :=
  ∀ n, P13803816958389081077.a n = A006584 n

theorem P13803816958389081077.correct : P13803816958389081077.Spec := by
  intro n
  simp only [A006584]

end A006584

/-! ## A006584.P616593348417700688

`n*(2*n²-5-3*(-1)^n)/24`
-/

namespace A006584.P616593348417700688
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((2 * n ^ 2 : ℤ) - 5 - 3 * (-1) ^ n) : ℚ) / 24

end

end A006584.P616593348417700688

namespace A006584

/-- `n*(2*n²-5-3*(-1)^n)/24` -/
def P616593348417700688.Spec : Prop :=
  ∀ n, P616593348417700688.a n = (A006584 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P616593348417700688.correct : P616593348417700688.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006584, Nat.add_sub_cancel, A006584.P616593348417700688.a, A006584.P13803816958389081077.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A006584

/-! ## A006584.P9367268449845047396

`∑{#}[n-1, floor((#+1)*(n-(#+1))/2)]`
-/

namespace A006584.P9367268449845047396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ⌊((k + 1 : ℤ) * ((n : ℤ) - (k + 1 : ℤ)) : ℚ) / 2⌋

end

end A006584.P9367268449845047396

namespace A006584

/-- `∑{#}[n-1, floor((#+1)*(n-(#+1))/2)]` -/
def P9367268449845047396.Spec : Prop :=
  ∀ n, P9367268449845047396.a n = A006584 n

end A006584

/-! ## A006584.P8248651797876334347

`∑[2*C(ceil(n/2), 2)]`
-/

namespace A006584.P8248651797876334347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose ⌈(n : ℚ) / 2⌉.toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006584.P8248651797876334347

namespace A006584

/-- `∑[2*C(ceil(n/2), 2)]` -/
def P8248651797876334347.Spec : Prop :=
  ∀ n, (P8248651797876334347.a n : ℤ) = A006584 n

end A006584

/-! ## A006584.P2365111971030664979

`2*∑[C(round(n/2), 2)]`
-/

namespace A006584.P2365111971030664979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway ((n : ℚ) / 2)).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006584.P2365111971030664979

namespace A006584

/-- `2*∑[C(round(n/2), 2)]` -/
def P2365111971030664979.Spec : Prop :=
  ∀ n, (P2365111971030664979.a n : ℤ) = A006584 n

end A006584

/-! ## A006584.P7260819995604302687

`∑[∑[(n-1)*n%2]]`
-/

namespace A006584.P7260819995604302687
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * ((n % 2 : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006584.P7260819995604302687

namespace A006584

/-- `∑[∑[(n-1)*n%2]]` -/
def P7260819995604302687.Spec : Prop :=
  ∀ n, P7260819995604302687.a n = A006584 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7260819995604302687.correct : P7260819995604302687.Spec := by
  sequence_tactic Tactics.keepers_merged [A006584] [A006584.P7260819995604302687.f2, A006584.P7260819995604302687.f1, A006584.P7260819995604302687.a, A006584.P13803816958389081077.a] []

end A006584

/-! ## A006584.P11216384176340136255

`∑[∑[(n-1)*and(1, n)]]`
-/

namespace A006584.P11216384176340136255
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (Nat.land 1 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006584.P11216384176340136255

namespace A006584

/-- `∑[∑[(n-1)*and(1, n)]]` -/
def P11216384176340136255.Spec : Prop :=
  ∀ n, P11216384176340136255.a n = A006584 n

end A006584

/-! ## A006584.P13574798889675541599

`∑[∑[n^and(1, n)-1]]`
-/

namespace A006584.P13574798889675541599
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ Nat.land 1 n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006584.P13574798889675541599

namespace A006584

/-- `∑[∑[n^and(1, n)-1]]` -/
def P13574798889675541599.Spec : Prop :=
  ∀ n, P13574798889675541599.a n = A006584 n

end A006584

/-! ## A006584.P4155484775763960288

`∑[∑[xor(1, n)%(n+1)]]`
-/

namespace A006584.P4155484775763960288
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n % (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006584.P4155484775763960288

namespace A006584

/-- `∑[∑[xor(1, n)%(n+1)]]` -/
def P4155484775763960288.Spec : Prop :=
  ∀ n, (P4155484775763960288.a n : ℤ) = A006584 n

end A006584

/-! ## A006584.P14096614945472335457

`∑[∑[gcd(n, or(1, n))-1]]`
-/

namespace A006584.P14096614945472335457
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd n (Nat.lor 1 n) : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006584.P14096614945472335457

namespace A006584

/-- `∑[∑[gcd(n, or(1, n))-1]]` -/
def P14096614945472335457.Spec : Prop :=
  ∀ n, P14096614945472335457.a n = A006584 n

end A006584

/-! ## A006584.P12332501715378743942

`n/3*∑[a(n-2)+1]` with `a(0)=-1, a(1)=1`
-/

namespace A006584.P12332501715378743942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 1] fun n f1 =>
  f1 (n - 2) + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 3 * ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A006584.P12332501715378743942

namespace A006584

/-- `n/3*∑[a(n-2)+1]` -/
def P12332501715378743942.Spec : Prop :=
  ∀ n, P12332501715378743942.a n = (A006584 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P12332501715378743942.correct : P12332501715378743942.Spec := by
  sequence_tactic Tactics.keepers_merged [A006584] [A006584.P12332501715378743942.f1, A006584.P12332501715378743942.a, A006584.P13803816958389081077.a] []

end A006584

/-! ## A006584.P7715012952879466454

`n*∑[∑[1-a(n-1)]/3]` with `a(0)=-1`
-/

namespace A006584.P7715012952879466454
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006584.P7715012952879466454

namespace A006584

/-- `n*∑[∑[1-a(n-1)]/3]` -/
def P7715012952879466454.Spec : Prop :=
  ∀ n, P7715012952879466454.a n = (A006584 n : ℚ)

end A006584

/-! ## A006584.P12847913636699894408

`floor(a(n-2)+(1-n)²/2)` with `a(0)=0, a(1)=0`
-/

namespace A006584.P12847913636699894408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  ⌊(a (n - 2) : ℚ) + ((1 - (n : ℤ)) ^ 2 : ℚ) / 2⌋

end

end A006584.P12847913636699894408

namespace A006584

/-- `floor(a(n-2)+(1-n)²/2)` -/
def P12847913636699894408.Spec : Prop :=
  ∀ n, P12847913636699894408.a n = A006584 n

end A006584

/-! ## A006584.P3476088605822334727

`∑[floor((1-n)²/2)]-a(n-1)` with `a(0)=0`
-/

namespace A006584.P3476088605822334727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((1 - (n : ℤ)) ^ 2 : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A006584.P3476088605822334727

namespace A006584

/-- `∑[floor((1-n)²/2)]-a(n-1)` -/
def P3476088605822334727.Spec : Prop :=
  ∀ n, P3476088605822334727.a n = A006584 n

end A006584

/-! ## A006584.P16904067886358517153

`a(n-2)-∑[a(n-2)-2]` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A006584.P16904067886358517153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n f1 =>
  f1 (n - 2) - 2

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  a (n - 2) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006584.P16904067886358517153

namespace A006584

/-- `a(n-2)-∑[a(n-2)-2]` -/
def P16904067886358517153.Spec : Prop :=
  ∀ n, P16904067886358517153.a n = A006584 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16904067886358517153.correct : P16904067886358517153.Spec := by
  sequence_tactic Tactics.keepers_merged [A006584] [A006584.P16904067886358517153.f1, A006584.P16904067886358517153.a, A006584.P13803816958389081077.a] []

end A006584

/-! ## A006584.P16828034710268541293

`A361275(n)-1`
-/

namespace A006584.P16828034710268541293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361275 n - 1

end

end A006584.P16828034710268541293

namespace A006584

/-- `A361275(n)-1` -/
def P16828034710268541293.Spec : Prop :=
  ∀ n, P16828034710268541293.a n = A006584 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16828034710268541293.correct : P16828034710268541293.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006584, Nat.add_sub_cancel, A006584.P16828034710268541293.a, A006584.P13803816958389081077.a, A361275, A361275.P14869074605357278735.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 0, 2] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, -2, 4, 1, -1] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A006584

/-! ## A006584.P6204558836596928447

`∑[A110660(abs(1-n))]`
-/

namespace A006584.P6204558836596928447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110660 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006584.P6204558836596928447

namespace A006584

/-- `∑[A110660(abs(1-n))]` -/
def P6204558836596928447.Spec : Prop :=
  ∀ n, P6204558836596928447.a n = A006584 n

end A006584

/-! ## A006584.P17868485838984661597

`∑[A130404(n+1)-(n+1)]`
-/

namespace A006584.P17868485838984661597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130404 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006584.P17868485838984661597

namespace A006584

/-- `∑[A130404(n+1)-(n+1)]` -/
def P17868485838984661597.Spec : Prop :=
  ∀ n, P17868485838984661597.a n = A006584 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17868485838984661597.correct : P17868485838984661597.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006584, Nat.add_sub_cancel, A006584.P17868485838984661597.f1, A006584.P17868485838984661597.a, A006584.P13803816958389081077.a, A130404, A130404.P3807680449389689381.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 0, 2] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, -1, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A006584

/-! ## A006584.P5773509860950884477

`A005900(n)-A061349(n)`
-/

namespace A006584.P5773509860950884477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005900 n - A061349 n

end

end A006584.P5773509860950884477

namespace A006584

/-- `A005900(n)-A061349(n)` -/
def P5773509860950884477.Spec : Prop :=
  ∀ n, P5773509860950884477.a n = A006584 n

end A006584

/-! ## A006584.P9216541325823587850

`A084570(n)-A005993(n)`
-/

namespace A006584.P9216541325823587850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084570 n - A005993 n

end

end A006584.P9216541325823587850

namespace A006584

/-- `A084570(n)-A005993(n)` -/
def P9216541325823587850.Spec : Prop :=
  ∀ n, P9216541325823587850.a n = A006584 n

end A006584

/-!
# A006585: Egyptian fractions: number of solutions to 1 = 1/x_1 + ... + 1/x_n in positive integers x_1 < ... < x_n.

The programs for A006585, there is no canonical definition to state claims against.
-/

/-! ## A006585.P1890300329339161197

`A280520(∑[floor(sqrt(n))!])`
-/

namespace A006585.P1890300329339161197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.sqrt n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280520 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006585.P1890300329339161197

/-! ## A006585.P4144207379942355609

`A379452(n+1)/record[A098361(n)]`
-/

namespace A006585.P4144207379942355609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098361 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A379452 (n + 1) : ℚ) / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)

end

end A006585.P4144207379942355609

/-! ## A006585.P10818061433648872288

`lcm(n-1, A280520(2*n+1))`
-/

namespace A006585.P10818061433648872288
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n : ℤ) - 1) (A280520 (2 * n + 1))

end

end A006585.P10818061433648872288

/-!
# A006586: a(n) = Sum_{k=1..n} floor((2*n-1)/(2*k+1)).

The programs for A006586, the canonical program `A006586.P1385446812538142391` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006586 has offset 2).

The definition of A006586 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n+1, floor((2*(n+2)-1)/(2*(#+1)+1))]` (program `A006586.P1385446812538142391`, by `A006586.P1385446812538142391.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006586.P1385446812538142391

`∑{#}[n+1, floor((2*(n+2)-1)/(2*(#+1)+1))]`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006586

/-- `∑{#}[n+1, floor((2*(n+2)-1)/(2*(#+1)+1))]` -/
def P1385446812538142391.Spec : Prop :=
  ∀ n, P1385446812538142391.a n = A006586 (n + 2)

theorem P1385446812538142391.correct : P1385446812538142391.Spec := by
  intro n
  simp only [A006586, Nat.add_sub_cancel]

end A006586

/-! ## A006586.P15091628275662653035

`A095374(n+1)+A077025(n+1)`
-/

namespace A006586.P15091628275662653035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095374 (n + 1) + A077025 (n + 1)

end

end A006586.P15091628275662653035

namespace A006586

/-- `A095374(n+1)+A077025(n+1)` -/
def P15091628275662653035.Spec : Prop :=
  ∀ n, P15091628275662653035.a n = A006586 (n + 2)

end A006586

/-! ## A006586.P14053176078390830771

`A006591(n+2)-(n+2)`
-/

namespace A006586.P14053176078390830771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006591 (n + 2) - (n + 2 : ℤ)

end

end A006586.P14053176078390830771

namespace A006586

/-- `A006591(n+2)-(n+2)` -/
def P14053176078390830771.Spec : Prop :=
  ∀ n, P14053176078390830771.a n = A006586 (n + 2)

end A006586

/-! ## A006586.P14341407729664150394

`A077025(n+2)-A069283(n+2)`
-/

namespace A006586.P14341407729664150394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077025 (n + 2) - A069283 (n + 2)

end

end A006586.P14341407729664150394

namespace A006586

/-- `A077025(n+2)-A069283(n+2)` -/
def P14341407729664150394.Spec : Prop :=
  ∀ n, P14341407729664150394.a n = A006586 (n + 2)

end A006586

/-! ## A006586.P11375661731877371126

`A006218(2*n+3)-A106633(n+1)`
-/

namespace A006586.P11375661731877371126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 (2 * n + 3) - A106633 (n + 1)

end

end A006586.P11375661731877371126

namespace A006586

/-- `A006218(2*n+3)-A106633(n+1)` -/
def P11375661731877371126.Spec : Prop :=
  ∀ n, P11375661731877371126.a n = A006586 (n + 2)

end A006586

/-! ## A006586.P6661382063513659861

`A056549(n+1)+A351355(n+1)-A351362(n+2)`
-/

namespace A006586.P6661382063513659861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056549 (n + 1) + (A351355 (n + 1) - A351362 (n + 2))

end

end A006586.P6661382063513659861

namespace A006586

/-- `A056549(n+1)+A351355(n+1)-A351362(n+2)` -/
def P6661382063513659861.Spec : Prop :=
  ∀ n, P6661382063513659861.a n = A006586 (n + 2)

end A006586

/-! ## A006586.P8921678418684262344

`A077025(n+2)+A351355(n+2)-A351362(n+2)`
-/

namespace A006586.P8921678418684262344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077025 (n + 2) + (A351355 (n + 2) - A351362 (n + 2))

end

end A006586.P8921678418684262344

namespace A006586

/-- `A077025(n+2)+A351355(n+2)-A351362(n+2)` -/
def P8921678418684262344.Spec : Prop :=
  ∀ n, P8921678418684262344.a n = A006586 (n + 2)

end A006586

/-! ## A006586.P8822743425041612252

`A056548(n+2)-(2*n+3)`
-/

namespace A006586.P8822743425041612252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056548 (n + 2) - (2 * n + 3 : ℤ)

end

end A006586.P8822743425041612252

namespace A006586

/-- `A056548(n+2)-(2*n+3)` -/
def P8822743425041612252.Spec : Prop :=
  ∀ n, P8822743425041612252.a n = A006586 (n + 2)

end A006586

/-! ## A006586.P8681399564158666688

`A248517(2*n+3)`
-/

namespace A006586.P8681399564158666688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248517 (2 * n + 3)

end

end A006586.P8681399564158666688

namespace A006586

/-- `A248517(2*n+3)` -/
def P8681399564158666688.Spec : Prop :=
  ∀ n, P8681399564158666688.a n = A006586 (n + 2)

end A006586

/-! ## A006586.P14295106454858047819

`record[A248517(n)^(n%2)]`
-/

namespace A006586.P14295106454858047819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248517 n ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006586.P14295106454858047819

namespace A006586

/-- `record[A248517(n)^(n%2)]` -/
def P14295106454858047819.Spec : Prop :=
  ∀ n, P14295106454858047819.a n = A006586 (n + 2)

end A006586

/-! ## A006586.P9790607026162158101

`∑[Δ[A060831(2*n+1)]-2]`
-/

namespace A006586.P9790607026162158101
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060831 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006586.P9790607026162158101

namespace A006586

/-- `∑[Δ[A060831(2*n+1)]-2]` -/
def P9790607026162158101.Spec : Prop :=
  ∀ n, P9790607026162158101.a n = A006586 (n + 2)

end A006586

/-! ## A006586.P6791203384067978841

`A060831(2*n+3)-(2*n+3)`
-/

namespace A006586.P6791203384067978841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060831 (2 * n + 3) - (2 * n + 3 : ℤ)

end

end A006586.P6791203384067978841

namespace A006586

/-- `A060831(2*n+3)-(2*n+3)` -/
def P6791203384067978841.Spec : Prop :=
  ∀ n, P6791203384067978841.a n = A006586 (n + 2)

end A006586

/-! ## A006586.P2995754479287889217

`record[A248517(A215495(n)+2)]`
-/

namespace A006586.P2995754479287889217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248517 (A215495 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006586.P2995754479287889217

namespace A006586

/-- `record[A248517(A215495(n)+2)]` -/
def P2995754479287889217.Spec : Prop :=
  ∀ n, P2995754479287889217.a n = A006586 (n + 2)

end A006586

/-! ## A006586.P4495810860113856937

`record[A248517(A000265(n+3))]`
-/

namespace A006586.P4495810860113856937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248517 (A000265 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006586.P4495810860113856937

namespace A006586

/-- `record[A248517(A000265(n+3))]` -/
def P4495810860113856937.Spec : Prop :=
  ∀ n, P4495810860113856937.a n = A006586 (n + 2)

end A006586

/-! ## A006586.P11022936930373539420

`record[A248517(n)^A088705(n)]`
-/

namespace A006586.P11022936930373539420
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248517 n : ℚ) ^ (A088705 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006586.P11022936930373539420

namespace A006586

/-- `record[A248517(n)^A088705(n)]` -/
def P11022936930373539420.Spec : Prop :=
  ∀ n, P11022936930373539420.a n = (A006586 (n + 2) : ℚ)

end A006586

/-! ## A006586.P8828535716828736692

`record[A215495(n)-(n-A248517(n))]`
-/

namespace A006586.P8828535716828736692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215495 n - ((n : ℤ) - A248517 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006586.P8828535716828736692

namespace A006586

/-- `record[A215495(n)-(n-A248517(n))]` -/
def P8828535716828736692.Spec : Prop :=
  ∀ n, P8828535716828736692.a n = A006586 (n + 2)

end A006586

/-! ## A006586.P3781800538053100045

`A002541(2*n+3)-A006218(n+1)`
-/

namespace A006586.P3781800538053100045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002541 (2 * n + 3) - A006218 (n + 1)

end

end A006586.P3781800538053100045

namespace A006586

/-- `A002541(2*n+3)-A006218(n+1)` -/
def P3781800538053100045.Spec : Prop :=
  ∀ n, P3781800538053100045.a n = A006586 (n + 2)

end A006586

/-! ## A006586.P8961471533873825603

`A006218(n+1)-A075997(2*n+3)`
-/

namespace A006586.P8961471533873825603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 (n + 1) - A075997 (2 * n + 3)

end

end A006586.P8961471533873825603

namespace A006586

/-- `A006218(n+1)-A075997(2*n+3)` -/
def P8961471533873825603.Spec : Prop :=
  ∀ n, P8961471533873825603.a n = A006586 (n + 2)

end A006586

/-!
# A006587: a(n) = 3*2^(2*n)*(3*n)!/((2*n)!*n!).

The programs for A006587, the canonical program `A006587.P7239323280343436526` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006587 has offset 0).

The definition of A006587 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A006587.anchor (n : ℕ) : (A006587 n : ℚ) = (3 * 2 ^ (2 * n) * Nat.factorial (3 * n) : ℚ) / (Nat.factorial (2 * n) * Nat.factorial n : ℚ)` in `Proof.A006.A006587`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006587.P1081029370258104423

`3*C(3*n, n)*4^n`
-/

namespace A006587.P1081029370258104423
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.choose (3 * n) n * 4 ^ n

end

end A006587.P1081029370258104423

namespace A006587

/-- `3*C(3*n, n)*4^n` -/
def P1081029370258104423.Spec : Prop :=
  ∀ n, (P1081029370258104423.a n : ℤ) = A006587 n

end A006587

/-! ## A006587.P6159436106581621394

`3*A006588(n)`
-/

namespace A006587.P6159436106581621394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A006588 n

end

end A006587.P6159436106581621394

namespace A006587

/-- `3*A006588(n)` -/
def P6159436106581621394.Spec : Prop :=
  ∀ n, P6159436106581621394.a n = A006587 n

end A006587

/-! ## A006587.P7239323280343436526

`3*2^(2*n)*(3*n)!/((2*n)!*n!)`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006587

/-- `3*2^(2*n)*(3*n)!/((2*n)!*n!)` -/
def P7239323280343436526.Spec : Prop :=
  ∀ n, P7239323280343436526.a n = (A006587 n : ℚ)

end A006587

/-! ## A006587.P6132545077012383135

`Δ[4^n]*C(3*n, n)`
-/

namespace A006587.P6132545077012383135
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * (Nat.choose (3 * n) n : ℤ)

end

end A006587.P6132545077012383135

namespace A006587

/-- `Δ[4^n]*C(3*n, n)` -/
def P6132545077012383135.Spec : Prop :=
  ∀ n, P6132545077012383135.a n = A006587 n

end A006587

/-! ## A006587.P3764629293417984827

`3*C(3*n, n)*4^n`
-/

namespace A006587.P3764629293417984827
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (Nat.choose (3 * n) n * 4 ^ n)

end

end A006587.P3764629293417984827

namespace A006587

/-- `3*C(3*n, n)*4^n` -/
def P3764629293417984827.Spec : Prop :=
  ∀ n, (P3764629293417984827.a n : ℤ) = A006587 n

end A006587

/-! ## A006587.P848187065399868745

`3*∑{#}[2*n, C(3*n, #+n)*C(#+n, n)]`
-/

namespace A006587.P848187065399868745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (∑ k ∈ Finset.range (f1 n + 1), Nat.choose (3 * n) (k + n) * Nat.choose (k + n) n)

end

end A006587.P848187065399868745

namespace A006587

/-- `3*∑{#}[2*n, C(3*n, #+n)*C(#+n, n)]` -/
def P848187065399868745.Spec : Prop :=
  ∀ n, (P848187065399868745.a n : ℤ) = A006587 n

end A006587

/-! ## A006587.P6807276996446742398

`4*3*(3*n-1)*(3*n-2)/(2*n*(2*n-1))*a(n-1)` with `a(0)=3`
-/

namespace A006587.P6807276996446742398
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3] fun n a =>
  4 * ((3 * ((3 * n : ℤ) - 1) * ((3 * n : ℤ) - 2) : ℚ) / ((2 * n : ℤ) * ((2 * n : ℤ) - 1) : ℚ) * a (n - 1))

end

end A006587.P6807276996446742398

namespace A006587

/-- `4*3*(3*n-1)*(3*n-2)/(2*n*(2*n-1))*a(n-1)` -/
def P6807276996446742398.Spec : Prop :=
  ∀ n, P6807276996446742398.a n = (A006587 n : ℚ)

end A006587

/-! ## A006587.P12405370621568407436

`3*A109388(3*n)`
-/

namespace A006587.P12405370621568407436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A109388 (3 * n)

end

end A006587.P12405370621568407436

namespace A006587

/-- `3*A109388(3*n)` -/
def P12405370621568407436.Spec : Prop :=
  ∀ n, P12405370621568407436.a n = A006587 n

end A006587

/-! ## A006587.P6562640654615935430

`Δ[4^n]*A005809(n)`
-/

namespace A006587.P6562640654615935430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A005809 n

end

end A006587.P6562640654615935430

namespace A006587

/-- `Δ[4^n]*A005809(n)` -/
def P6562640654615935430.Spec : Prop :=
  ∀ n, P6562640654615935430.a n = A006587 n

end A006587

/-! ## A006587.P6090425490904776549

`C(3*n, n)*Δ[A000079(n)²]`
-/

namespace A006587.P6090425490904776549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (3 * n) n : ℤ) * (f1 (n + 1) - f1 n)

end

end A006587.P6090425490904776549

namespace A006587

/-- `C(3*n, n)*Δ[A000079(n)²]` -/
def P6090425490904776549.Spec : Prop :=
  ∀ n, P6090425490904776549.a n = A006587 n

end A006587

/-!
# A006588: a(n) = 4^n*(3*n)!/((2*n)!*n!).

The programs for A006588, the canonical program `A006588.P10147441929737972849` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006588 has offset 0).

The definition of A006588 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A006588.P4815424990337662522

`4^n*C(3*n, n)`
-/

namespace A006588.P4815424990337662522
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n * Nat.choose (3 * n) n

end

end A006588.P4815424990337662522

namespace A006588

/-- `4^n*C(3*n, n)` -/
def P4815424990337662522.Spec : Prop :=
  ∀ n, (P4815424990337662522.a n : ℤ) = A006588 n

/-- Found by the tactic `unfold_references`. -/
theorem P4815424990337662522.correct : P4815424990337662522.Spec := by
  intro n
  simp only [A006588, Nat.add_sub_cancel, A006588.P4815424990337662522.a, A006588.P10147441929737972849.a, A000302, A000302.P5166485833484575275.a, A005809, A005809.P15087077436016713419.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A006588

/-! ## A006588.P16245638248520320961

`∑{#}[3*n-n, C(3*n, #+n)*C(#+n, n)]`
-/

namespace A006588.P16245638248520320961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (3 * n) (k + n) * Nat.choose (k + n) n

end

end A006588.P16245638248520320961

namespace A006588

/-- `∑{#}[3*n-n, C(3*n, #+n)*C(#+n, n)]` -/
def P16245638248520320961.Spec : Prop :=
  ∀ n, (P16245638248520320961.a n : ℤ) = A006588 n

end A006588

/-! ## A006588.P10147441929737972849

`A000302(n)*A005809(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A006588

/-- `A000302(n)*A005809(n)` -/
def P10147441929737972849.Spec : Prop :=
  ∀ n, P10147441929737972849.a n = A006588 n

theorem P10147441929737972849.correct : P10147441929737972849.Spec := by
  intro n
  simp only [A006588]

end A006588

/-! ## A006588.P10840113074855883018

`A013609(C(3*n+1, 2)+2*n)`
-/

namespace A006588.P10840113074855883018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013609 (Nat.choose (3 * n + 1) 2 + 2 * n)

end

end A006588.P10840113074855883018

namespace A006588

/-- `A013609(C(3*n+1, 2)+2*n)` -/
def P10840113074855883018.Spec : Prop :=
  ∀ n, P10840113074855883018.a n = A006588 n

end A006588

/-! ## A006588.P6234002771419046513

`4^n*(3*n)!/((2*n)!*n!)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A006588.P6234002771419046513
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ n * Nat.factorial (3 * n) : ℚ) / (Nat.factorial (2 * n) * Nat.factorial n : ℚ)

end

end A006588.P6234002771419046513

namespace A006588

/-- `4^n*(3*n)!/((2*n)!*n!)` -/
def P6234002771419046513.Spec : Prop :=
  ∀ n, P6234002771419046513.a n = (A006588 n : ℚ)

end A006588

/-! ## A006588.P15696132818783507654

`A109388(3*n)`
-/

namespace A006588.P15696132818783507654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109388 (3 * n)

end

end A006588.P15696132818783507654

namespace A006588

/-- `A109388(3*n)` -/
def P15696132818783507654.Spec : Prop :=
  ∀ n, P15696132818783507654.a n = A006588 n

end A006588

/-! ## A006588.P4815365837717078105

`A006587(n)/3`
-/

namespace A006588.P4815365837717078105
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006587 n : ℚ) / 3

end

end A006588.P4815365837717078105

namespace A006588

/-- `A006587(n)/3` -/
def P4815365837717078105.Spec : Prop :=
  ∀ n, P4815365837717078105.a n = (A006588 n : ℚ)

end A006588

/-! ## A006588.P9497828020155458638

`2^n*A228484(n)`
-/

namespace A006588.P9497828020155458638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A228484 n

end

end A006588.P9497828020155458638

namespace A006588

/-- `2^n*A228484(n)` -/
def P9497828020155458638.Spec : Prop :=
  ∀ n, P9497828020155458638.a n = A006588 n

end A006588

/-! ## A006588.P6022372962266452306

`4^n*A005809(n)`
-/

namespace A006588.P6022372962266452306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * A005809 n

end

end A006588.P6022372962266452306

namespace A006588

/-- `4^n*A005809(n)` -/
def P6022372962266452306.Spec : Prop :=
  ∀ n, P6022372962266452306.a n = A006588 n

/-- Found by the tactic `unfold_references`. -/
theorem P6022372962266452306.correct : P6022372962266452306.Spec := by
  intro n
  simp only [A006588, Nat.add_sub_cancel, A006588.P6022372962266452306.a, A006588.P10147441929737972849.a, A000302, A000302.P5166485833484575275.a, A005809, A005809.P15087077436016713419.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A006588

/-! ## A006588.P6671331538597280109

`A373547(4*∑[n])`
-/

namespace A006588.P6671331538597280109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373547 (4 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A006588.P6671331538597280109

namespace A006588

/-- `A373547(4*∑[n])` -/
def P6671331538597280109.Spec : Prop :=
  ∀ n, P6671331538597280109.a n = A006588 n

end A006588

/-!
# A006589: a(n) = (n+3)*2^n - 1.

The programs for A006589, there is no canonical definition to state claims against.
-/

/-! ## A006589.P13886073215926630115

`2^(n-1)*(n+2)-1`
-/

namespace A006589.P13886073215926630115
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (n + 2 : ℚ) - 1

end

end A006589.P13886073215926630115

/-! ## A006589.P12604708025424048104

`(n+2)*2^(n-1)-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A006589.P12604708025424048104
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - 1

end

end A006589.P12604708025424048104

/-! ## A006589.P4487210167540090615

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=0, a(1)=2, a(2)=7`
-/

namespace A006589.P4487210167540090615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 7] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 4 * a (n - 3)

end

end A006589.P4487210167540090615

/-! ## A006589.P10773983807696822926

`∑[ogf((2x-3x^2)/(1-4x+4x^2))]`
-/

namespace A006589.P10773983807696822926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -3] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006589.P10773983807696822926

/-! ## A006589.P15500640761455956362

`ogf((2x-3x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A006589.P15500640761455956362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -3] [1, -5, 8, -4] n

end

end A006589.P15500640761455956362

/-! ## A006589.P18384753332709969774

`∑{#}[n-1, 2^(n-1)+2^#]`
-/

namespace A006589.P18384753332709969774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (2 ^ k : ℚ))

end

end A006589.P18384753332709969774

/-! ## A006589.P13378305840753102446

`4*(a(n-1)-a(n-2))-1` with `a(0)=0, a(1)=2`
-/

namespace A006589.P13378305840753102446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  4 * (a (n - 1) - a (n - 2)) - 1

end

end A006589.P13378305840753102446

/-! ## A006589.P6580415299368154792

`abs(1-A001792(n))`
-/

namespace A006589.P6580415299368154792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A001792 n|

end

end A006589.P6580415299368154792

/-! ## A006589.P14095677865980930168

`record[A211164(n)-1]`
-/

namespace A006589.P14095677865980930168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211164 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A006589.P14095677865980930168

/-! ## A006589.P16998516761462090646

`abs(1-∑[A045623(n)])`
-/

namespace A006589.P16998516761462090646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045623 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - ∑ j ∈ Finset.range (n + 1), f1 j|

end

end A006589.P16998516761462090646

/-! ## A006589.P1873251820416946283

`abs(1-A211164(2*n+1))`
-/

namespace A006589.P1873251820416946283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A211164 (2 * n + 1)|

end

end A006589.P1873251820416946283

/-! ## A006589.P16325245923317817408

`abs(A000079(n)-A047859(n))`
-/

namespace A006589.P16325245923317817408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000079 n - A047859 n|

end

end A006589.P16325245923317817408

/-! ## A006589.P5013020516500245605

`∑[A045623(n)%A001792(n)]`
-/

namespace A006589.P5013020516500245605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A045623 n) (A001792 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006589.P5013020516500245605

/-! ## A006589.P294775750530737584

`Δ[A001787(n)-n]`
-/

namespace A006589.P294775750530737584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A006589.P294775750530737584

/-! ## A006589.P5776439645759008975

`(A260006(n)+n)/2`
-/

namespace A006589.P5776439645759008975
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A260006 n + (n : ℤ) : ℚ) / 2

end

end A006589.P5776439645759008975

/-! ## A006589.P16059852457891403076

`Δ[n*(A011782(n)-1)]`
-/

namespace A006589.P16059852457891403076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A011782 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A006589.P16059852457891403076

/-! ## A006589.P13732771206146157802

`Δ[n*(A131577(n)-1)]`
-/

namespace A006589.P13732771206146157802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A131577 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A006589.P13732771206146157802

/-! ## A006589.P13597790010325535438

`Δ[n*(A094373(n)-2)]`
-/

namespace A006589.P13597790010325535438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A094373 n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A006589.P13597790010325535438

/-! ## A006589.P7957803526588649717

`(A099035(n+1)-1)/2`
-/

namespace A006589.P7957803526588649717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099035 (n + 1) - 1 : ℚ) / 2

end

end A006589.P7957803526588649717

/-! ## A006589.P513434867368113685

`A053220(n+1)%A002064(n)`
-/

namespace A006589.P513434867368113685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053220 (n + 1)) (A002064 n)

end

end A006589.P513434867368113685

/-!
# A006590: a(n) = Sum_{k=1..n} ceiling(n/k).

The programs for A006590, the canonical program `A006590.P11908745222672288176` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006590 has offset 1).

The definition of A006590 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, ceil((n+1)/(#+1))]` (program `A006590.P11908745222672288176`, by `A006590.P11908745222672288176.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006590.P12269573465856499266

`A006218(n)+n+1`
-/

namespace A006590.P12269573465856499266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n + (n + 1 : ℤ)

end

end A006590.P12269573465856499266

namespace A006590

/-- `A006218(n)+n+1` -/
def P12269573465856499266.Spec : Prop :=
  ∀ n, P12269573465856499266.a n = A006590 (n + 1)

end A006590

/-! ## A006590.P5301693485627766077

`∑{d}[n+1, A332683(#)]`
-/

namespace A006590.P5301693485627766077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A332683 d

end

end A006590.P5301693485627766077

namespace A006590

/-- `∑{d}[n+1, A332683(#)]` -/
def P5301693485627766077.Spec : Prop :=
  ∀ n, P5301693485627766077.a n = A006590 (n + 1)

end A006590

/-! ## A006590.P9547150106122657382

`1+a(n-1)+A000005(n)` with `a(0)=1`
-/

namespace A006590.P9547150106122657382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 + a (n - 1) + A000005 n

end

end A006590.P9547150106122657382

namespace A006590

/-- `1+a(n-1)+A000005(n)` -/
def P9547150106122657382.Spec : Prop :=
  ∀ n, P9547150106122657382.a n = A006590 (n + 1)

end A006590

/-! ## A006590.P5254824476516673269

`A161886(n+1)-A000005(n+1)+1`
-/

namespace A006590.P5254824476516673269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161886 (n + 1) - A000005 (n + 1) + 1

end

end A006590.P5254824476516673269

namespace A006590

/-- `A161886(n+1)-A000005(n+1)+1` -/
def P5254824476516673269.Spec : Prop :=
  ∀ n, P5254824476516673269.a n = A006590 (n + 1)

end A006590

/-! ## A006590.P11908745222672288176

`∑{#}[n, ceil((n+1)/(#+1))]`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006590

/-- `∑{#}[n, ceil((n+1)/(#+1))]` -/
def P11908745222672288176.Spec : Prop :=
  ∀ n, P11908745222672288176.a n = A006590 (n + 1)

theorem P11908745222672288176.correct : P11908745222672288176.Spec := by
  intro n
  simp only [A006590, Nat.add_sub_cancel]

end A006590

/-! ## A006590.P5193897154442114046

`∑[∏{e}[n, #+1]]+n`
-/

namespace A006590.P5193897154442114046
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A006590.P5193897154442114046

namespace A006590

/-- `∑[∏{e}[n, #+1]]+n` -/
def P5193897154442114046.Spec : Prop :=
  ∀ n, (P5193897154442114046.a n : ℤ) = A006590 (n + 1)

end A006590

/-! ## A006590.P9890650194520719085

`∑[∑{d}[n, gcd(2, gcd(3, #))]+1]`
-/

namespace A006590.P9890650194520719085
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), Nat.gcd 2 (Nat.gcd 3 d) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006590.P9890650194520719085

namespace A006590

/-- `∑[∑{d}[n, gcd(2, gcd(3, #))]+1]` -/
def P9890650194520719085.Spec : Prop :=
  ∀ n, (P9890650194520719085.a n : ℤ) = A006590 (n + 1)

end A006590

/-! ## A006590.P17857931453041129342

`∑[∑{d}[n, ceil(acot(#))]]+1+n`
-/

namespace A006590.P17857931453041129342
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), ⌈SequenceMachineLib.acot (d : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1 + (n : ℤ)

end

end A006590.P17857931453041129342

namespace A006590

/-- `∑[∑{d}[n, ceil(acot(#))]]+1+n` -/
def P17857931453041129342.Spec : Prop :=
  ∀ n, P17857931453041129342.a n = A006590 (n + 1)

end A006590

/-! ## A006590.P15970739417986109309

`A054519(n)+n`
-/

namespace A006590.P15970739417986109309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n + (n : ℤ)

end

end A006590.P15970739417986109309

namespace A006590

/-- `A054519(n)+n` -/
def P15970739417986109309.Spec : Prop :=
  ∀ n, P15970739417986109309.a n = A006590 (n + 1)

end A006590

/-! ## A006590.P7169307442025496264

`A106633(n)-n`
-/

namespace A006590.P7169307442025496264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106633 n - (n : ℤ)

end

end A006590.P7169307442025496264

namespace A006590

/-- `A106633(n)-n` -/
def P7169307442025496264.Spec : Prop :=
  ∀ n, P7169307442025496264.a n = A006590 (n + 1)

end A006590

/-! ## A006590.P16008205108577550156

`(A226355(n)+3)/4`
-/

namespace A006590.P16008205108577550156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226355 n + 3 : ℚ) / 4

end

end A006590.P16008205108577550156

namespace A006590

/-- `(A226355(n)+3)/4` -/
def P16008205108577550156.Spec : Prop :=
  ∀ n, P16008205108577550156.a n = (A006590 (n + 1) : ℚ)

end A006590

/-! ## A006590.P5197613608540365105

`∑[A032741(n)+2]-1`
-/

namespace A006590.P5197613608540365105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A006590.P5197613608540365105

namespace A006590

/-- `∑[A032741(n)+2]-1` -/
def P5197613608540365105.Spec : Prop :=
  ∀ n, P5197613608540365105.a n = A006590 (n + 1)

end A006590

/-! ## A006590.P7214600024810200339

`A350102(n+1)-1+n`
-/

namespace A006590.P7214600024810200339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350102 (n + 1) - 1 + (n : ℤ)

end

end A006590.P7214600024810200339

namespace A006590

/-- `A350102(n+1)-1+n` -/
def P7214600024810200339.Spec : Prop :=
  ∀ n, P7214600024810200339.a n = A006590 (n + 1)

end A006590

/-! ## A006590.P9902768307172493648

`A334954(n)+a(n-1)` with `a(0)=1`
-/

namespace A006590.P9902768307172493648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A334954 n + a (n - 1)

end

end A006590.P9902768307172493648

namespace A006590

/-- `A334954(n)+a(n-1)` -/
def P9902768307172493648.Spec : Prop :=
  ∀ n, P9902768307172493648.a n = A006590 (n + 1)

end A006590

/-! ## A006590.P10324719958554619965

`∑[A000005(C(2, n+2)+n)]+n`
-/

namespace A006590.P10324719958554619965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Nat.choose 2 (n + 2) + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A006590.P10324719958554619965

namespace A006590

/-- `∑[A000005(C(2, n+2)+n)]+n` -/
def P10324719958554619965.Spec : Prop :=
  ∀ n, P10324719958554619965.a n = A006590 (n + 1)

end A006590

/-! ## A006590.P7194384753124327808

`A132106(n)+A028391(n)`
-/

namespace A006590.P7194384753124327808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132106 n + A028391 n

end

end A006590.P7194384753124327808

namespace A006590

/-- `A132106(n)+A028391(n)` -/
def P7194384753124327808.Spec : Prop :=
  ∀ n, P7194384753124327808.a n = A006590 (n + 1)

end A006590

/-! ## A006590.P16374204584539590539

`A325459(n)+A008486(n)`
-/

namespace A006590.P16374204584539590539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325459 n + A008486 n

end

end A006590.P16374204584539590539

namespace A006590

/-- `A325459(n)+A008486(n)` -/
def P16374204584539590539.Spec : Prop :=
  ∀ n, P16374204584539590539.a n = A006590 (n + 1)

end A006590

/-! ## A006590.P2626966495306057478

`∑[A000005(A028310(n))]+n`
-/

namespace A006590.P2626966495306057478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A006590.P2626966495306057478

namespace A006590

/-- `∑[A000005(A028310(n))]+n` -/
def P2626966495306057478.Spec : Prop :=
  ∀ n, P2626966495306057478.a n = A006590 (n + 1)

end A006590

/-! ## A006590.P2940186601124918651

`∑[A320111(A257088(n))]+n`
-/

namespace A006590.P2940186601124918651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (A257088 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A006590.P2940186601124918651

namespace A006590

/-- `∑[A320111(A257088(n))]+n` -/
def P2940186601124918651.Spec : Prop :=
  ∀ n, P2940186601124918651.a n = A006590 (n + 1)

end A006590

/-! ## A006590.P18274046655551515153

`A077024(n+1)+A075988(n+1)`
-/

namespace A006590.P18274046655551515153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077024 (n + 1) + A075988 (n + 1)

end

end A006590.P18274046655551515153

namespace A006590

/-- `A077024(n+1)+A075988(n+1)` -/
def P18274046655551515153.Spec : Prop :=
  ∀ n, P18274046655551515153.a n = A006590 (n + 1)

end A006590

/-!
# A006591: a(n) = Sum_{k=1..n} nearest integer to n/k (if n/k is midway between two numbers take the smaller).

The programs for A006591, the canonical program `A006591.P3134119633780843545` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006591 has offset 1).

The definition of A006591 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A006591.P3134119633780843545

`(1+n)²-A351362(n+1)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A006591

/-- `(1+n)²-A351362(n+1)` -/
def P3134119633780843545.Spec : Prop :=
  ∀ n, P3134119633780843545.a n = A006591 (n + 1)

theorem P3134119633780843545.correct : P3134119633780843545.Spec := by
  intro n
  simp only [A006591, Nat.add_sub_cancel]

end A006591

/-! ## A006591.P4922715713954964780

`A263085(n+1)+A248517(n)`
-/

namespace A006591.P4922715713954964780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263085 (n + 1) + A248517 n

end

end A006591.P4922715713954964780

namespace A006591

/-- `A263085(n+1)+A248517(n)` -/
def P4922715713954964780.Spec : Prop :=
  ∀ n, P4922715713954964780.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P4756476671170167631

`A099056(n)-A006590(n+1)`
-/

namespace A006591.P4756476671170167631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099056 n - A006590 (n + 1)

end

end A006591.P4756476671170167631

namespace A006591

/-- `A099056(n)-A006590(n+1)` -/
def P4756476671170167631.Spec : Prop :=
  ∀ n, P4756476671170167631.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P10675129847972618948

`A077024(n+1)-A069283(n+1)`
-/

namespace A006591.P10675129847972618948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077024 (n + 1) - A069283 (n + 1)

end

end A006591.P10675129847972618948

namespace A006591

/-- `A077024(n+1)-A069283(n+1)` -/
def P10675129847972618948.Spec : Prop :=
  ∀ n, P10675129847972618948.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P13077355463551422144

`A006218(Δ[n²])-A006218(n)-n`
-/

namespace A006591.P13077355463551422144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - A006218 n - (n : ℤ)

end

end A006591.P13077355463551422144

namespace A006591

/-- `A006218(Δ[n²])-A006218(n)-n` -/
def P13077355463551422144.Spec : Prop :=
  ∀ n, P13077355463551422144.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P15089652270421059538

`A006218(A005408(n))-(A006218(n)+n)`
-/

namespace A006591.P15089652270421059538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 (A005408 n).toNat - (A006218 n + (n : ℤ))

end

end A006591.P15089652270421059538

namespace A006591

/-- `A006218(A005408(n))-(A006218(n)+n)` -/
def P15089652270421059538.Spec : Prop :=
  ∀ n, P15089652270421059538.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P541379755313833243

`A006218(A317439(n+1))-(A006218(n)+n)`
-/

namespace A006591.P541379755313833243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 (A317439 (n + 1)).toNat - (A006218 n + (n : ℤ))

end

end A006591.P541379755313833243

namespace A006591

/-- `A006218(A317439(n+1))-(A006218(n)+n)` -/
def P541379755313833243.Spec : Prop :=
  ∀ n, P541379755313833243.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P7515886143961793844

`A077024(n+1)+A351355(n+1)-A351362(n+1)`
-/

namespace A006591.P7515886143961793844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077024 (n + 1) + (A351355 (n + 1) - A351362 (n + 1))

end

end A006591.P7515886143961793844

namespace A006591

/-- `A077024(n+1)+A351355(n+1)-A351362(n+1)` -/
def P7515886143961793844.Spec : Prop :=
  ∀ n, P7515886143961793844.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P13237529073340695100

`A056548(n+1)-n`
-/

namespace A006591.P13237529073340695100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056548 (n + 1) - (n : ℤ)

end

end A006591.P13237529073340695100

namespace A006591

/-- `A056548(n+1)-n` -/
def P13237529073340695100.Spec : Prop :=
  ∀ n, P13237529073340695100.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P13205990606864453438

`A056549(n+1)-(A001227(n+1)+n)`
-/

namespace A006591.P13205990606864453438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056549 (n + 1) - (A001227 (n + 1) + (n : ℤ))

end

end A006591.P13205990606864453438

namespace A006591

/-- `A056549(n+1)-(A001227(n+1)+n)` -/
def P13205990606864453438.Spec : Prop :=
  ∀ n, P13205990606864453438.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P9247279334634825376

`A263086(2*n+1)-(A006218(2*n+1)+n)`
-/

namespace A006591.P9247279334634825376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263086 (2 * n + 1) - (A006218 (2 * n + 1) + (n : ℤ))

end

end A006591.P9247279334634825376

namespace A006591

/-- `A263086(2*n+1)-(A006218(2*n+1)+n)` -/
def P9247279334634825376.Spec : Prop :=
  ∀ n, P9247279334634825376.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P270316051008087463

`A060831(Δ[n²])-n`
-/

namespace A006591.P270316051008087463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060831 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - (n : ℤ)

end

end A006591.P270316051008087463

namespace A006591

/-- `A060831(Δ[n²])-n` -/
def P270316051008087463.Spec : Prop :=
  ∀ n, P270316051008087463.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P1440617371736911632

`A248517(Δ[n²])+n+1`
-/

namespace A006591.P1440617371736911632
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248517 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + (n + 1 : ℤ)

end

end A006591.P1440617371736911632

namespace A006591

/-- `A248517(Δ[n²])+n+1` -/
def P1440617371736911632.Spec : Prop :=
  ∀ n, P1440617371736911632.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P3809235989576578300

`∑[A129574(2*n+1)]-n`
-/

namespace A006591.P3809235989576578300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129574 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A006591.P3809235989576578300

namespace A006591

/-- `∑[A129574(2*n+1)]-n` -/
def P3809235989576578300.Spec : Prop :=
  ∀ n, P3809235989576578300.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P7835208089403734836

`A248517(2*n+1)+1+n`
-/

namespace A006591.P7835208089403734836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248517 (2 * n + 1) + 1 + (n : ℤ)

end

end A006591.P7835208089403734836

namespace A006591

/-- `A248517(2*n+1)+1+n` -/
def P7835208089403734836.Spec : Prop :=
  ∀ n, P7835208089403734836.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P13427404517854508234

`record[A060831(A000265(n+1))]-n`
-/

namespace A006591.P13427404517854508234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060831 (A000265 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A006591.P13427404517854508234

namespace A006591

/-- `record[A060831(A000265(n+1))]-n` -/
def P13427404517854508234.Spec : Prop :=
  ∀ n, P13427404517854508234.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P1905963121257865145

`record[A060831(A006257(n+1))]-n`
-/

namespace A006591.P1905963121257865145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060831 (A006257 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A006591.P1905963121257865145

namespace A006591

/-- `record[A060831(A006257(n+1))]-n` -/
def P1905963121257865145.Spec : Prop :=
  ∀ n, P1905963121257865145.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P42854830014752702

`record[A248517(n)+A215495(n)]-n`
-/

namespace A006591.P42854830014752702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248517 n + A215495 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A006591.P42854830014752702

namespace A006591

/-- `record[A248517(n)+A215495(n)]-n` -/
def P42854830014752702.Spec : Prop :=
  ∀ n, P42854830014752702.a n = A006591 (n + 1)

end A006591

/-! ## A006591.P9790138750954554461

`A060831(2*n+1)+A001489(n+1)+1`
-/

namespace A006591.P9790138750954554461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060831 (2 * n + 1) + A001489 (n + 1) + 1

end

end A006591.P9790138750954554461

namespace A006591

/-- `A060831(2*n+1)+A001489(n+1)+1` -/
def P9790138750954554461.Spec : Prop :=
  ∀ n, P9790138750954554461.a n = A006591 (n + 1)

end A006591

/-!
# A006592: a(n) = 10*n^3 - 6*n^2.

The programs for A006592, the canonical program `A006592.P16309854090343874468` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006592 has offset 0).

The definition of A006592 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*n^3-6*n²` (program `A006592.P16309854090343874468`, by `A006592.P16309854090343874468.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006592.P16309854090343874468

`10*n^3-6*n²`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006592

/-- `10*n^3-6*n²` -/
def P16309854090343874468.Spec : Prop :=
  ∀ n, P16309854090343874468.a n = A006592 n

theorem P16309854090343874468.correct : P16309854090343874468.Spec := by
  intro n
  simp only [A006592]

end A006592

/-! ## A006592.P7499051173060135866

`ogf((4x+40x^2+16x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A006592.P7499051173060135866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 40, 16] [1, -4, 6, -4, 1] n

end

end A006592.P7499051173060135866

namespace A006592

/-- `ogf((4x+40x^2+16x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P7499051173060135866.Spec : Prop :=
  ∀ n, P7499051173060135866.a n = A006592 n

/-- Found by the tactic `generating_function`. -/
theorem P7499051173060135866.correct : P7499051173060135866.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006592, Nat.add_sub_cancel, A006592.P7499051173060135866.a, A006592.P16309854090343874468.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A006592

/-! ## A006592.P9132610328899823080

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=4, a(2)=56, a(3)=216`
-/

namespace A006592.P9132610328899823080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4, 56, 216] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A006592.P9132610328899823080

namespace A006592

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P9132610328899823080.Spec : Prop :=
  ∀ n, P9132610328899823080.a n = A006592 n

/-- Found by the tactic `recursion_induction`. -/
theorem P9132610328899823080.correct : P9132610328899823080.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A006592, Nat.add_sub_cancel, A006592.P9132610328899823080.a, A006592.P16309854090343874468.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A006592, Nat.add_sub_cancel, A006592.P9132610328899823080.a, A006592.P16309854090343874468.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A006592

/-! ## A006592.P6098089347579037559

`4*A006597(n)`
-/

namespace A006592.P6098089347579037559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A006597 n

end

end A006592.P6098089347579037559

namespace A006592

/-- `4*A006597(n)` -/
def P6098089347579037559.Spec : Prop :=
  ∀ n, P6098089347579037559.a n = A006592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6098089347579037559.correct : P6098089347579037559.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006592] [A006592.P6098089347579037559.a, A006592.P16309854090343874468.a] [A006597, A006597.P2209000041902773856.a]

end A006592

/-! ## A006592.P12684069750139934841

`(5*C(2*n, 2)-n)*n`
-/

namespace A006592.P12684069750139934841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((5 * Nat.choose (2 * n) 2 : ℤ) - (n : ℤ)) * (n : ℤ)

end

end A006592.P12684069750139934841

namespace A006592

/-- `(5*C(2*n, 2)-n)*n` -/
def P12684069750139934841.Spec : Prop :=
  ∀ n, P12684069750139934841.a n = A006592 n

/-- Found by the tactic `unfold_references`. -/
theorem P12684069750139934841.correct : P12684069750139934841.Spec := by
  intro n
  simp only [A006592, Nat.add_sub_cancel, A006592.P12684069750139934841.a, A006592.P16309854090343874468.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A006592

/-! ## A006592.P14087297391229050001

`4*(5*C(n, 2)+n)*n`
-/

namespace A006592.P14087297391229050001
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * ((5 * Nat.choose n 2 + n) * n)

end

end A006592.P14087297391229050001

namespace A006592

/-- `4*(5*C(n, 2)+n)*n` -/
def P14087297391229050001.Spec : Prop :=
  ∀ n, (P14087297391229050001.a n : ℤ) = A006592 n

/-- Found by the tactic `unfold_references`. -/
theorem P14087297391229050001.correct : P14087297391229050001.Spec := by
  intro n
  simp only [A006592, Nat.add_sub_cancel, A006592.P14087297391229050001.a, A006592.P16309854090343874468.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A006592

/-! ## A006592.P8723939588004920842

`lcm(4, (10*n-6)*n*n)`
-/

namespace A006592.P8723939588004920842
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 (((10 * n : ℤ) - 6) * (n : ℤ) * (n : ℤ))

end

end A006592.P8723939588004920842

namespace A006592

/-- `lcm(4, (10*n-6)*n*n)` -/
def P8723939588004920842.Spec : Prop :=
  ∀ n, (P8723939588004920842.a n : ℤ) = A006592 n

end A006592

/-! ## A006592.P8901659785398296501

`4*n*∑[a(n-1)+5]` with `a(0)=0, a(1)=1`
-/

namespace A006592.P8901659785398296501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006592.P8901659785398296501

namespace A006592

/-- `4*n*∑[a(n-1)+5]` -/
def P8901659785398296501.Spec : Prop :=
  ∀ n, (P8901659785398296501.a n : ℤ) = A006592 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8901659785398296501.correct : P8901659785398296501.Spec := by
  sequence_tactic Tactics.keepers_merged [A006592] [A006592.P8901659785398296501.f1, A006592.P8901659785398296501.a, A006592.P16309854090343874468.a] []

end A006592

/-! ## A006592.P13161447602228727376

`n*A153784(n)`
-/

namespace A006592.P13161447602228727376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A153784 n

end

end A006592.P13161447602228727376

namespace A006592

/-- `n*A153784(n)` -/
def P13161447602228727376.Spec : Prop :=
  ∀ n, P13161447602228727376.a n = A006592 n

/-- Found by the tactic `unfold_references`. -/
theorem P13161447602228727376.correct : P13161447602228727376.Spec := by
  intro n
  simp only [A006592, Nat.add_sub_cancel, A006592.P13161447602228727376.a, A006592.P16309854090343874468.a, A153784, A153784.P16889375824211601871.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A006592

/-! ## A006592.P1955475918367554474

`2*n*A135706(n)`
-/

namespace A006592.P1955475918367554474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) * A135706 n)

end

end A006592.P1955475918367554474

namespace A006592

/-- `2*n*A135706(n)` -/
def P1955475918367554474.Spec : Prop :=
  ∀ n, P1955475918367554474.a n = A006592 n

/-- Found by the tactic `unfold_references`. -/
theorem P1955475918367554474.correct : P1955475918367554474.Spec := by
  intro n
  simp only [A006592, Nat.add_sub_cancel, A006592.P1955475918367554474.a, A006592.P16309854090343874468.a, A135706, A135706.P11401560679944584335.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A006592

/-! ## A006592.P2554601703432003743

`4*n*A000566(n)`
-/

namespace A006592.P2554601703432003743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n : ℤ) * A000566 n)

end

end A006592.P2554601703432003743

namespace A006592

/-- `4*n*A000566(n)` -/
def P2554601703432003743.Spec : Prop :=
  ∀ n, P2554601703432003743.a n = A006592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2554601703432003743.correct : P2554601703432003743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006592] [A006592.P2554601703432003743.a, A006592.P16309854090343874468.a] [A000566, A000566.P16729495925051193587.a]

end A006592

/-! ## A006592.P2229533738484929942

`n*(A152745(n)-n)`
-/

namespace A006592.P2229533738484929942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A152745 n - (n : ℤ))

end

end A006592.P2229533738484929942

namespace A006592

/-- `n*(A152745(n)-n)` -/
def P2229533738484929942.Spec : Prop :=
  ∀ n, P2229533738484929942.a n = A006592 n

/-- Found by the tactic `unfold_references`. -/
theorem P2229533738484929942.correct : P2229533738484929942.Spec := by
  intro n
  simp only [A006592, Nat.add_sub_cancel, A006592.P2229533738484929942.a, A006592.P16309854090343874468.a, A152745, A152745.P16319448158655216416.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A006592

/-! ## A006592.P15555963803429794129

`abs(n*4*(1-A192136(n)))`
-/

namespace A006592.P15555963803429794129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) * (4 * (1 - A192136 n))|

end

end A006592.P15555963803429794129

namespace A006592

/-- `abs(n*4*(1-A192136(n)))` -/
def P15555963803429794129.Spec : Prop :=
  ∀ n, P15555963803429794129.a n = A006592 n

end A006592

/-! ## A006592.P13422418972195321330

`n*(5*n-3)*A004277(n)`
-/

namespace A006592.P13422418972195321330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((5 * n : ℤ) - 3) * A004277 n

end

end A006592.P13422418972195321330

namespace A006592

/-- `n*(5*n-3)*A004277(n)` -/
def P13422418972195321330.Spec : Prop :=
  ∀ n, P13422418972195321330.a n = A006592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13422418972195321330.correct : P13422418972195321330.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006592] [A006592.P13422418972195321330.a, A006592.P16309854090343874468.a] [A004277, A004277.P16884561295845951342.a]

end A006592

/-! ## A006592.P3322206131301537709

`n*(5*n-3)*A005843(n)`
-/

namespace A006592.P3322206131301537709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((5 * n : ℤ) - 3) * A005843 n

end

end A006592.P3322206131301537709

namespace A006592

/-- `n*(5*n-3)*A005843(n)` -/
def P3322206131301537709.Spec : Prop :=
  ∀ n, P3322206131301537709.a n = A006592 n

/-- Found by the tactic `unfold_references`. -/
theorem P3322206131301537709.correct : P3322206131301537709.Spec := by
  intro n
  simp only [A006592, Nat.add_sub_cancel, A006592.P3322206131301537709.a, A006592.P16309854090343874468.a, A005843, A005843.P3167286115683555970.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A006592

/-! ## A006592.P4075161107482010695

`A000566(n)*A008574(n)`
-/

namespace A006592.P4075161107482010695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000566 n * A008574 n

end

end A006592.P4075161107482010695

namespace A006592

/-- `A000566(n)*A008574(n)` -/
def P4075161107482010695.Spec : Prop :=
  ∀ n, P4075161107482010695.a n = A006592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4075161107482010695.correct : P4075161107482010695.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006592] [A006592.P4075161107482010695.a, A006592.P16309854090343874468.a] [A000566, A000566.P16729495925051193587.a, A008574, A008574.P1300280032690682112.a]

end A006592

/-! ## A006592.P8089835753929175844

`A000566(n)*A008586(n)`
-/

namespace A006592.P8089835753929175844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000566 n * A008586 n

end

end A006592.P8089835753929175844

namespace A006592

/-- `A000566(n)*A008586(n)` -/
def P8089835753929175844.Spec : Prop :=
  ∀ n, P8089835753929175844.a n = A006592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8089835753929175844.correct : P8089835753929175844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006592] [A006592.P8089835753929175844.a, A006592.P16309854090343874468.a] [A000566, A000566.P16729495925051193587.a, A008586, A008586.P15642444062404201100.a]

end A006592

/-! ## A006592.P17198687599290579549

`A004277(n)*A135706(n)`
-/

namespace A006592.P17198687599290579549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n * A135706 n

end

end A006592.P17198687599290579549

namespace A006592

/-- `A004277(n)*A135706(n)` -/
def P17198687599290579549.Spec : Prop :=
  ∀ n, P17198687599290579549.a n = A006592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17198687599290579549.correct : P17198687599290579549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006592] [A006592.P17198687599290579549.a, A006592.P16309854090343874468.a] [A004277, A004277.P16884561295845951342.a, A135706, A135706.P11401560679944584335.a]

end A006592

/-! ## A006592.P4588048548150202704

`A005843(n)*A135706(n)`
-/

namespace A006592.P4588048548150202704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n * A135706 n

end

end A006592.P4588048548150202704

namespace A006592

/-- `A005843(n)*A135706(n)` -/
def P4588048548150202704.Spec : Prop :=
  ∀ n, P4588048548150202704.a n = A006592 n

/-- Found by the tactic `unfold_references`. -/
theorem P4588048548150202704.correct : P4588048548150202704.Spec := by
  intro n
  simp only [A006592, Nat.add_sub_cancel, A006592.P4588048548150202704.a, A006592.P16309854090343874468.a, A005843, A005843.P3167286115683555970.a, A135706, A135706.P11401560679944584335.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A006592

/-! ## A006592.P11658858021763223925

`4*A140462(3*n)`
-/

namespace A006592.P11658858021763223925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A140462 (3 * n)

end

end A006592.P11658858021763223925

namespace A006592

/-- `4*A140462(3*n)` -/
def P11658858021763223925.Spec : Prop :=
  ∀ n, P11658858021763223925.a n = A006592 n

end A006592

/-!
# A006593: Least number which is side of n Pythagorean triples.

The programs for A006593, there is no canonical definition to state claims against.
-/

/-! ## A006593.P16484540684501919029

`fo[A046081(n+1)-1]+1`
-/

namespace A006593.P16484540684501919029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046081 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A006593.P16484540684501919029

/-! ## A006593.P12163089221856885697

`A201643(A267099(n+1))+A049610(n)`
-/

namespace A006593.P12163089221856885697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201643 (A267099 (n + 1)).toNat + A049610 n

end

end A006593.P12163089221856885697

/-!
# A006594: A Beatty sequence: floor(n*(1 + 1/e)).

The programs for A006594, the canonical program `A006594.P9683677640447089103` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006594 has offset 1).

The definition of A006594 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((n+1)*(1+1/e))` (program `A006594.P9683677640447089103`, by `A006594.P9683677640447089103.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006594.P9683677640447089103

`floor((n+1)*(1+1/e))`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006594

/-- `floor((n+1)*(1+1/e))` -/
def P9683677640447089103.Spec : Prop :=
  ∀ n, P9683677640447089103.a n = A006594 (n + 1)

theorem P9683677640447089103.correct : P9683677640447089103.Spec := by
  intro n
  simp only [A006594, Nat.add_sub_cancel]

end A006594

/-! ## A006594.P8517026283434445715

`floor(C(n+1, n)/e)+1+n`
-/

namespace A006594.P8517026283434445715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (n + 1) n : ℝ) / Real.exp 1⌋ + (1 + n : ℤ)

end

end A006594.P8517026283434445715

namespace A006594

/-- `floor(C(n+1, n)/e)+1+n` -/
def P8517026283434445715.Spec : Prop :=
  ∀ n, P8517026283434445715.a n = A006594 (n + 1)

end A006594

/-! ## A006594.P9811151166603332919

`1+n-ceil(xor(n, -1)*exp(-1))`
-/

namespace A006594.P9811151166603332919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) - ⌈(Int.xor (n : ℤ) (-1) : ℝ) * Real.exp (-1 : ℝ)⌉

end

end A006594.P9811151166603332919

namespace A006594

/-- `1+n-ceil(xor(n, -1)*exp(-1))` -/
def P9811151166603332919.Spec : Prop :=
  ∀ n, P9811151166603332919.a n = A006594 (n + 1)

end A006594

/-! ## A006594.P1812839636703562061

`comp[A022843(n)+n]`
-/

namespace A006594.P1812839636703562061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022843 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A006594.P1812839636703562061

namespace A006594

/-- `comp[A022843(n)+n]` -/
def P1812839636703562061.Spec : Prop :=
  ∀ n, (P1812839636703562061.a n : ℤ) = A006594 (n + 1)

end A006594

/-! ## A006594.P10035417291613214247

`∑[1+Δ[A032634(n)]]`
-/

namespace A006594.P10035417291613214247
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032634 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006594.P10035417291613214247

namespace A006594

/-- `∑[1+Δ[A032634(n)]]` -/
def P10035417291613214247.Spec : Prop :=
  ∀ n, P10035417291613214247.a n = A006594 (n + 1)

end A006594

/-! ## A006594.P10635725786011831313

`n+1+A032634(n+1)`
-/

namespace A006594.P10635725786011831313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A032634 (n + 1)

end

end A006594.P10635725786011831313

namespace A006594

/-- `n+1+A032634(n+1)` -/
def P10635725786011831313.Spec : Prop :=
  ∀ n, P10635725786011831313.a n = A006594 (n + 1)

end A006594

/-! ## A006594.P17494871259817771364

`A292647(n+1)-(n+1)`
-/

namespace A006594.P17494871259817771364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292647 (n + 1) - (n + 1 : ℤ)

end

end A006594.P17494871259817771364

namespace A006594

/-- `A292647(n+1)-(n+1)` -/
def P17494871259817771364.Spec : Prop :=
  ∀ n, P17494871259817771364.a n = A006594 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17494871259817771364.correct : P17494871259817771364.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006594] [A006594.P17494871259817771364.a, A006594.P9683677640447089103.a] [A292647, A292647.P9286592926911121667.a]

end A006594

/-! ## A006594.P5175771078973282744

`∑[char[A022843(n+1)]+1]`
-/

namespace A006594.P5175771078973282744
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022843 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006594.P5175771078973282744

namespace A006594

/-- `∑[char[A022843(n+1)]+1]` -/
def P5175771078973282744.Spec : Prop :=
  ∀ n, (P5175771078973282744.a n : ℤ) = A006594 (n + 1)

end A006594

/-! ## A006594.P16502109180723447039

`comp[A000572(n+1)-1]+1`
-/

namespace A006594.P16502109180723447039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000572 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A006594.P16502109180723447039

namespace A006594

/-- `comp[A000572(n+1)-1]+1` -/
def P16502109180723447039.Spec : Prop :=
  ∀ n, (P16502109180723447039.a n : ℤ) = A006594 (n + 1)

end A006594

/-! ## A006594.P6318402784676658559

`∑[char[∑[A276859(n+1)]]+1]`
-/

namespace A006594.P6318402784676658559
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276859 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006594.P6318402784676658559

namespace A006594

/-- `∑[char[∑[A276859(n+1)]]+1]` -/
def P6318402784676658559.Spec : Prop :=
  ∀ n, (P6318402784676658559.a n : ℤ) = A006594 (n + 1)

end A006594

/-! ## A006594.P16799007385345488427

`∑[char[A184589(n+1)+1]+1]`
-/

namespace A006594.P16799007385345488427
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184589 (n + 1) + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006594.P16799007385345488427

namespace A006594

/-- `∑[char[A184589(n+1)+1]+1]` -/
def P16799007385345488427.Spec : Prop :=
  ∀ n, (P16799007385345488427.a n : ℤ) = A006594 (n + 1)

end A006594

/-! ## A006594.P17849375874070563954

`∑[A032662(Δ[A032634(n)])]`
-/

namespace A006594.P17849375874070563954
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032634 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006594.P17849375874070563954

namespace A006594

/-- `∑[A032662(Δ[A032634(n)])]` -/
def P17849375874070563954.Spec : Prop :=
  ∀ n, P17849375874070563954.a n = A006594 (n + 1)

end A006594

/-! ## A006594.P7354615338712746556

`A016789(n)-A292663(n+1)`
-/

namespace A006594.P7354615338712746556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n - A292663 (n + 1)

end

end A006594.P7354615338712746556

namespace A006594

/-- `A016789(n)-A292663(n+1)` -/
def P7354615338712746556.Spec : Prop :=
  ∀ n, P7354615338712746556.a n = A006594 (n + 1)

end A006594

/-! ## A006594.P2831451659511965013

`Δ[A022786(n+1)]+n`
-/

namespace A006594.P2831451659511965013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022786 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A006594.P2831451659511965013

namespace A006594

/-- `Δ[A022786(n+1)]+n` -/
def P2831451659511965013.Spec : Prop :=
  ∀ n, P2831451659511965013.a n = A006594 (n + 1)

end A006594

/-! ## A006594.P6300471825327400385

`filter[A132440(n), A144610(#)]`
-/

namespace A006594.P6300471825327400385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132440 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A144610 (f1 j).toNat = 1) n)

end

end A006594.P6300471825327400385

namespace A006594

/-- `filter[A132440(n), A144610(#)]` -/
def P6300471825327400385.Spec : Prop :=
  ∀ n, P6300471825327400385.a n = A006594 (n + 1)

end A006594

/-! ## A006594.P18104864685367100324

`filter[A134402(n+1), A144610(#)]`
-/

namespace A006594.P18104864685367100324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134402 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A144610 (f1 j).toNat = 1) n)

end

end A006594.P18104864685367100324

namespace A006594

/-- `filter[A134402(n+1), A144610(#)]` -/
def P18104864685367100324.Spec : Prop :=
  ∀ n, P18104864685367100324.a n = A006594 (n + 1)

end A006594

/-! ## A006594.P3675788666566403487

`filter[A130460(n+2), A144610(#)]`
-/

namespace A006594.P3675788666566403487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130460 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A144610 (f1 j).toNat = 1) n)

end

end A006594.P3675788666566403487

namespace A006594

/-- `filter[A130460(n+2), A144610(#)]` -/
def P3675788666566403487.Spec : Prop :=
  ∀ n, P3675788666566403487.a n = A006594 (n + 1)

end A006594

/-! ## A006594.P11733644585309784423

`filter[A218234(n), A144610(#)]`
-/

namespace A006594.P11733644585309784423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218234 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A144610 (f1 j).toNat = 1) n)

end

end A006594.P11733644585309784423

namespace A006594

/-- `filter[A218234(n), A144610(#)]` -/
def P11733644585309784423.Spec : Prop :=
  ∀ n, P11733644585309784423.a n = A006594 (n + 1)

end A006594

/-!
# A006595: a(n) = (n+2)!/4 + n!/2.

The programs for A006595, the canonical program `A006595.P14384664050802915494` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006595 has offset 0).

The definition of A006595 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A006595.P14384664050802915494

`(n+2)!/4+n!/2`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006595

/-- `(n+2)!/4+n!/2` -/
def P14384664050802915494.Spec : Prop :=
  ∀ n, P14384664050802915494.a n = (A006595 n : ℚ)

end A006595

/-! ## A006595.P10766896159645465749

`(n+2)*a(n-1)-(n-1)!` with `a(0)=1`
-/

namespace A006595.P10766896159645465749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 2 : ℤ) * a (n - 1) - (Nat.factorial ((n : ℤ) - 1).toNat : ℤ)

end

end A006595.P10766896159645465749

namespace A006595

/-- `(n+2)*a(n-1)-(n-1)!` -/
def P10766896159645465749.Spec : Prop :=
  ∀ n, P10766896159645465749.a n = A006595 n

end A006595

/-! ## A006595.P6938013332000129149

`∏[1-char[1]+n]+n*a(n-1)` with `a(0)=1`
-/

namespace A006595.P6938013332000129149
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∏ j ∈ Finset.range (n + 1), f1 j + (n : ℤ) * a (n - 1)

end

end A006595.P6938013332000129149

namespace A006595

/-- `∏[1-char[1]+n]+n*a(n-1)` -/
def P6938013332000129149.Spec : Prop :=
  ∀ n, P6938013332000129149.a n = A006595 n

end A006595

/-! ## A006595.P17596532807513993776

`ceil(A187742(n+1)/2)`
-/

namespace A006595.P17596532807513993776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A187742 (n + 1) : ℚ) / 2⌉

end

end A006595.P17596532807513993776

namespace A006595

/-- `ceil(A187742(n+1)/2)` -/
def P17596532807513993776.Spec : Prop :=
  ∀ n, P17596532807513993776.a n = A006595 n

end A006595

/-! ## A006595.P12530728180952562509

`A059418(∑[1+n]+2)`
-/

namespace A006595.P12530728180952562509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059418 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A006595.P12530728180952562509

namespace A006595

/-- `A059418(∑[1+n]+2)` -/
def P12530728180952562509.Spec : Prop :=
  ∀ n, P12530728180952562509.a n = A006595 n

end A006595

/-! ## A006595.P3661291861929739436

`A001809(n)+(n+1)!`
-/

namespace A006595.P3661291861929739436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001809 n + (Nat.factorial (n + 1) : ℤ)

end

end A006595.P3661291861929739436

namespace A006595

/-- `A001809(n)+(n+1)!` -/
def P3661291861929739436.Spec : Prop :=
  ∀ n, P3661291861929739436.a n = A006595 n

end A006595

/-! ## A006595.P17667717270797439647

`A138772(n+1)+n!`
-/

namespace A006595.P17667717270797439647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138772 (n + 1) + (Nat.factorial n : ℤ)

end

end A006595.P17667717270797439647

namespace A006595

/-- `A138772(n+1)+n!` -/
def P17667717270797439647.Spec : Prop :=
  ∀ n, P17667717270797439647.a n = A006595 n

end A006595

/-! ## A006595.P1465738723170439222

`n!*∑[A028310(n)+1]/2`
-/

namespace A006595.P1465738723170439222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((Nat.factorial n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) : ℚ) / 2

end

end A006595.P1465738723170439222

namespace A006595

/-- `n!*∑[A028310(n)+1]/2` -/
def P1465738723170439222.Spec : Prop :=
  ∀ n, P1465738723170439222.a n = (A006595 n : ℚ)

end A006595

/-! ## A006595.P10445752900420663959

`(∑[n+1]+1)*A000142(n)/2`
-/

namespace A006595.P10445752900420663959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ) * A000142 n : ℚ) / 2

end

end A006595.P10445752900420663959

namespace A006595

/-- `(∑[n+1]+1)*A000142(n)/2` -/
def P10445752900420663959.Spec : Prop :=
  ∀ n, P10445752900420663959.a n = (A006595 n : ℚ)

end A006595

/-! ## A006595.P1120898056298450655

`A001809(n)+A000142(n+1)`
-/

namespace A006595.P1120898056298450655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001809 n + A000142 (n + 1)

end

end A006595.P1120898056298450655

namespace A006595

/-- `A001809(n)+A000142(n+1)` -/
def P1120898056298450655.Spec : Prop :=
  ∀ n, P1120898056298450655.a n = A006595 n

end A006595

/-!
# A006596: Numbers k such that (2^(2*k+1) - 2^(k+1) + 1)/5 is prime.

The programs for A006596, there is no canonical definition to state claims against.
-/

/-! ## A006596.P13716553052562857583

`(A125742(n+1)-1)/2`
-/

namespace A006596.P13716553052562857583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A125742 (n + 1) - 1 : ℚ) / 2

end

end A006596.P13716553052562857583

/-! ## A006596.P11044225070167722595

`floor(A125742(n+1)/2)`
-/

namespace A006596.P11044225070167722595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A125742 (n + 1) : ℚ) / 2⌋

end

end A006596.P11044225070167722595

/-! ## A006596.P15978511360343151095

`A046073(A125742(n+1))`
-/

namespace A006596.P15978511360343151095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046073 (A125742 (n + 1)).toNat

end

end A006596.P15978511360343151095

/-! ## A006596.P5964684649436723043

`A014682(A125742(n+1)-1)`
-/

namespace A006596.P5964684649436723043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A125742 (n + 1) - 1).toNat

end

end A006596.P5964684649436723043

/-! ## A006596.P1271161452574210380

`A305425(A125742(n+1)-1)`
-/

namespace A006596.P1271161452574210380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305425 (A125742 (n + 1) - 1).toNat

end

end A006596.P1271161452574210380

/-!
# A006597: a(n) = n^2*(5*n-3)/2.

The programs for A006597, the canonical program `A006597.P2209000041902773856` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A006597 has offset 0).

The definition of A006597 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*(5*n-3)/2` (program `A006597.P14343732322252060481`, by `A006597.P14343732322252060481.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A006597.P14343732322252060481

`n²*(5*n-3)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A006597.P14343732322252060481
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * ((5 * n : ℤ) - 3) : ℚ) / 2

end

end A006597.P14343732322252060481

namespace A006597

/-- `n²*(5*n-3)/2` -/
def P14343732322252060481.Spec : Prop :=
  ∀ n, P14343732322252060481.a n = (A006597 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14343732322252060481.correct : P14343732322252060481.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A006597, Nat.add_sub_cancel, A006597.P14343732322252060481.a, A006597.P2209000041902773856.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A006597, Nat.add_sub_cancel, A006597.P14343732322252060481.a, A006597.P2209000041902773856.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A006597

/-! ## A006597.P15956571146505018745

`ogf((x+10x^2+4x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A006597.P15956571146505018745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 10, 4] [1, -4, 6, -4, 1] n

end

end A006597.P15956571146505018745

namespace A006597

/-- `ogf((x+10x^2+4x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P15956571146505018745.Spec : Prop :=
  ∀ n, P15956571146505018745.a n = A006597 n

/-- Found by the tactic `generating_function`. -/
theorem P15956571146505018745.correct : P15956571146505018745.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A006597, Nat.add_sub_cancel, A006597.P15956571146505018745.a, A006597.P2209000041902773856.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A006597

/-! ## A006597.P2209000041902773856

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=14, a(3)=54`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A006597

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P2209000041902773856.Spec : Prop :=
  ∀ n, P2209000041902773856.a n = A006597 n

theorem P2209000041902773856.correct : P2209000041902773856.Spec := by
  intro n
  simp only [A006597]

end A006597

/-! ## A006597.P5738455373688878229

`∑{#}[n-1, n*(5*#+1)]`
-/

namespace A006597.P5738455373688878229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, n * (5 * k + 1)

end

end A006597.P5738455373688878229

namespace A006597

/-- `∑{#}[n-1, n*(5*#+1)]` -/
def P5738455373688878229.Spec : Prop :=
  ∀ n, (P5738455373688878229.a n : ℤ) = A006597 n

end A006597

/-! ## A006597.P6140278412312865835

`(5*C(n, 2)+n)*n`
-/

namespace A006597.P6140278412312865835
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (5 * Nat.choose n 2 + n) * n

end

end A006597.P6140278412312865835

namespace A006597

/-- `(5*C(n, 2)+n)*n` -/
def P6140278412312865835.Spec : Prop :=
  ∀ n, (P6140278412312865835.a n : ℤ) = A006597 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6140278412312865835.correct : P6140278412312865835.Spec := by
  sequence_tactic Tactics.keepers_merged [A006597] [A006597.P6140278412312865835.a, A006597.P2209000041902773856.a] []

end A006597

/-! ## A006597.P1089225079087963723

`n*∑[comp[gcd(5, n)+n]]`
-/

namespace A006597.P1089225079087963723
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 5 n + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006597.P1089225079087963723

namespace A006597

/-- `n*∑[comp[gcd(5, n)+n]]` -/
def P1089225079087963723.Spec : Prop :=
  ∀ n, (P1089225079087963723.a n : ℤ) = A006597 n

end A006597

/-! ## A006597.P6569054848823231496

`n*∑[a(n-1)+5]` with `a(0)=0, a(1)=1`
-/

namespace A006597.P6569054848823231496
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006597.P6569054848823231496

namespace A006597

/-- `n*∑[a(n-1)+5]` -/
def P6569054848823231496.Spec : Prop :=
  ∀ n, (P6569054848823231496.a n : ℤ) = A006597 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6569054848823231496.correct : P6569054848823231496.Spec := by
  sequence_tactic Tactics.keepers_merged [A006597] [A006597.P6569054848823231496.f1, A006597.P6569054848823231496.a, A006597.P2209000041902773856.a] []

end A006597

/-! ## A006597.P7640074689348546725

`∑[∑[ogf((x+10x^2+4x^3)/(1-2x+x^2))]]`
-/

namespace A006597.P7640074689348546725
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 10, 4] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006597.P7640074689348546725

namespace A006597

/-- `∑[∑[ogf((x+10x^2+4x^3)/(1-2x+x^2))]]` -/
def P7640074689348546725.Spec : Prop :=
  ∀ n, P7640074689348546725.a n = A006597 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7640074689348546725.correct : P7640074689348546725.Spec := by
  sequence_tactic Tactics.keepers_merged [A006597] [A006597.P7640074689348546725.f2, A006597.P7640074689348546725.f1, A006597.P7640074689348546725.a, A006597.P2209000041902773856.a] []

end A006597

/-! ## A006597.P11613080866701666731

`n*(4-∑[a(n-1)-5])` with `a(0)=4`
-/

namespace A006597.P11613080866701666731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  f1 (n - 1) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (4 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A006597.P11613080866701666731

namespace A006597

/-- `n*(4-∑[a(n-1)-5])` -/
def P11613080866701666731.Spec : Prop :=
  ∀ n, P11613080866701666731.a n = A006597 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11613080866701666731.correct : P11613080866701666731.Spec := by
  sequence_tactic Tactics.keepers_merged [A006597] [A006597.P11613080866701666731.f1, A006597.P11613080866701666731.a, A006597.P2209000041902773856.a] []

end A006597

/-! ## A006597.P16103304855940664404

`n*(5*C(2*n, 2)-n)/4`
-/

namespace A006597.P16103304855940664404
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (((5 * Nat.choose (2 * n) 2 : ℤ) - (n : ℤ) : ℚ) / 4)

end

end A006597.P16103304855940664404

namespace A006597

/-- `n*(5*C(2*n, 2)-n)/4` -/
def P16103304855940664404.Spec : Prop :=
  ∀ n, P16103304855940664404.a n = (A006597 n : ℚ)

end A006597

/-! ## A006597.P16734720444337601675

`n*A000566(n)`
-/

namespace A006597.P16734720444337601675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000566 n

end

end A006597.P16734720444337601675

namespace A006597

/-- `n*A000566(n)` -/
def P16734720444337601675.Spec : Prop :=
  ∀ n, P16734720444337601675.a n = A006597 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16734720444337601675.correct : P16734720444337601675.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006597] [A006597.P16734720444337601675.a, A006597.P2209000041902773856.a] [A000566, A000566.P16729495925051193587.a]

end A006597

/-! ## A006597.P15420861882861346824

`n*(A192136(n)-1)`
-/

namespace A006597.P15420861882861346824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A192136 n - 1)

end

end A006597.P15420861882861346824

namespace A006597

/-- `n*(A192136(n)-1)` -/
def P15420861882861346824.Spec : Prop :=
  ∀ n, P15420861882861346824.a n = A006597 n

end A006597

/-! ## A006597.P6988244777034015280

`n/2*A135706(n)`
-/

namespace A006597.P6988244777034015280
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A135706 n : ℚ)

end

end A006597.P6988244777034015280

namespace A006597

/-- `n/2*A135706(n)` -/
def P6988244777034015280.Spec : Prop :=
  ∀ n, P6988244777034015280.a n = (A006597 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P6988244777034015280.correct : P6988244777034015280.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A006597, Nat.add_sub_cancel, A006597.P6988244777034015280.a, A006597.P2209000041902773856.a, A135706, A135706.P11401560679944584335.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A006597, Nat.add_sub_cancel, A006597.P6988244777034015280.a, A006597.P2209000041902773856.a, A135706, A135706.P11401560679944584335.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A006597

/-! ## A006597.P17215634507145968765

`n/3*A152773(n)`
-/

namespace A006597.P17215634507145968765
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 3 * (A152773 n : ℚ)

end

end A006597.P17215634507145968765

namespace A006597

/-- `n/3*A152773(n)` -/
def P17215634507145968765.Spec : Prop :=
  ∀ n, P17215634507145968765.a n = (A006597 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17215634507145968765.correct : P17215634507145968765.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006597] [A006597.P17215634507145968765.a, A006597.P2209000041902773856.a] [A152773, A152773.P4356461927346527955.a]

end A006597

/-! ## A006597.P44005148910863845

`n/4*A153784(n)`
-/

namespace A006597.P44005148910863845
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 4 * (A153784 n : ℚ)

end

end A006597.P44005148910863845

namespace A006597

/-- `n/4*A153784(n)` -/
def P44005148910863845.Spec : Prop :=
  ∀ n, P44005148910863845.a n = (A006597 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P44005148910863845.correct : P44005148910863845.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A006597, Nat.add_sub_cancel, A006597.P44005148910863845.a, A006597.P2209000041902773856.a, A153784, A153784.P16889375824211601871.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A006597, Nat.add_sub_cancel, A006597.P44005148910863845.a, A006597.P2209000041902773856.a, A153784, A153784.P16889375824211601871.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A006597

/-! ## A006597.P3148111248972618239

`n/5*A153785(n)`
-/

namespace A006597.P3148111248972618239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 5 * (A153785 n : ℚ)

end

end A006597.P3148111248972618239

namespace A006597

/-- `n/5*A153785(n)` -/
def P3148111248972618239.Spec : Prop :=
  ∀ n, P3148111248972618239.a n = (A006597 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3148111248972618239.correct : P3148111248972618239.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006597] [A006597.P3148111248972618239.a, A006597.P2209000041902773856.a] [A153785, A153785.P13366704032253032705.a]

end A006597

/-! ## A006597.P1652938683412370090

`n*(A005476(n)-n)`
-/

namespace A006597.P1652938683412370090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A005476 n - (n : ℤ))

end

end A006597.P1652938683412370090

namespace A006597

/-- `n*(A005476(n)-n)` -/
def P1652938683412370090.Spec : Prop :=
  ∀ n, P1652938683412370090.a n = A006597 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1652938683412370090.correct : P1652938683412370090.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006597] [A006597.P1652938683412370090.a, A006597.P2209000041902773856.a] [A005476, A005476.P15608745038286327048.a]

end A006597

/-! ## A006597.P7380230901599557287

`C(n, 2)*A016873(n)+n`
-/

namespace A006597.P7380230901599557287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) * A016873 n + (n : ℤ)

end

end A006597.P7380230901599557287

namespace A006597

/-- `C(n, 2)*A016873(n)+n` -/
def P7380230901599557287.Spec : Prop :=
  ∀ n, P7380230901599557287.a n = A006597 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7380230901599557287.correct : P7380230901599557287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006597] [A006597.P7380230901599557287.a, A006597.P2209000041902773856.a] [A016873, A016873.P366335242068170250.a]

end A006597

/-! ## A006597.P8287275133328737503

`n*(A140066(n+1)-(n+1))`
-/

namespace A006597.P8287275133328737503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A140066 (n + 1) - (n + 1 : ℤ))

end

end A006597.P8287275133328737503

namespace A006597

/-- `n*(A140066(n+1)-(n+1))` -/
def P8287275133328737503.Spec : Prop :=
  ∀ n, P8287275133328737503.a n = A006597 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8287275133328737503.correct : P8287275133328737503.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006597] [A006597.P8287275133328737503.a, A006597.P2209000041902773856.a] [A140066, A140066.P434325832109536467.a]

end A006597

/-! ## A006597.P10567544518703182245

`A051673(n)+A005581(n)`
-/

namespace A006597.P10567544518703182245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051673 n + A005581 n

end

end A006597.P10567544518703182245

namespace A006597

/-- `A051673(n)+A005581(n)` -/
def P10567544518703182245.Spec : Prop :=
  ∀ n, P10567544518703182245.a n = A006597 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10567544518703182245.correct : P10567544518703182245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A006597] [A006597.P10567544518703182245.a, A006597.P2209000041902773856.a] [A005581, A005581.P11014497433873413039.a, A051673, A051673.P2146519150277777514.a]

end A006597

/-!
# A006598: Numbers n such that 2^(2n+1) - 2^(n+1) + 1 is a prime.

The programs for A006598, there is no canonical definition to state claims against.
-/

/-! ## A006598.P14627234721521201947

`floor(A007670(n+1)/2)`
-/

namespace A006598.P14627234721521201947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007670 (n + 1) : ℚ) / 2⌋

end

end A006598.P14627234721521201947

/-! ## A006598.P9499557944653565745

`A004524(A007670(n+1))`
-/

namespace A006598.P9499557944653565745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A007670 (n + 1)).toNat

end

end A006598.P9499557944653565745

/-! ## A006598.P16600944452960167738

`A046667(A007670(n+1)+1)`
-/

namespace A006598.P16600944452960167738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046667 (A007670 (n + 1) + 1).toNat

end

end A006598.P16600944452960167738

/-! ## A006598.P10655783282089360926

`A004526(A007670(n+1)-1)`
-/

namespace A006598.P10655783282089360926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A007670 (n + 1) - 1).toNat

end

end A006598.P10655783282089360926

/-! ## A006598.P10288813001073274265

`A014682(A007670(n+1)-1)`
-/

namespace A006598.P10288813001073274265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A007670 (n + 1) - 1).toNat

end

end A006598.P10288813001073274265

/-!
# A006599: Numbers k such that 2^(2k+1) + 2^(k+1) + 1 is prime.

The programs for A006599, there is no canonical definition to state claims against.
-/

/-! ## A006599.P8866747653451847890

`A108062(n+1)-1`
-/

namespace A006599.P8866747653451847890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108062 (n + 1) - 1

end

end A006599.P8866747653451847890

/-! ## A006599.P14872797981087283678

`(A007671(n+1)-1)/2`
-/

namespace A006599.P14872797981087283678
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007671 (n + 1) - 1 : ℚ) / 2

end

end A006599.P14872797981087283678

/-! ## A006599.P1386614714804863062

`floor(A007671(n+1)/2)`
-/

namespace A006599.P1386614714804863062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007671 (n + 1) : ℚ) / 2⌋

end

end A006599.P1386614714804863062

/-! ## A006599.P1819558080928909938

`A007671(n+1)%A108062(n+1)`
-/

namespace A006599.P1819558080928909938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007671 (n + 1)) (A108062 (n + 1))

end

end A006599.P1819558080928909938

/-! ## A006599.P14091907995033471716

`A257098(A111107(n))+A108062(n+1)`
-/

namespace A006599.P14091907995033471716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257098 (A111107 n).toNat + A108062 (n + 1)

end

end A006599.P14091907995033471716

