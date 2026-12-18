import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C007
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C042
import Seq.B000.C047
import Seq.B001.C000
import Seq.B001.C001
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C003
import Seq.B005.C000
import Seq.B006.C000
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
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C023
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A012801: exp(sec(x)*arctan(x))=1+x+1/2!*x^2+2/3!*x^3+5/4!*x^4+40/5!*x^5...

The programs for A012801, there is no canonical definition to state claims against.
-/

/-! ## A012801.P13107082511935116571

`A165477(A006247(n+1)²)`
-/

namespace A012801.P13107082511935116571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165477 (A006247 (n + 1) ^ 2).toNat

end

end A012801.P13107082511935116571

/-! ## A012801.P15609432010296283305

`A319005(A381078(n!)+n)`
-/

namespace A012801.P15609432010296283305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319005 (A381078 (Nat.factorial n) + (n : ℤ)).toNat

end

end A012801.P15609432010296283305

/-! ## A012801.P12344901124921970061

`A065648(3^n*A111633(2*n+1))`
-/

namespace A012801.P12344901124921970061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065648 ((3 ^ n : ℤ) * A111633 (2 * n + 1)).toNat

end

end A012801.P12344901124921970061

/-!
# A012802: sin(sec(x)*arctan(x))=x+20/5!*x^5-784/7!*x^7+26256/9!*x^9...

The programs for A012802, there is no canonical definition to state claims against.
-/

/-! ## A012802.P13236235350750301103

`(-1)^n*A012882(2*n+1)`
-/

namespace A012802.P13236235350750301103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A012882 (2 * n + 1)

end

end A012802.P13236235350750301103

/-! ## A012802.P1431815022999723886

`A012882(2*n+1)*A033999(n)`
-/

namespace A012802.P1431815022999723886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012882 (2 * n + 1) * A033999 n

end

end A012802.P1431815022999723886

/-! ## A012802.P14633648343601415217

`A012882(2*n+1)*A165326(n+1)`
-/

namespace A012802.P14633648343601415217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012882 (2 * n + 1) * A165326 (n + 1)

end

end A012802.P14633648343601415217

/-!
# A012805: arctan(sec(x)*arctan(x))=x-1/3!*x^3+33/5!*x^5-1377/7!*x^7+99649/9!*x^9...

The programs for A012805, there is no canonical definition to state claims against.
-/

/-! ## A012805.P17922920792464675857

`A013192(2*n+1)*A033999(n)`
-/

namespace A012805.P17922920792464675857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013192 (2 * n + 1) * A033999 n

end

end A012805.P17922920792464675857

/-! ## A012805.P16718799591530730670

`A013192(2*n+1)*A087960(n²)`
-/

namespace A012805.P16718799591530730670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013192 (2 * n + 1) * A087960 (n ^ 2)

end

end A012805.P16718799591530730670

/-! ## A012805.P13396601508738279048

`(A004442(n)-n)*A013192(2*n+1)`
-/

namespace A012805.P13396601508738279048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004442 n - (n : ℤ)) * A013192 (2 * n + 1)

end

end A012805.P13396601508738279048

/-! ## A012805.P17257345508918136816

`A013192(A005408(n))/A033999(n)`
-/

namespace A012805.P17257345508918136816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013192 (A005408 n).toNat : ℚ) / (A033999 n : ℚ)

end

end A012805.P17257345508918136816

/-!
# A012806: cos(sec(x)*arctan(x))=1-1/2!*x^2-3/4!*x^4-165/6!*x^6+1337/8!*x^8...

The programs for A012806, there is no canonical definition to state claims against.
-/

/-! ## A012806.P14945696296701780696

`(-1)^n*A012882(2*n)`
-/

namespace A012806.P14945696296701780696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A012882 (2 * n)

end

end A012806.P14945696296701780696

/-! ## A012806.P5907313619503466262

`A012882(2*n)*A033999(n)`
-/

namespace A012806.P5907313619503466262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012882 (2 * n) * A033999 n

end

end A012806.P5907313619503466262

/-! ## A012806.P4461125202368070549

`A012882(2*n)*A165326(n+1)`
-/

namespace A012806.P4461125202368070549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012882 (2 * n) * A165326 (n + 1)

end

end A012806.P4461125202368070549

/-!
# A012807: Expansion of e.g.f. sinh(sec(x)*arctan(x)) (only odd powers).

The programs for A012807, there is no canonical definition to state claims against.
-/

/-! ## A012807.P16331775607299585887

`A012801(Δ[n²])`
-/

namespace A012807.P16331775607299585887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012801 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A012807.P16331775607299585887

/-!
# A012810: arctanh(sec(x)*arctan(x))=x+3/3!*x^3+73/5!*x^5+2779/7!*x^7...

The programs for A012810, there is no canonical definition to state claims against.
-/

/-! ## A012810.P13258705932907747155

`A013012(Δ[n²])`
-/

namespace A012810.P13258705932907747155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013012 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A012810.P13258705932907747155

/-! ## A012810.P10710717893592485721

`record[A013012(n+1)]`
-/

namespace A012810.P10710717893592485721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013012 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012810.P10710717893592485721

/-! ## A012810.P17594448638828125621

`record[or(1, A013012(n))]`
-/

namespace A012810.P17594448638828125621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A013012 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012810.P17594448638828125621

/-!
# A012811: cosh(sec(x)*arctan(x))=1+1/2!*x^2+5/4!*x^4+205/6!*x^6+2473/8!*x^8...

The programs for A012811, there is no canonical definition to state claims against.
-/

/-! ## A012811.P8313484166114109316

`A012801(2*n)`
-/

namespace A012811.P8313484166114109316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012801 (2 * n)

end

end A012811.P8313484166114109316

/-! ## A012811.P2605513532941106180

`filter[A012801(n+1), A179761(#)]`
-/

namespace A012811.P2605513532941106180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179761 (f1 j).toNat = 1) n)

end

end A012811.P2605513532941106180

/-!
# A012812: sec(sec(x)*arctan(x))=1+1/2!*x^2+9/4!*x^4+345/6!*x^6+14833/8!*x^8...

The programs for A012812, there is no canonical definition to state claims against.
-/

/-! ## A012812.P10125322791149470403

`A030129(A167499(n))+A000166(2*n)`
-/

namespace A012812.P10125322791149470403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030129 (A167499 n).toNat + A000166 (2 * n)

end

end A012812.P10125322791149470403

/-!
# A012814: Take every 5th term of Padovan sequence A000931, beginning with the third term.

The programs for A012814, the canonical program `A012814.P11094650536221006162` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A012814 has offset 0).

The definition of A012814 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A012814.P10856880904192224466

`ogf(x/(1-5x+4x^2-x^3))`
-/

namespace A012814.P10856880904192224466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -5, 4, -1] n

end

end A012814.P10856880904192224466

namespace A012814

/-- `ogf(x/(1-5x+4x^2-x^3))` -/
def P10856880904192224466.Spec : Prop :=
  ∀ n, P10856880904192224466.a n = A012814 n

end A012814

/-! ## A012814.P11094650536221006162

`A000931(5*n+2)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A012814

/-- `A000931(5*n+2)` -/
def P11094650536221006162.Spec : Prop :=
  ∀ n, P11094650536221006162.a n = A012814 n

theorem P11094650536221006162.correct : P11094650536221006162.Spec := by
  intro n
  simp only [A012814]

end A012814

/-! ## A012814.P9967482421314674110

`∑[A012781(n)]`
-/

namespace A012814.P9967482421314674110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012781 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A012814.P9967482421314674110

namespace A012814

/-- `∑[A012781(n)]` -/
def P9967482421314674110.Spec : Prop :=
  ∀ n, P9967482421314674110.a n = A012814 n

end A012814

/-! ## A012814.P1607739870958583761

`Δ[A012855(2+n)]`
-/

namespace A012814.P1607739870958583761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012855 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A012814.P1607739870958583761

namespace A012814

/-- `Δ[A012855(2+n)]` -/
def P1607739870958583761.Spec : Prop :=
  ∀ n, P1607739870958583761.a n = A012814 n

end A012814

/-! ## A012814.P2572410687262229711

`Δ[A078027(5*n)]`
-/

namespace A012814.P2572410687262229711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (5 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A012814.P2572410687262229711

namespace A012814

/-- `Δ[A078027(5*n)]` -/
def P2572410687262229711.Spec : Prop :=
  ∀ n, P2572410687262229711.a n = A012814 n

end A012814

/-! ## A012814.P17005236806346963694

`A078027(5*n+4)`
-/

namespace A012814.P17005236806346963694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (5 * n + 4)

end

end A012814.P17005236806346963694

namespace A012814

/-- `A078027(5*n+4)` -/
def P17005236806346963694.Spec : Prop :=
  ∀ n, P17005236806346963694.a n = A012814 n

end A012814

/-! ## A012814.P16735197493087127002

`A133034(5*n+6)`
-/

namespace A012814.P16735197493087127002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133034 (5 * n + 6)

end

end A012814.P16735197493087127002

namespace A012814

/-- `A133034(5*n+6)` -/
def P16735197493087127002.Spec : Prop :=
  ∀ n, P16735197493087127002.a n = A012814 n

end A012814

/-! ## A012814.P7245932674173290715

`∑[∑[A012864(n)]-1]`
-/

namespace A012814.P7245932674173290715
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012864 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A012814.P7245932674173290715

namespace A012814

/-- `∑[∑[A012864(n)]-1]` -/
def P7245932674173290715.Spec : Prop :=
  ∀ n, P7245932674173290715.a n = A012814 n

end A012814

/-! ## A012814.P144527628664340955

`a(n-1)+A012880(n)+a(n-1)` with `a(0)=0`
-/

namespace A012814.P144527628664340955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (A012880 n + a (n - 1))

end

end A012814.P144527628664340955

namespace A012814

/-- `a(n-1)+A012880(n)+a(n-1)` -/
def P144527628664340955.Spec : Prop :=
  ∀ n, P144527628664340955.a n = A012814 n

end A012814

/-! ## A012814.P3899925848408353438

`∑[A000931(A016861(n))]`
-/

namespace A012814.P3899925848408353438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (A016861 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A012814.P3899925848408353438

namespace A012814

/-- `∑[A000931(A016861(n))]` -/
def P3899925848408353438.Spec : Prop :=
  ∀ n, P3899925848408353438.a n = A012814 n

end A012814

/-! ## A012814.P7961564251963217701

`A127682(A160912(n+1))`
-/

namespace A012814.P7961564251963217701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127682 (A160912 (n + 1)).toNat

end

end A012814.P7961564251963217701

namespace A012814

/-- `A127682(A160912(n+1))` -/
def P7961564251963217701.Spec : Prop :=
  ∀ n, P7961564251963217701.a n = A012814 n

end A012814

/-! ## A012814.P17101077220889427840

`A012493(n)-A012781(n)`
-/

namespace A012814.P17101077220889427840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012493 n - A012781 n

end

end A012814.P17101077220889427840

namespace A012814

/-- `A012493(n)-A012781(n)` -/
def P17101077220889427840.Spec : Prop :=
  ∀ n, P17101077220889427840.a n = A012814 n

end A012814

/-! ## A012814.P13406233852918716333

`∑[∑[A000931(A008706(n))]]`
-/

namespace A012814.P13406233852918716333
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (A008706 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A012814.P13406233852918716333

namespace A012814

/-- `∑[∑[A000931(A008706(n))]]` -/
def P13406233852918716333.Spec : Prop :=
  ∀ n, P13406233852918716333.a n = A012814 n

end A012814

/-! ## A012814.P8601544353799834091

`∑[A000931(Δ[A000566(n)])]`
-/

namespace A012814.P8601544353799834091
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000566 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A012814.P8601544353799834091

namespace A012814

/-- `∑[A000931(Δ[A000566(n)])]` -/
def P8601544353799834091.Spec : Prop :=
  ∀ n, P8601544353799834091.a n = A012814 n

end A012814

/-! ## A012814.P6527012607687431924

`A012772(n)-A012855(n+3)`
-/

namespace A012814.P6527012607687431924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012772 n - A012855 (n + 3)

end

end A012814.P6527012607687431924

namespace A012814

/-- `A012772(n)-A012855(n+3)` -/
def P6527012607687431924.Spec : Prop :=
  ∀ n, P6527012607687431924.a n = A012814 n

end A012814

/-! ## A012814.P13971979805736226978

`2*A012781(n)-A012880(n)`
-/

namespace A012814.P13971979805736226978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A012781 n - A012880 n

end

end A012814.P13971979805736226978

namespace A012814

/-- `2*A012781(n)-A012880(n)` -/
def P13971979805736226978.Spec : Prop :=
  ∀ n, P13971979805736226978.a n = A012814 n

end A012814

/-! ## A012814.P14255961587794175399

`2*A012880(n)-A012855(n)`
-/

namespace A012814.P14255961587794175399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A012880 n - A012855 n

end

end A012814.P14255961587794175399

namespace A012814

/-- `2*A012880(n)-A012855(n)` -/
def P14255961587794175399.Spec : Prop :=
  ∀ n, P14255961587794175399.a n = A012814 n

end A012814

/-! ## A012814.P4614124832309329492

`∑[∑[A000931(A008574(n)+n)]]`
-/

namespace A012814.P4614124832309329492
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (A008574 n + (n : ℤ)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A012814.P4614124832309329492

namespace A012814

/-- `∑[∑[A000931(A008574(n)+n)]]` -/
def P4614124832309329492.Spec : Prop :=
  ∀ n, P4614124832309329492.a n = A012814 n

end A012814

/-! ## A012814.P15178662761687407149

`A012866(n+1)-A012855(n+1)`
-/

namespace A012814.P15178662761687407149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012866 (n + 1) - A012855 (n + 1)

end

end A012814.P15178662761687407149

namespace A012814

/-- `A012866(n+1)-A012855(n+1)` -/
def P15178662761687407149.Spec : Prop :=
  ∀ n, P15178662761687407149.a n = A012814 n

end A012814

/-! ## A012814.P16624984318160028331

`A012880(n+1)-A012866(n+1)`
-/

namespace A012814.P16624984318160028331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012880 (n + 1) - A012866 (n + 1)

end

end A012814.P16624984318160028331

namespace A012814

/-- `A012880(n+1)-A012866(n+1)` -/
def P16624984318160028331.Spec : Prop :=
  ∀ n, P16624984318160028331.a n = A012814 n

end A012814

/-!
# A012816: E.g.f. arctan(sec(x)*sinh(x)) (odd powers only).

The programs for A012816, there is no canonical definition to state claims against.
-/

/-! ## A012816.P4923125557367713409

`∏[A280560(n)]*A028296(n)`
-/

namespace A012816.P4923125557367713409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280560 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * A028296 n

end

end A012816.P4923125557367713409

/-! ## A012816.P18356064415002692347

`A000364(n)*A099087(2*n)`
-/

namespace A012816.P18356064415002692347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000364 n * A099087 (2 * n)

end

end A012816.P18356064415002692347

/-! ## A012816.P9958319853515916708

`A000364(n)*A108520(2*n)`
-/

namespace A012816.P9958319853515916708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000364 n * A108520 (2 * n)

end

end A012816.P9958319853515916708

/-! ## A012816.P8641304081329173338

`A000364(n)*A009545(2*n+1)`
-/

namespace A012816.P8641304081329173338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000364 n * A009545 (2 * n + 1)

end

end A012816.P8641304081329173338

/-! ## A012816.P6064154570903796734

`A028296(n)*A146559(2*n+1)`
-/

namespace A012816.P6064154570903796734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028296 n * A146559 (2 * n + 1)

end

end A012816.P6064154570903796734

/-!
# A012818: arctanh(sec(x)*sinh(x))=x+6/3!*x^3+140/5!*x^5+8456/7!*x^7...

The programs for A012818, there is no canonical definition to state claims against.
-/

/-! ## A012818.P10420667104976350833

`A205182(2*n)`
-/

namespace A012818.P10420667104976350833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205182 (2 * n)

end

end A012818.P10420667104976350833

/-! ## A012818.P4800209394919987463

`A009361(Δ[n²])`
-/

namespace A012818.P4800209394919987463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009361 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A012818.P4800209394919987463

/-! ## A012818.P10687911311761690960

`A013068(Δ[n²])`
-/

namespace A012818.P10687911311761690960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013068 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A012818.P10687911311761690960

/-! ## A012818.P12475438266380512968

`record[A009361(n+1)]`
-/

namespace A012818.P12475438266380512968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009361 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012818.P12475438266380512968

/-! ## A012818.P8565137831366642346

`record[A013068(1+n)]`
-/

namespace A012818.P8565137831366642346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013068 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012818.P8565137831366642346

/-!
# A012821: Expansion of e.g.f. exp(sec(x)*arcsinh(x)).

The programs for A012821, there is no canonical definition to state claims against.
-/

/-! ## A012821.P11840648842586103201

`A264974(∏[or(1, abs(1-n))])`
-/

namespace A012821.P11840648842586103201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 |1 - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264974 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A012821.P11840648842586103201

/-! ## A012821.P12977898369296698507

`A140645(n!-floor(n/2))`
-/

namespace A012821.P12977898369296698507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140645 ((Nat.factorial n : ℤ) - ⌊(n : ℚ) / 2⌋).toNat

end

end A012821.P12977898369296698507

/-!
# A012822: sin(sec(x)*arcsinh(x))=x+1/3!*x^3+5/5!*x^5-499/7!*x^7-12055/9!*x^9...

The programs for A012822, there is no canonical definition to state claims against.
-/

/-! ## A012822.P11398092223734979641

`(-1)^n*A012878(2*n+1)`
-/

namespace A012822.P11398092223734979641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A012878 (2 * n + 1)

end

end A012822.P11398092223734979641

/-! ## A012822.P10531769887242984807

`A012878(2*n+1)*A033999(n)`
-/

namespace A012822.P10531769887242984807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012878 (2 * n + 1) * A033999 n

end

end A012822.P10531769887242984807

/-! ## A012822.P7491750467798638407

`A012878(2*n+1)*A094267(n²)`
-/

namespace A012822.P7491750467798638407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012878 (2 * n + 1) * A094267 (n ^ 2)

end

end A012822.P7491750467798638407

/-! ## A012822.P1141575880582980414

`A012878(A005408(n))/A033999(n)`
-/

namespace A012822.P1141575880582980414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A012878 (A005408 n).toNat : ℚ) / (A033999 n : ℚ)

end

end A012822.P1141575880582980414

/-! ## A012822.P7805998729878679655

`A012878(A004277(n)+1)/A033999(n)`
-/

namespace A012822.P7805998729878679655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A012878 (A004277 n + 1).toNat : ℚ) / (A033999 n : ℚ)

end

end A012822.P7805998729878679655

/-!
# A012826: cos(sec(x)*arcsinh(x))=1-1/2!*x^2-7/4!*x^4-145/6!*x^6-2063/8!*x^8...

The programs for A012826, there is no canonical definition to state claims against.
-/

/-! ## A012826.P15860243757023767102

`(-1)^n*A012878(2*n)`
-/

namespace A012826.P15860243757023767102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A012878 (2 * n)

end

end A012826.P15860243757023767102

/-! ## A012826.P1086832968716488225

`A012878(2*n)*A033999(n)`
-/

namespace A012826.P1086832968716488225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012878 (2 * n) * A033999 n

end

end A012826.P1086832968716488225

/-! ## A012826.P9003736071626550136

`A012878(2*n)*A094267(n²)`
-/

namespace A012826.P9003736071626550136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012878 (2 * n) * A094267 (n ^ 2)

end

end A012826.P9003736071626550136

/-! ## A012826.P585538553803415537

`A012878(A004277(n))/A033999(n)`
-/

namespace A012826.P585538553803415537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A012878 (A004277 n).toNat : ℚ) / (A033999 n : ℚ)

end

end A012826.P585538553803415537

/-! ## A012826.P4159666737529213127

`A012878(A004277(n))/A094267(n²)`
-/

namespace A012826.P4159666737529213127
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A012878 (A004277 n).toNat : ℚ) / (A094267 (n ^ 2) : ℚ)

end

end A012826.P4159666737529213127

/-!
# A012827: sinh(sec(x)*arcsinh(x))=x+3/3!*x^3+45/5!*x^5+1071/7!*x^7+56697/9!*x^9...

The programs for A012827, there is no canonical definition to state claims against.
-/

/-! ## A012827.P17567859589487079206

`A012821(Δ[n²])`
-/

namespace A012827.P17567859589487079206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012821 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A012827.P17567859589487079206

/-!
# A012828: arcsinh(sec(x)*arcsinh(x))=x+1/3!*x^3+13/5!*x^5-163/7!*x^7+12409/9!*x^9...

The programs for A012828, there is no canonical definition to state claims against.
-/

/-! ## A012828.P2864504624748953035

`A337679(A057731(3*n+5))+A096719(n)`
-/

namespace A012828.P2864504624748953035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337679 (A057731 (3 * n + 5)).toNat + A096719 n

end

end A012828.P2864504624748953035

/-!
# A012830: arctanh(sec(x)*arcsinh(x))=x+4/3!*x^3+88/5!*x^5+4184/7!*x^7...

The programs for A012830, there is no canonical definition to state claims against.
-/

/-! ## A012830.P6534379542250071084

`A013115(Δ[n²])`
-/

namespace A012830.P6534379542250071084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013115 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A012830.P6534379542250071084

/-! ## A012830.P12175553897446616528

`record[A013115(n+1)]`
-/

namespace A012830.P12175553897446616528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013115 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012830.P12175553897446616528

/-!
# A012831: cosh(sec(x)*arcsinh(x))=1+1/2!*x^2+9/4!*x^4+225/6!*x^6+6993/8!*x^8...

The programs for A012831, there is no canonical definition to state claims against.
-/

/-! ## A012831.P5243031275935737219

`A012821(2*n)`
-/

namespace A012831.P5243031275935737219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012821 (2 * n)

end

end A012831.P5243031275935737219

/-!
# A012837: arctanh(sec(x)*tanh(x))=x+3/3!*x^3+65/5!*x^5+2723/7!*x^7...

The programs for A012837, there is no canonical definition to state claims against.
-/

/-! ## A012837.P12853127077353299207

`A009400(Δ[n²])`
-/

namespace A012837.P12853127077353299207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009400 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A012837.P12853127077353299207

/-! ## A012837.P7284504283292335343

`record[A009400(1+n)]`
-/

namespace A012837.P7284504283292335343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009400 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012837.P7284504283292335343

/-! ## A012837.P601993525395946847

`record[or(1, A009400(n))]`
-/

namespace A012837.P601993525395946847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A009400 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012837.P601993525395946847

/-! ## A012837.P7397911456516624486

`A013152(Δ[n²])`
-/

namespace A012837.P7397911456516624486
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013152 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A012837.P7397911456516624486

/-! ## A012837.P17992862630258491087

`record[A013152(n+1)]`
-/

namespace A012837.P17992862630258491087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012837.P17992862630258491087

/-!
# A012838: sec(sec(x)*tanh(x))=1+1/2!*x^2+9/4!*x^4+297/6!*x^6+14385/8!*x^8...

The programs for A012838, there is no canonical definition to state claims against.
-/

/-! ## A012838.P12297357606842852305

`A147125(3*n+1)*A147277(A077168(2*(n+2)))`
-/

namespace A012838.P12297357606842852305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147125 (3 * n + 1) * A147277 (A077168 (2 * (n + 2))).toNat

end

end A012838.P12297357606842852305

/-!
# A012840: exp(sec(x)*arctanh(x))=1+x+1/2!*x^2+6/3!*x^3+21/4!*x^4+120/5!*x^5...

The programs for A012840, there is no canonical definition to state claims against.
-/

/-! ## A012840.P3902217814597638417

`A026741(A108122(n)*A160639(n))`
-/

namespace A012840.P3902217814597638417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A108122 n * A160639 n).toNat

end

end A012840.P3902217814597638417

/-! ## A012840.P5783922605188805886

`lcm(A177849(A167682(n)), A280781(n))`
-/

namespace A012840.P5783922605188805886
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A177849 (A167682 n).toNat) (A280781 n)

end

end A012840.P5783922605188805886

/-!
# A012841: sin(sec(x)*arctanh(x))=x+4/3!*x^3+20/5!*x^5-1024/7!*x^7-147568/9!*x^9...

The programs for A012841, there is no canonical definition to state claims against.
-/

/-! ## A012841.P317123326912469850

`(-1)^n*A012879(2*n+1)`
-/

namespace A012841.P317123326912469850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A012879 (2 * n + 1)

end

end A012841.P317123326912469850

/-! ## A012841.P13692081167385844626

`A012879(Δ[n²])*A033999(n)`
-/

namespace A012841.P13692081167385844626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012879 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat * A033999 n

end

end A012841.P13692081167385844626

/-! ## A012841.P15403190089851087929

`A012879(2*n+1)/A033999(n)`
-/

namespace A012841.P15403190089851087929
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A012879 (2 * n + 1) : ℚ) / (A033999 n : ℚ)

end

end A012841.P15403190089851087929

/-! ## A012841.P758129056850818272

`A012879(2*n+1)/(A004442(n)-n)`
-/

namespace A012841.P758129056850818272
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A012879 (2 * n + 1) : ℚ) / (A004442 n - (n : ℤ) : ℚ)

end

end A012841.P758129056850818272

/-!
# A012844: arctan(sec(x)*arctanh(x))=x+3/3!*x^3-7/5!*x^5-917/7!*x^7-7183/9!*x^9...

The programs for A012844, there is no canonical definition to state claims against.
-/

/-! ## A012844.P11241027899435684783

`A013188(Δ[n²])*A033999(n)`
-/

namespace A012844.P11241027899435684783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013188 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat * A033999 n

end

end A012844.P11241027899435684783

/-! ## A012844.P14814749177544573105

`A013188(2*n+1)/A033999(n)`
-/

namespace A012844.P14814749177544573105
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013188 (2 * n + 1) : ℚ) / (A033999 n : ℚ)

end

end A012844.P14814749177544573105

/-!
# A012845: cos(sec(x)*arctanh(x))=1-1/2!*x^2-19/4!*x^4-565/6!*x^6-24743/8!*x^8...

The programs for A012845, there is no canonical definition to state claims against.
-/

/-! ## A012845.P13717579177166341821

`(-1)^n*A012879(2*n)`
-/

namespace A012845.P13717579177166341821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A012879 (2 * n)

end

end A012845.P13717579177166341821

/-! ## A012845.P779209605176568719

`A012879(2*n)*A033999(n)`
-/

namespace A012845.P779209605176568719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012879 (2 * n) * A033999 n

end

end A012845.P779209605176568719

/-!
# A012846: sinh(sec(x)*arctanh(x))=x+6/3!*x^3+120/5!*x^5+5376/7!*x^7...

The programs for A012846, there is no canonical definition to state claims against.
-/

/-! ## A012846.P916911336734124484

`A012840(Δ[n²])`
-/

namespace A012846.P916911336734124484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012840 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A012846.P916911336734124484

/-! ## A012846.P8132815130792878261

`record[A012840(abs(A009001(n)))]`
-/

namespace A012846.P8132815130792878261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012840 |A009001 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012846.P8132815130792878261

/-! ## A012846.P5722993834835762619

`record[A012840(A000265(n+1))]`
-/

namespace A012846.P5722993834835762619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012840 (A000265 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012846.P5722993834835762619

/-! ## A012846.P796190856928971939

`record[A012840(A092092(n+1))]`
-/

namespace A012846.P796190856928971939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012840 (A092092 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012846.P796190856928971939

/-! ## A012846.P11779256710511889367

`record[A012840(A196020(n+1))]`
-/

namespace A012846.P11779256710511889367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012840 (A196020 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012846.P11779256710511889367

/-!
# A012847: arcsinh(sec(x)*arctanh(x))=x+4/3!*x^3+28/5!*x^5+152/7!*x^7+6928/9!*x^9...

The programs for A012847, there is no canonical definition to state claims against.
-/

/-! ## A012847.P14198203855411873036

`lcm(A000079(n), A069013(A000129(2*(n+1))))`
-/

namespace A012847.P14198203855411873036
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000079 n) (A069013 (A000129 (2 * (n + 1))).toNat)

end

end A012847.P14198203855411873036

/-!
# A012849: arctanh(sec(x)*arctanh(x))=x+7/3!*x^3+193/5!*x^5+13319/7!*x^7...

The programs for A012849, there is no canonical definition to state claims against.
-/

/-! ## A012849.P1303199282452288025

`A013181(Δ[n²])`
-/

namespace A012849.P1303199282452288025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013181 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A012849.P1303199282452288025

/-! ## A012849.P10986108948615507455

`record[A013181(n+1)]`
-/

namespace A012849.P10986108948615507455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013181 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012849.P10986108948615507455

/-! ## A012849.P3827099458153385346

`record[or(1, A013181(n))]`
-/

namespace A012849.P3827099458153385346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A013181 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012849.P3827099458153385346

/-! ## A012849.P11284394218363490843

`abs(record[A013181(A000267(n))])`
-/

namespace A012849.P11284394218363490843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013181 (A000267 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A012849.P11284394218363490843

/-!
# A012850: cosh(sec(x)*arctanh(x))=1+1/2!*x^2+21/4!*x^4+765/6!*x^6+46473/8!*x^8...

The programs for A012850, there is no canonical definition to state claims against.
-/

/-! ## A012850.P158004586847035524

`A012840(2*n)`
-/

namespace A012850.P158004586847035524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012840 (2 * n)

end

end A012850.P158004586847035524

/-!
# A012853: Expansion of sec(x)^2+sech(x)^2 in powers of x^4.

The programs for A012853, there is no canonical definition to state claims against.
-/

/-! ## A012853.P921166304135426340

`A012509(Δ[n²])`
-/

namespace A012853.P921166304135426340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012509 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A012853.P921166304135426340

/-! ## A012853.P17207511996080619613

`record[2*A155585(n)]`
-/

namespace A012853.P17207511996080619613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A155585 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012853.P17207511996080619613

/-! ## A012853.P8952182825465761802

`A309845(4*n+1)`
-/

namespace A012853.P8952182825465761802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309845 (4 * n + 1)

end

end A012853.P8952182825465761802

/-! ## A012853.P13284688238980922905

`2*A000182(Δ[n²])`
-/

namespace A012853.P13284688238980922905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000182 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A012853.P13284688238980922905

/-! ## A012853.P13221990528761271995

`2*A000111(A016813(n))`
-/

namespace A012853.P13221990528761271995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000111 (A016813 n).toNat

end

end A012853.P13221990528761271995

/-!
# A012855: a(0) = 0, a(1) = 1, a(2) = 1; thereafter a(n) = 5*a(n-1) - 4*a(n-2) + a(n-3).

The programs for A012855, the canonical program `A012855.P6186638549755812045` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A012855 has offset 0).

The definition of A012855 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(n-1)-4*a(n-2)+a(n-3)` (program `A012855.P6186638549755812045`, by `A012855.P6186638549755812045.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A012855.P6186638549755812045

`5*a(n-1)-4*a(n-2)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A012855

/-- `5*a(n-1)-4*a(n-2)+a(n-3)` -/
def P6186638549755812045.Spec : Prop :=
  ∀ n, P6186638549755812045.a n = A012855 n

theorem P6186638549755812045.correct : P6186638549755812045.Spec := by
  intro n
  simp only [A012855]

end A012855

/-! ## A012855.P9766243962335308125

`ogf((x-4x^2)/(1-5x+4x^2-x^3))`
-/

namespace A012855.P9766243962335308125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -4] [1, -5, 4, -1] n

end

end A012855.P9766243962335308125

namespace A012855

/-- `ogf((x-4x^2)/(1-5x+4x^2-x^3))` -/
def P9766243962335308125.Spec : Prop :=
  ∀ n, P9766243962335308125.a n = A012855 n

/-- Found by the tactic `generating_function`. -/
theorem P9766243962335308125.correct : P9766243962335308125.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A012855, Nat.add_sub_cancel, A012855.P9766243962335308125.a, A012855.P6186638549755812045.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A012855

/-! ## A012855.P11662939594950668638

`2*A012866(n)-A012880(n)`
-/

namespace A012855.P11662939594950668638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A012866 n - A012880 n

end

end A012855.P11662939594950668638

namespace A012855

/-- `2*A012866(n)-A012880(n)` -/
def P11662939594950668638.Spec : Prop :=
  ∀ n, P11662939594950668638.a n = A012855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11662939594950668638.correct : P11662939594950668638.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012855] [A012855.P11662939594950668638.a, A012855.P6186638549755812045.a] [A012866, A012866.P7204005431210211202.a, A012880, A012880.P3724373885116586387.f1, A012880.P3724373885116586387.a, A012864, A012864.P11561687042486611278.a]

end A012855

/-! ## A012855.P17596532958659363259

`2*A012880(n)-A012814(n)`
-/

namespace A012855.P17596532958659363259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A012880 n - A012814 n

end

end A012855.P17596532958659363259

namespace A012855

/-- `2*A012880(n)-A012814(n)` -/
def P17596532958659363259.Spec : Prop :=
  ∀ n, P17596532958659363259.a n = A012855 n

end A012855

/-! ## A012855.P13464294710205826949

`A012781(n)+A012866(n)-A012814(n)`
-/

namespace A012855.P13464294710205826949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012781 n + (A012866 n - A012814 n)

end

end A012855.P13464294710205826949

namespace A012855

/-- `A012781(n)+A012866(n)-A012814(n)` -/
def P13464294710205826949.Spec : Prop :=
  ∀ n, P13464294710205826949.a n = A012855 n

end A012855

/-! ## A012855.P13561711889626004279

`A012880(n+1)+A012866(n)-A012864(n+1)`
-/

namespace A012855.P13561711889626004279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012880 (n + 1) + (A012866 n - A012864 (n + 1))

end

end A012855.P13561711889626004279

namespace A012855

/-- `A012880(n+1)+A012866(n)-A012864(n+1)` -/
def P13561711889626004279.Spec : Prop :=
  ∀ n, P13561711889626004279.a n = A012855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13561711889626004279.correct : P13561711889626004279.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012855] [A012855.P13561711889626004279.a, A012855.P6186638549755812045.a] [A012864, A012864.P11561687042486611278.a, A012866, A012866.P7204005431210211202.a, A012880, A012880.P3724373885116586387.f1, A012880.P3724373885116586387.a]

end A012855

/-! ## A012855.P11380376332640538422

`A012866(n+1)+A012886(n)-A012886(n+1)`
-/

namespace A012855.P11380376332640538422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012866 (n + 1) + (A012886 n - A012886 (n + 1))

end

end A012855.P11380376332640538422

namespace A012855

/-- `A012866(n+1)+A012886(n)-A012886(n+1)` -/
def P11380376332640538422.Spec : Prop :=
  ∀ n, P11380376332640538422.a n = A012855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11380376332640538422.correct : P11380376332640538422.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012855] [A012855.P11380376332640538422.a, A012855.P6186638549755812045.a] [A012866, A012866.P7204005431210211202.a, A012886, A012886.P59936076625362143.a]

end A012855

/-! ## A012855.P15405642169074435122

`A012814(n+2)%A007307(A016861(n))`
-/

namespace A012855.P15405642169074435122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A012814 (n + 2)) (A007307 (A016861 n).toNat)

end

end A012855.P15405642169074435122

namespace A012855

/-- `A012814(n+2)%A007307(A016861(n))` -/
def P15405642169074435122.Spec : Prop :=
  ∀ n, P15405642169074435122.a n = A012855 n

end A012855

/-!
# A012857: Numerator of [x^(2n)] of the Taylor expansion log(cosec(x)*arctan(x)).

The programs for A012857, there is no canonical definition to state claims against.
-/

/-! ## A012857.P14380333985958589374

`A047642(n)%A026741(A203236(n+1))`
-/

namespace A012857.P14380333985958589374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A047642 (n + 17)) (A026741 (A203236 (n + 1)).toNat)

end

end A012857.P14380333985958589374

/-!
# A012864: Take every 5th term of Padovan sequence A000931, beginning with the first term.

The programs for A012864, the canonical program `A012864.P11561687042486611278` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A012864 has offset 0).

The definition of A012864 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A012864.P11561687042486611278

`ogf((1-4x+2x^2)/(1-5x+4x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A012864

/-- `ogf((1-4x+2x^2)/(1-5x+4x^2-x^3))` -/
def P11561687042486611278.Spec : Prop :=
  ∀ n, P11561687042486611278.a n = A012864 n

theorem P11561687042486611278.correct : P11561687042486611278.Spec := by
  intro n
  simp only [A012864]

end A012864

/-! ## A012864.P8751931188038800669

`A000931(5*n)`
-/

namespace A012864.P8751931188038800669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (5 * n)

end

end A012864.P8751931188038800669

namespace A012864

/-- `A000931(5*n)` -/
def P8751931188038800669.Spec : Prop :=
  ∀ n, P8751931188038800669.a n = A012864 n

end A012864

/-! ## A012864.P14759484728448768265

`A078027(5*n+2)`
-/

namespace A012864.P14759484728448768265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (5 * n + 2)

end

end A012864.P14759484728448768265

namespace A012864

/-- `A078027(5*n+2)` -/
def P14759484728448768265.Spec : Prop :=
  ∀ n, P14759484728448768265.a n = A012864 n

end A012864

/-! ## A012864.P17599528586488027145

`A133034(5*n+4)`
-/

namespace A012864.P17599528586488027145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133034 (5 * n + 4)

end

end A012864.P17599528586488027145

namespace A012864

/-- `A133034(5*n+4)` -/
def P17599528586488027145.Spec : Prop :=
  ∀ n, P17599528586488027145.a n = A012864 n

end A012864

/-! ## A012864.P13069881699576567268

`A012772((n-1)%(n+1))`
-/

namespace A012864.P13069881699576567268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012772 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

end

end A012864.P13069881699576567268

namespace A012864

/-- `A012772((n-1)%(n+1))` -/
def P13069881699576567268.Spec : Prop :=
  ∀ n, P13069881699576567268.a n = A012864 n

end A012864

/-! ## A012864.P11042621156311382281

`∑{#}[n, C(n, #)*A334293(#)]`
-/

namespace A012864.P11042621156311382281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A334293 k

end

end A012864.P11042621156311382281

namespace A012864

/-- `∑{#}[n, C(n, #)*A334293(#)]` -/
def P11042621156311382281.Spec : Prop :=
  ∀ n, P11042621156311382281.a n = A012864 n

end A012864

/-! ## A012864.P16473920133565885464

`A012493(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A012864.P16473920133565885464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A012493 (n - 1) + a (n - 1)

end

end A012864.P16473920133565885464

namespace A012864

/-- `A012493(n-1)+a(n-1)` -/
def P16473920133565885464.Spec : Prop :=
  ∀ n, P16473920133565885464.a n = A012864 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16473920133565885464.correct : P16473920133565885464.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012864] [A012864.P16473920133565885464.a, A012864.P11561687042486611278.a] [A012493, A012493.P7495610391333742434.a]

end A012864

/-! ## A012864.P2217905852568257462

`∑[A000931(A008706(n)-1)]`
-/

namespace A012864.P2217905852568257462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (A008706 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A012864.P2217905852568257462

namespace A012864

/-- `∑[A000931(A008706(n)-1)]` -/
def P2217905852568257462.Spec : Prop :=
  ∀ n, P2217905852568257462.a n = A012864 n

end A012864

/-! ## A012864.P15033683818285283883

`A182097(A111284(n+1)-1+n)`
-/

namespace A012864.P15033683818285283883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (A111284 (n + 1) - 1 + (n : ℤ)).toNat

end

end A012864.P15033683818285283883

namespace A012864

/-- `A182097(A111284(n+1)-1+n)` -/
def P15033683818285283883.Spec : Prop :=
  ∀ n, P15033683818285283883.a n = A012864 n

end A012864

/-! ## A012864.P4542115837374542424

`A012855(n+1)+A012880(n)-A012855(n)`
-/

namespace A012864.P4542115837374542424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012855 (n + 1) + (A012880 n - A012855 n)

end

end A012864.P4542115837374542424

namespace A012864

/-- `A012855(n+1)+A012880(n)-A012855(n)` -/
def P4542115837374542424.Spec : Prop :=
  ∀ n, P4542115837374542424.a n = A012864 n

/-- Found by the tactic `unfold_references`. -/
theorem P4542115837374542424.correct : P4542115837374542424.Spec := by
  intro n
  simp only [A012864, Nat.add_sub_cancel, A012864.P4542115837374542424.a, A012864.P11561687042486611278.a, A012855, A012855.P6186638549755812045.a, A012880, A012880.P3724373885116586387.f1, A012880.P3724373885116586387.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A012864

/-! ## A012864.P15458627055928911113

`Δ[A133034(5*n)]`
-/

namespace A012864.P15458627055928911113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133034 (5 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A012864.P15458627055928911113

namespace A012864

/-- `Δ[A133034(5*n)]` -/
def P15458627055928911113.Spec : Prop :=
  ∀ n, P15458627055928911113.a n = A012864 n

end A012864

/-! ## A012864.P3948765717720159914

`A012772(n)-A012493(n)`
-/

namespace A012864.P3948765717720159914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012772 n - A012493 n

end

end A012864.P3948765717720159914

namespace A012864

/-- `A012772(n)-A012493(n)` -/
def P3948765717720159914.Spec : Prop :=
  ∀ n, P3948765717720159914.a n = A012864 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3948765717720159914.correct : P3948765717720159914.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A012864, Nat.add_sub_cancel, A012864.P3948765717720159914.a, A012864.P11561687042486611278.a, A012493, A012493.P7495610391333742434.a, A012772, A012772.P1959235408480585684.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -4, 2] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -2, 1] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 2, -1] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A012864

/-! ## A012864.P6221108339704725046

`A012866(n+1)-A012880(n)`
-/

namespace A012864.P6221108339704725046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012866 (n + 1) - A012880 n

end

end A012864.P6221108339704725046

namespace A012864

/-- `A012866(n+1)-A012880(n)` -/
def P6221108339704725046.Spec : Prop :=
  ∀ n, P6221108339704725046.a n = A012864 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6221108339704725046.correct : P6221108339704725046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012864] [A012864.P6221108339704725046.a, A012864.P11561687042486611278.a] [A012866, A012866.P7204005431210211202.a, A012880, A012880.P3724373885116586387.f1, A012880.P3724373885116586387.a, A012855, A012855.P6186638549755812045.a]

end A012864

/-! ## A012864.P6378190844519869997

`Δ[A012866(n)-A012855(n+1)]`
-/

namespace A012864.P6378190844519869997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012866 n - A012855 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A012864.P6378190844519869997

namespace A012864

/-- `Δ[A012866(n)-A012855(n+1)]` -/
def P6378190844519869997.Spec : Prop :=
  ∀ n, P6378190844519869997.a n = A012864 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6378190844519869997.correct : P6378190844519869997.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A012864, Nat.add_sub_cancel, A012864.P6378190844519869997.f1, A012864.P6378190844519869997.a, A012864.P11561687042486611278.a, A012855, A012855.P6186638549755812045.a, A012866, A012866.P7204005431210211202.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -4, 2] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, -3] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -3] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A012864

/-! ## A012864.P14536971288252812118

`A012814(n)-A078027(A008587(n)+1)`
-/

namespace A012864.P14536971288252812118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012814 n - A078027 (A008587 n + 1).toNat

end

end A012864.P14536971288252812118

namespace A012864

/-- `A012814(n)-A078027(A008587(n)+1)` -/
def P14536971288252812118.Spec : Prop :=
  ∀ n, P14536971288252812118.a n = A012864 n

end A012864

/-! ## A012864.P17029655306718400425

`A012855(n)-(A012866(n)-Δ[A012866(n)])`
-/

namespace A012864.P17029655306718400425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012866 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012855 n - (A012866 n - (f1 (n + 1) - f1 n))

end

end A012864.P17029655306718400425

namespace A012864

/-- `A012855(n)-(A012866(n)-Δ[A012866(n)])` -/
def P17029655306718400425.Spec : Prop :=
  ∀ n, P17029655306718400425.a n = A012864 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17029655306718400425.correct : P17029655306718400425.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A012864, Nat.add_sub_cancel, A012864.P17029655306718400425.f1, A012864.P17029655306718400425.a, A012864.P11561687042486611278.a, A012855, A012855.P6186638549755812045.a, A012866, A012866.P7204005431210211202.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -4, 2] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, -3] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -3] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A012864

/-! ## A012864.P17067529425189235496

`A012855(n+1)+A012814(n)-A012880(n)`
-/

namespace A012864.P17067529425189235496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012855 (n + 1) + A012814 n - A012880 n

end

end A012864.P17067529425189235496

namespace A012864

/-- `A012855(n+1)+A012814(n)-A012880(n)` -/
def P17067529425189235496.Spec : Prop :=
  ∀ n, P17067529425189235496.a n = A012864 n

end A012864

/-! ## A012864.P14226904268662521713

`A012880(n+1)-(A012880(n)+A012814(n))`
-/

namespace A012864.P14226904268662521713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012880 (n + 1) - (A012880 n + A012814 n)

end

end A012864.P14226904268662521713

namespace A012864

/-- `A012880(n+1)-(A012880(n)+A012814(n))` -/
def P14226904268662521713.Spec : Prop :=
  ∀ n, P14226904268662521713.a n = A012864 n

end A012864

/-! ## A012864.P11763136500342644555

`Δ[A012493(n)-A012814(n)]-A012493(n)`
-/

namespace A012864.P11763136500342644555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012493 n - A012814 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A012493 n

end

end A012864.P11763136500342644555

namespace A012864

/-- `Δ[A012493(n)-A012814(n)]-A012493(n)` -/
def P11763136500342644555.Spec : Prop :=
  ∀ n, P11763136500342644555.a n = A012864 n

end A012864

/-!
# A012865: Numerators of coefficients in Taylor series expansion of log(cotan(x)*arcsin(x)).

The programs for A012865, there is no canonical definition to state claims against.
-/

/-! ## A012865.P11833315079498218593

`A354742(A041297(n))-A294529(n)`
-/

namespace A012865.P11833315079498218593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354742 (A041297 n).toNat - A294529 n

end

end A012865.P11833315079498218593

/-!
# A012866: a(n+3) = 5*a(n+2)-4*a(n+1)+a(n).

The programs for A012866, the canonical program `A012866.P7204005431210211202` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A012866 has offset 0).

The definition of A012866 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A012866.P7204005431210211202

`ogf((x-3x^2)/(1-5x+4x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A012866

/-- `ogf((x-3x^2)/(1-5x+4x^2-x^3))` -/
def P7204005431210211202.Spec : Prop :=
  ∀ n, P7204005431210211202.a n = A012866 n

theorem P7204005431210211202.correct : P7204005431210211202.Spec := by
  intro n
  simp only [A012866]

end A012866

/-! ## A012866.P8519649948335582535

`A012886(n)-A012855(n+1)`
-/

namespace A012866.P8519649948335582535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012886 n - A012855 (n + 1)

end

end A012866.P8519649948335582535

namespace A012866

/-- `A012886(n)-A012855(n+1)` -/
def P8519649948335582535.Spec : Prop :=
  ∀ n, P8519649948335582535.a n = A012866 n

/-- Found by the tactic `unfold_references`. -/
theorem P8519649948335582535.correct : P8519649948335582535.Spec := by
  intro n
  simp only [A012866, Nat.add_sub_cancel, A012866.P8519649948335582535.a, A012866.P7204005431210211202.a, A012855, A012855.P6186638549755812045.a, A012886, A012886.P59936076625362143.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A012866

/-! ## A012866.P15288866395997951289

`(A012880(n)+A012855(n))/2`
-/

namespace A012866.P15288866395997951289
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A012880 n + A012855 n : ℚ) / 2

end

end A012866.P15288866395997951289

namespace A012866

/-- `(A012880(n)+A012855(n))/2` -/
def P15288866395997951289.Spec : Prop :=
  ∀ n, P15288866395997951289.a n = (A012866 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15288866395997951289.correct : P15288866395997951289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012866] [A012866.P15288866395997951289.a, A012866.P7204005431210211202.a] [A012855, A012855.P6186638549755812045.a, A012880, A012880.P3724373885116586387.f1, A012880.P3724373885116586387.a, A012864, A012864.P11561687042486611278.a]

end A012866

/-! ## A012866.P3426356787730502453

`A012855(n)+Δ[A012855(n+1)]`
-/

namespace A012866.P3426356787730502453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012855 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012855 n + (f1 (n + 1) - f1 n)

end

end A012866.P3426356787730502453

namespace A012866

/-- `A012855(n)+Δ[A012855(n+1)]` -/
def P3426356787730502453.Spec : Prop :=
  ∀ n, P3426356787730502453.a n = A012866 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3426356787730502453.correct : P3426356787730502453.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A012866, Nat.add_sub_cancel, A012866.P3426356787730502453.f1, A012866.P3426356787730502453.a, A012866.P7204005431210211202.a, A012855, A012855.P6186638549755812045.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -3] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A012866

/-! ## A012866.P10429767351778804207

`2*A012880(n)-A012781(n)`
-/

namespace A012866.P10429767351778804207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A012880 n - A012781 n

end

end A012866.P10429767351778804207

namespace A012866

/-- `2*A012880(n)-A012781(n)` -/
def P10429767351778804207.Spec : Prop :=
  ∀ n, P10429767351778804207.a n = A012866 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10429767351778804207.correct : P10429767351778804207.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012866] [A012866.P10429767351778804207.a, A012866.P7204005431210211202.a] [A012781, A012781.P2702030886372314705.a, A012880, A012880.P3724373885116586387.f1, A012880.P3724373885116586387.a, A012855, A012855.P6186638549755812045.a, A012864, A012864.P11561687042486611278.a]

end A012866

/-! ## A012866.P17019344975687223236

`A012886(n+1)-2*A012864(n)`
-/

namespace A012866.P17019344975687223236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012886 (n + 1) - 2 * A012864 n

end

end A012866.P17019344975687223236

namespace A012866

/-- `A012886(n+1)-2*A012864(n)` -/
def P17019344975687223236.Spec : Prop :=
  ∀ n, P17019344975687223236.a n = A012866 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17019344975687223236.correct : P17019344975687223236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012866] [A012866.P17019344975687223236.a, A012866.P7204005431210211202.a] [A012864, A012864.P11561687042486611278.a, A012886, A012886.P59936076625362143.a, A012855, A012855.P6186638549755812045.a]

end A012866

/-! ## A012866.P17322358672474254064

`A012814(n)+A012855(n)-A012781(n)`
-/

namespace A012866.P17322358672474254064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012814 n + (A012855 n - A012781 n)

end

end A012866.P17322358672474254064

namespace A012866

/-- `A012814(n)+A012855(n)-A012781(n)` -/
def P17322358672474254064.Spec : Prop :=
  ∀ n, P17322358672474254064.a n = A012866 n

end A012866

/-! ## A012866.P6075582246195681112

`A012855(n+1)+A012781(n)-A012864(n)`
-/

namespace A012866.P6075582246195681112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012855 (n + 1) + (A012781 n - A012864 n)

end

end A012866.P6075582246195681112

namespace A012866

/-- `A012855(n+1)+A012781(n)-A012864(n)` -/
def P6075582246195681112.Spec : Prop :=
  ∀ n, P6075582246195681112.a n = A012866 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6075582246195681112.correct : P6075582246195681112.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A012866, Nat.add_sub_cancel, A012866.P6075582246195681112.a, A012866.P7204005431210211202.a, A012781, A012781.P2702030886372314705.a, A012855, A012855.P6186638549755812045.a, A012864, A012864.P11561687042486611278.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -3] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -4, 2] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A012866

/-! ## A012866.P1210393588084519466

`A012864(n+1)+A012855(n)-A012880(n+1)`
-/

namespace A012866.P1210393588084519466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012864 (n + 1) + (A012855 n - A012880 (n + 1))

end

end A012866.P1210393588084519466

namespace A012866

/-- `A012864(n+1)+A012855(n)-A012880(n+1)` -/
def P1210393588084519466.Spec : Prop :=
  ∀ n, P1210393588084519466.a n = A012866 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1210393588084519466.correct : P1210393588084519466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012866] [A012866.P1210393588084519466.a, A012866.P7204005431210211202.a] [A012855, A012855.P6186638549755812045.a, A012864, A012864.P11561687042486611278.a, A012880, A012880.P3724373885116586387.f1, A012880.P3724373885116586387.a]

end A012866

/-! ## A012866.P10024937435004251651

`A012880(n+1)+A012880(n)-A012864(n+1)`
-/

namespace A012866.P10024937435004251651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012880 (n + 1) + (A012880 n - A012864 (n + 1))

end

end A012866.P10024937435004251651

namespace A012866

/-- `A012880(n+1)+A012880(n)-A012864(n+1)` -/
def P10024937435004251651.Spec : Prop :=
  ∀ n, P10024937435004251651.a n = A012866 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10024937435004251651.correct : P10024937435004251651.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012866] [A012866.P10024937435004251651.a, A012866.P7204005431210211202.a] [A012864, A012864.P11561687042486611278.a, A012880, A012880.P3724373885116586387.f1, A012880.P3724373885116586387.a, A012855, A012855.P6186638549755812045.a]

end A012866

/-!
# A012868: Numerators of coefficients in Taylor series expansion of log(cotan(x)*arcsinh(x)).

The programs for A012868, there is no canonical definition to state claims against.
-/

/-! ## A012868.P10499614808437979193

`A353390(2^n)-round(1/acot(n))`
-/

namespace A012868.P10499614808437979193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353390 (2 ^ n) - SequenceMachineLib.roundAway (1 / SequenceMachineLib.acot (n : ℝ))

end

end A012868.P10499614808437979193

/-!
# A012870: Numerator of [x^(4n+2)] in the Taylor series -log(cot(x)*tanh(x)).

The programs for A012870, there is no canonical definition to state claims against.
-/

/-! ## A012870.P15001386954907932343

`2*A171078(2*n+1)`
-/

namespace A012870.P15001386954907932343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A171078 (2 * n + 1)

end

end A012870.P15001386954907932343

/-! ## A012870.P11844620033046481103

`2*A068917(n+1)*A001316(n)`
-/

namespace A012870.P11844620033046481103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A068917 (n + 1) * A001316 n

end

end A012870.P11844620033046481103

/-! ## A012870.P14350685491141489837

`2*A001316(n)*A036280(2*n+1)`
-/

namespace A012870.P14350685491141489837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001316 n * A036280 (2 * n + 1)

end

end A012870.P14350685491141489837

/-! ## A012870.P2473833483648309848

`A001316(A005408(n))*A068917(n+1)`
-/

namespace A012870.P2473833483648309848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A005408 n).toNat * A068917 (n + 1)

end

end A012870.P2473833483648309848

/-! ## A012870.P9996883877719952554

`A005843(A001316(n))*A068917(n+1)`
-/

namespace A012870.P9996883877719952554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A001316 n).toNat * A068917 (n + 1)

end

end A012870.P9996883877719952554

/-!
# A012872: Expansion of e.g.f.: arcsin(sech(x)*log(x+1))=x-1/2!*x^2-6/4!*x^4+43/5!*x^5-195/6!*x^6...

The programs for A012872, there is no canonical definition to state claims against.
-/

/-! ## A012872.P10339911881692202799

`or(A009572(n), A168042(A006248(n+1)))`
-/

namespace A012872.P10339911881692202799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A009572 n) (A168042 (A006248 (n + 1)).toNat)

end

end A012872.P10339911881692202799

/-!
# A012874: Expansion of e.g.f.: arcsinh(sech(x)*log(x+1))=x-1/2!*x^2-2/3!*x^3+6/4!*x^4+33/5!*x^5...

The programs for A012874, there is no canonical definition to state claims against.
-/

/-! ## A012874.P13173728328656612276

`A322391(A107845(n+1))-A356905(n)`
-/

namespace A012874.P13173728328656612276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322391 (A107845 (n + 1)).toNat - A356905 n

end

end A012874.P13173728328656612276

/-!
# A012880: a(n+3) = 5*a(n+2)-4*a(n+1)+a(n).

The programs for A012880, the canonical program `A012880.P3724373885116586387` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A012880 has offset 0).

The definition of A012880 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A012880.P14831573478679198605

`ogf((x-2x^2)/(1-5x+4x^2-x^3))`
-/

namespace A012880.P14831573478679198605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2] [1, -5, 4, -1] n

end

end A012880.P14831573478679198605

namespace A012880

/-- `ogf((x-2x^2)/(1-5x+4x^2-x^3))` -/
def P14831573478679198605.Spec : Prop :=
  ∀ n, P14831573478679198605.a n = A012880 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14831573478679198605.correct : P14831573478679198605.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A012880, Nat.add_sub_cancel, A012880.P14831573478679198605.a, A012880.P3724373885116586387.f1, A012880.P3724373885116586387.a, A012855, A012855.P6186638549755812045.a, A012864, A012864.P11561687042486611278.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -2] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -4, 2] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A012880

/-! ## A012880.P3724373885116586387

`A012864(n)-Δ[A012855(n)]`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A012880

/-- `A012864(n)-Δ[A012855(n)]` -/
def P3724373885116586387.Spec : Prop :=
  ∀ n, P3724373885116586387.a n = A012880 n

theorem P3724373885116586387.correct : P3724373885116586387.Spec := by
  intro n
  simp only [A012880]

end A012880

/-! ## A012880.P16461828912639462557

`2*A012866(n)-A012855(n)`
-/

namespace A012880.P16461828912639462557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A012866 n - A012855 n

end

end A012880.P16461828912639462557

namespace A012880

/-- `2*A012866(n)-A012855(n)` -/
def P16461828912639462557.Spec : Prop :=
  ∀ n, P16461828912639462557.a n = A012880 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16461828912639462557.correct : P16461828912639462557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012880] [A012880.P16461828912639462557.a, A012880.P3724373885116586387.f1, A012880.P3724373885116586387.a] [A012855, A012855.P6186638549755812045.a, A012864, A012864.P11561687042486611278.a, A012866, A012866.P7204005431210211202.a]

end A012880

/-! ## A012880.P5857096327932590395

`A012866(n)+Δ[A012855(n+1)]`
-/

namespace A012880.P5857096327932590395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012855 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012866 n + (f1 (n + 1) - f1 n)

end

end A012880.P5857096327932590395

namespace A012880

/-- `A012866(n)+Δ[A012855(n+1)]` -/
def P5857096327932590395.Spec : Prop :=
  ∀ n, P5857096327932590395.a n = A012880 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5857096327932590395.correct : P5857096327932590395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012880] [A012880.P5857096327932590395.f1, A012880.P5857096327932590395.a, A012880.P3724373885116586387.f1, A012880.P3724373885116586387.a] [A012855, A012855.P6186638549755812045.a, A012864, A012864.P11561687042486611278.a, A012866, A012866.P7204005431210211202.a]

end A012880

/-! ## A012880.P438990994809656377

`A012855(n)+A012864(n)-A012855(n+1)`
-/

namespace A012880.P438990994809656377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012855 n + (A012864 n - A012855 (n + 1))

end

end A012880.P438990994809656377

namespace A012880

/-- `A012855(n)+A012864(n)-A012855(n+1)` -/
def P438990994809656377.Spec : Prop :=
  ∀ n, P438990994809656377.a n = A012880 n

/-- Found by the tactic `unfold_ring`. -/
theorem P438990994809656377.correct : P438990994809656377.Spec := by
  intro n
  simp only [A012880, Nat.add_sub_cancel, A012880.P438990994809656377.a, A012880.P3724373885116586387.f1, A012880.P3724373885116586387.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A012880

/-! ## A012880.P5979549718672396659

`A012866(n+1)-A012864(n)`
-/

namespace A012880.P5979549718672396659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012866 (n + 1) - A012864 n

end

end A012880.P5979549718672396659

namespace A012880

/-- `A012866(n+1)-A012864(n)` -/
def P5979549718672396659.Spec : Prop :=
  ∀ n, P5979549718672396659.a n = A012880 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5979549718672396659.correct : P5979549718672396659.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012880] [A012880.P5979549718672396659.a, A012880.P3724373885116586387.f1, A012880.P3724373885116586387.a] [A012855, A012855.P6186638549755812045.a, A012864, A012864.P11561687042486611278.a, A012866, A012866.P7204005431210211202.a]

end A012880

/-! ## A012880.P584968811953425713

`2*A012781(n)-A012814(n)`
-/

namespace A012880.P584968811953425713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A012781 n - A012814 n

end

end A012880.P584968811953425713

namespace A012880

/-- `2*A012781(n)-A012814(n)` -/
def P584968811953425713.Spec : Prop :=
  ∀ n, P584968811953425713.a n = A012880 n

end A012880

/-! ## A012880.P18221391762619337648

`(A012866(n)+A012781(n))/2`
-/

namespace A012880.P18221391762619337648
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A012866 n + A012781 n : ℚ) / 2

end

end A012880.P18221391762619337648

namespace A012880

/-- `(A012866(n)+A012781(n))/2` -/
def P18221391762619337648.Spec : Prop :=
  ∀ n, P18221391762619337648.a n = (A012880 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18221391762619337648.correct : P18221391762619337648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012880] [A012880.P18221391762619337648.a, A012880.P3724373885116586387.f1, A012880.P3724373885116586387.a] [A012781, A012781.P2702030886372314705.a, A012855, A012855.P6186638549755812045.a, A012864, A012864.P11561687042486611278.a, A012866, A012866.P7204005431210211202.a]

end A012880

/-! ## A012880.P16923755351775970892

`(A012855(n)+A012814(n))/2`
-/

namespace A012880.P16923755351775970892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A012855 n + A012814 n : ℚ) / 2

end

end A012880.P16923755351775970892

namespace A012880

/-- `(A012855(n)+A012814(n))/2` -/
def P16923755351775970892.Spec : Prop :=
  ∀ n, P16923755351775970892.a n = (A012880 n : ℚ)

end A012880

/-! ## A012880.P5428228339186423881

`3*A012781(n)-A012493(n)`
-/

namespace A012880.P5428228339186423881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A012781 n - A012493 n

end

end A012880.P5428228339186423881

namespace A012880

/-- `3*A012781(n)-A012493(n)` -/
def P5428228339186423881.Spec : Prop :=
  ∀ n, P5428228339186423881.a n = A012880 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5428228339186423881.correct : P5428228339186423881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012880] [A012880.P5428228339186423881.a, A012880.P3724373885116586387.f1, A012880.P3724373885116586387.a] [A012493, A012493.P7495610391333742434.a, A012781, A012781.P2702030886372314705.a, A012855, A012855.P6186638549755812045.a, A012864, A012864.P11561687042486611278.a]

end A012880

/-! ## A012880.P14519385393249217209

`A012814(n)-(A012781(n)-A012866(n))`
-/

namespace A012880.P14519385393249217209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012814 n - (A012781 n - A012866 n)

end

end A012880.P14519385393249217209

namespace A012880

/-- `A012814(n)-(A012781(n)-A012866(n))` -/
def P14519385393249217209.Spec : Prop :=
  ∀ n, P14519385393249217209.a n = A012880 n

end A012880

/-! ## A012880.P4398752823365668041

`A012855(n+1)+A012814(n)-A012864(n)`
-/

namespace A012880.P4398752823365668041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012855 (n + 1) + A012814 n - A012864 n

end

end A012880.P4398752823365668041

namespace A012880

/-- `A012855(n+1)+A012814(n)-A012864(n)` -/
def P4398752823365668041.Spec : Prop :=
  ∀ n, P4398752823365668041.a n = A012880 n

end A012880

/-!
# A012883: Numbers in which every prefix (in base 10) is 1 or a prime.

The programs for A012883, there is no canonical definition to state claims against.
-/

/-! ## A012883.P8568523723055993

`record[A014963(A117818(A067080(n+1)))]`
-/

namespace A012883.P8568523723055993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A117818 (A067080 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012883.P8568523723055993

/-! ## A012883.P4128431198098205469

`record[A117818(n+1)²/A117818(A067080(n+1))]`
-/

namespace A012883.P4128431198098205469
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A117818 (n + 1) ^ 2 : ℚ) / (A117818 (A067080 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A012883.P4128431198098205469

/-! ## A012883.P11027709578132667059

`eq[n, A257173(A106647(n))]`
-/

namespace A012883.P11027709578132667059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257173 (A106647 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A012883.P11027709578132667059

/-! ## A012883.P10231439240520582543

`∩[A065520(n+1), A377357(n+1)]`
-/

namespace A012883.P10231439240520582543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065520 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377357 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A012883.P10231439240520582543

/-! ## A012883.P7837660229057652338

`eq[A265315(A262928(n)), A325830(n)]`
-/

namespace A012883.P7837660229057652338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265315 (A262928 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325830 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A012883.P7837660229057652338

/-!
# A012884: Numbers such that every prefix and suffix is 1 or a prime.

The programs for A012884, there is no canonical definition to state claims against.
-/

/-! ## A012884.P7712186956953988031

`∩[A012883(n+1), A143390(n+1)]`
-/

namespace A012884.P7712186956953988031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012883 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143390 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A012884.P7712186956953988031

/-!
# A012886: a(n+3) = 5*a(n+2)-4*a(n+1)+a(n).

The programs for A012886, the canonical program `A012886.P59936076625362143` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A012886 has offset 0).

The definition of A012886 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A012886.P7984418978343457481

`ogf((-1+3x+3x^2)/(-1+5x-4x^2+x^3))`
-/

namespace A012886.P7984418978343457481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, -3] [1, -5, 4, -1] n

end

end A012886.P7984418978343457481

namespace A012886

/-- `ogf((-1+3x+3x^2)/(-1+5x-4x^2+x^3))` -/
def P7984418978343457481.Spec : Prop :=
  ∀ n, P7984418978343457481.a n = A012886 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7984418978343457481.correct : P7984418978343457481.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A012886, Nat.add_sub_cancel, A012886.P7984418978343457481.a, A012886.P59936076625362143.a, A012855, A012855.P6186638549755812045.a, A012866, A012866.P7204005431210211202.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -3, -3] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -3] [1, -5, 4, -1] [1] [1, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A012886

/-! ## A012886.P59936076625362143

`A012866(n)+A012855(n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A012886

/-- `A012866(n)+A012855(n+1)` -/
def P59936076625362143.Spec : Prop :=
  ∀ n, P59936076625362143.a n = A012886 n

theorem P59936076625362143.correct : P59936076625362143.Spec := by
  intro n
  simp only [A012886]

end A012886

/-! ## A012886.P93688791821991999

`A012855(n+2)+A012855(n)`
-/

namespace A012886.P93688791821991999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012855 (n + 2) + A012855 n

end

end A012886.P93688791821991999

namespace A012886

/-- `A012855(n+2)+A012855(n)` -/
def P93688791821991999.Spec : Prop :=
  ∀ n, P93688791821991999.a n = A012886 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P93688791821991999.correct : P93688791821991999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A012886] [A012886.P93688791821991999.a, A012886.P59936076625362143.a] [A012855, A012855.P6186638549755812045.a, A012866, A012866.P7204005431210211202.a]

end A012886

/-! ## A012886.P7055119344672370295

`A078027(A008587(n))+A012855(n)`
-/

namespace A012886.P7055119344672370295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (A008587 n).toNat + A012855 n

end

end A012886.P7055119344672370295

namespace A012886

/-- `A078027(A008587(n))+A012855(n)` -/
def P7055119344672370295.Spec : Prop :=
  ∀ n, P7055119344672370295.a n = A012886 n

end A012886

/-! ## A012886.P15609851507472691893

`A012866(n+1)+A012866(n)-A012814(n)`
-/

namespace A012886.P15609851507472691893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012866 (n + 1) + (A012866 n - A012814 n)

end

end A012886.P15609851507472691893

namespace A012886

/-- `A012866(n+1)+A012866(n)-A012814(n)` -/
def P15609851507472691893.Spec : Prop :=
  ∀ n, P15609851507472691893.a n = A012886 n

end A012886

/-! ## A012886.P14044890585525271565

`A078027(A008587(n))+2*A012880(n)-A012814(n)`
-/

namespace A012886.P14044890585525271565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (A008587 n).toNat + (2 * A012880 n - A012814 n)

end

end A012886.P14044890585525271565

namespace A012886

/-- `A078027(A008587(n))+2*A012880(n)-A012814(n)` -/
def P14044890585525271565.Spec : Prop :=
  ∀ n, P14044890585525271565.a n = A012886 n

end A012886

/-!
# A012887: exp(sin(x)+log(x+1))=1+2*x+3/2!*x^2+3/3!*x^3-3/4!*x^4-23/5!*x^5...

The programs for A012887, there is no canonical definition to state claims against.
-/

/-! ## A012887.P14833288631435021852

`A009206(n)+A002017(n)`
-/

namespace A012887.P14833288631435021852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009206 n + A002017 n

end

end A012887.P14833288631435021852

/-! ## A012887.P16430950833231096827

`A012896(n)+A012892(n)`
-/

namespace A012887.P16430950833231096827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012896 n + A012892 n

end

end A012887.P16430950833231096827

/-! ## A012887.P16076456312645344198

`A002017(n)+n*A002017(abs(1-n))`
-/

namespace A012887.P16076456312645344198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002017 n + (n : ℤ) * A002017 |1 - (n : ℤ)|.toNat

end

end A012887.P16076456312645344198

/-! ## A012887.P10183358578601912488

`A009206(n)+A009206(n+1)/(n+1)`
-/

namespace A012887.P10183358578601912488
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009206 n : ℚ) + (A009206 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A012887.P10183358578601912488

/-! ## A012887.P16211726014806113904

`A009206(n)+∑{#}[n, C(n, #)*A009209(#)]`
-/

namespace A012887.P16211726014806113904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009206 n + ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A009209 k

end

end A012887.P16211726014806113904

/-!
# A012890: Expansion of e.g.f. arctan(sin(x) + log(x+1)).

The programs for A012890, there is no canonical definition to state claims against.
-/

/-! ## A012890.P14933929365097004368

`A013073(n)-A004198(A176043(n))`
-/

namespace A012890.P14933929365097004368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013073 n - A004198 (A176043 n).toNat

end

end A012890.P14933929365097004368

/-!
# A012892: E.g.f.: sinh(sin(x)+log(x+1)).

The programs for A012892, there is no canonical definition to state claims against.
-/

/-! ## A012892.P11149861152732259991

`A002017(n)+A009206(n)-A012896(n)`
-/

namespace A012892.P11149861152732259991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002017 n + (A009206 n - A012896 n)

end

end A012892.P11149861152732259991

/-! ## A012892.P18242067733302950749

`A002017(n)+n*A002017(abs(1-n))-A012896(n)`
-/

namespace A012892.P18242067733302950749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002017 n + (n : ℤ) * A002017 |1 - (n : ℤ)|.toNat - A012896 n

end

end A012892.P18242067733302950749

/-! ## A012892.P8664010778679638697

`A009206(n)+A009206(n+1)/(n+1)-A012896(n)`
-/

namespace A012892.P8664010778679638697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009206 n : ℚ) + (A009206 (n + 1) : ℚ) / (n + 1 : ℚ) - (A012896 n : ℚ)

end

end A012892.P8664010778679638697

/-! ## A012892.P6375906096335287107

`A012887(n)-A012896(n)`
-/

namespace A012892.P6375906096335287107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012887 n - A012896 n

end

end A012892.P6375906096335287107

/-!
# A012893: arcsinh(sin(x)+log(x+1)) = 2*x-1/2!*x^2-7/3!*x^3+18/4!*x^4+243/5!*x^5...

The programs for A012893, there is no canonical definition to state claims against.
-/

/-! ## A012893.P17821291144611566359

`A013075(n)-A004198(A176043(n))`
-/

namespace A012893.P17821291144611566359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013075 n - A004198 (A176043 n).toNat

end

end A012893.P17821291144611566359

/-!
# A012894: tanh(sin(x)+log(x+1))=2*x-1/2!*x^2-15/3!*x^3+42/4!*x^4+397/5!*x^5...

The programs for A012894, there is no canonical definition to state claims against.
-/

/-! ## A012894.P15592528872207742941

`A013076(n)-A004198(A176043(n))`
-/

namespace A012894.P15592528872207742941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013076 n - A004198 (A176043 n).toNat

end

end A012894.P15592528872207742941

/-!
# A012895: Expansion of e.g.f.: arctanh(sin(x)+log(x+1))=2*x-1/2!*x^2+17/3!*x^3-54/4!*x^4+933/5!*x^5...

The programs for A012895, there is no canonical definition to state claims against.
-/

/-! ## A012895.P5503498231493973818

`A013077(n)-A004198(A176043(n))`
-/

namespace A012895.P5503498231493973818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013077 n - A004198 (A176043 n).toNat

end

end A012895.P5503498231493973818

/-!
# A012896: cosh(sin(x)+log(x+1))=1+4/2!*x^2-6/3!*x^3+27/4!*x^4-150/5!*x^5...

The programs for A012896, there is no canonical definition to state claims against.
-/

/-! ## A012896.P15177731120676230132

`A002017(n)+A009206(n)-A012892(n)`
-/

namespace A012896.P15177731120676230132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002017 n + (A009206 n - A012892 n)

end

end A012896.P15177731120676230132

/-! ## A012896.P5443662189896015382

`A002017(n)+n*A002017(abs(1-n))-A012892(n)`
-/

namespace A012896.P5443662189896015382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002017 n + (n : ℤ) * A002017 |1 - (n : ℤ)|.toNat - A012892 n

end

end A012896.P5443662189896015382

/-! ## A012896.P11238696024827421979

`A009206(n)+A009206(n+1)/(n+1)-A012892(n)`
-/

namespace A012896.P11238696024827421979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009206 n : ℚ) + (A009206 (n + 1) : ℚ) / (n + 1 : ℚ) - (A012892 n : ℚ)

end

end A012896.P11238696024827421979

/-! ## A012896.P16632541662859259542

`A012887(n)-A012892(n)`
-/

namespace A012896.P16632541662859259542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012887 n - A012892 n

end

end A012896.P16632541662859259542

/-!
# A012897: sec(sin(x)+log(x+1))=1+4/2!*x^2-6/3!*x^3+91/4!*x^4-470/5!*x^5...

The programs for A012897, there is no canonical definition to state claims against.
-/

/-! ## A012897.P16532822109228008429

`A013079(A073787(n))`
-/

namespace A012897.P16532822109228008429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013079 (A073787 n).toNat

end

end A012897.P16532822109228008429

/-!
# A012898: Expansion of e.g.f.: sech(sin(x)+log(x+1))=1-4/2!*x^2+6/3!*x^3+69/4!*x^4-330/5!*x^5...

The programs for A012898, there is no canonical definition to state claims against.
-/

/-! ## A012898.P1470737185432410562

`A013080(n*A146800(n+1))`
-/

namespace A012898.P1470737185432410562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013080 ((n : ℤ) * A146800 (n + 1)).toNat

end

end A012898.P1470737185432410562

/-! ## A012898.P14669299845155702659

`A125005(A100845(n))+A013080(n)`
-/

namespace A012898.P14669299845155702659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125005 (A100845 n).toNat + A013080 n

end

end A012898.P14669299845155702659

/-!
# A012899: E.g.f.: exp(arcsin(x)+log(x+1)).

The programs for A012899, there is no canonical definition to state claims against.
-/

/-! ## A012899.P9595732374132201130

`A012908(n)+A012904(n)`
-/

namespace A012899.P9595732374132201130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012908 n + A012904 n

end

end A012899.P9595732374132201130

/-! ## A012899.P10197492493046230186

`A184305(A266821(n))`
-/

namespace A012899.P10197492493046230186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184305 (A266821 n).toNat

end

end A012899.P10197492493046230186

/-! ## A012899.P2989091161596516054

`∑[A081611(A129333(n))]`
-/

namespace A012899.P2989091161596516054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081611 (A129333 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A012899.P2989091161596516054

