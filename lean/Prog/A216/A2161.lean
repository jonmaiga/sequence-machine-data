import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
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
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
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
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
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
import Seq.Opaque.C009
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A216100: a(n) = 11^n mod 100.

The programs for A216100, the canonical program `A216100.P3076811110068937510` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216100 has offset 0).

The definition of A216100 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(11^n)%100` (program `A216100.P3076811110068937510`, by `A216100.P3076811110068937510.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A216100.P5017819231867364523

`ogf((1+11x+21x^2+31x^3+41x^4+51x^5+61x^6+71x^7+81x^8+91x^9)/(1-x^10))`
-/

namespace A216100.P5017819231867364523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 11, 21, 31, 41, 51, 61, 71, 81, 91] [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] n

end

end A216100.P5017819231867364523

namespace A216100

/-- `ogf((1+11x+21x^2+31x^3+41x^4+51x^5+61x^6+71x^7+81x^8+91x^9)/(1-x^10))` -/
def P5017819231867364523.Spec : Prop :=
  ∀ n, P5017819231867364523.a n = A216100 n

end A216100

/-! ## A216100.P3076811110068937510

`(11^n)%100`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216100

/-- `(11^n)%100` -/
def P3076811110068937510.Spec : Prop :=
  ∀ n, (P3076811110068937510.a n : ℤ) = A216100 n

theorem P3076811110068937510.correct : P3076811110068937510.Spec := by
  intro n
  simp only [A216100]

end A216100

/-!
# A216101: Primes which are the integer harmonic mean of the previous prime and the following prime.

The programs for A216101, the canonical program `A216101.P10600526339822882131` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216101 has offset 1).

The definition of A216101 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216101.P10600526339822882131

`p?[floor(sqrt(A152530(n+2)))]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A216101

/-- `p?[floor(sqrt(A152530(n+2)))]` -/
def P10600526339822882131.Spec : Prop :=
  ∀ n, P10600526339822882131.a n = A216101 (n + 1)

theorem P10600526339822882131.correct : P10600526339822882131.Spec := by
  intro n
  simp only [A216101, Nat.add_sub_cancel]

end A216101

/-! ## A216101.P7203078108943468134

`p?[round(sqrt(A152532(n+3)))]`
-/

namespace A216101.P7203078108943468134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A152532 (n + 3) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216101.P7203078108943468134

namespace A216101

/-- `p?[round(sqrt(A152532(n+3)))]` -/
def P7203078108943468134.Spec : Prop :=
  ∀ n, P7203078108943468134.a n = A216101 (n + 1)

end A216101

/-! ## A216101.P14973949125828631073

`A216098(floor(atan(n)+n)+3)`
-/

namespace A216101.P14973949125828631073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216098 (⌊Real.arctan (n : ℝ) + (n : ℝ)⌋ + 3).toNat

end

end A216101.P14973949125828631073

namespace A216101

/-- `A216098(floor(atan(n)+n)+3)` -/
def P14973949125828631073.Spec : Prop :=
  ∀ n, P14973949125828631073.a n = A216101 (n + 1)

end A216101

/-! ## A216101.P5248556800463584113

`p?[A073273(n+1)%A056221(n+1)]`
-/

namespace A216101.P5248556800463584113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A073273 (n + 1)) (A056221 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216101.P5248556800463584113

namespace A216101

/-- `p?[A073273(n+1)%A056221(n+1)]` -/
def P5248556800463584113.Spec : Prop :=
  ∀ n, P5248556800463584113.a n = A216101 (n + 1)

end A216101

/-! ## A216101.P4122315232435781517

`A073273(eq[2, 1-A073272(n+1)]+1)`
-/

namespace A216101.P4122315232435781517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A073272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073273 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A216101.P4122315232435781517

namespace A216101

/-- `A073273(eq[2, 1-A073272(n+1)]+1)` -/
def P4122315232435781517.Spec : Prop :=
  ∀ n, P4122315232435781517.a n = A216101 (n + 1)

end A216101

/-! ## A216101.P12407022315872746856

`p?[lcm(A073272(n+1), A073273(n+1))]`
-/

namespace A216101.P12407022315872746856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A073272 (n + 1)) (A073273 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A216101.P12407022315872746856

namespace A216101

/-- `p?[lcm(A073272(n+1), A073273(n+1))]` -/
def P12407022315872746856.Spec : Prop :=
  ∀ n, (P12407022315872746856.a n : ℤ) = A216101 (n + 1)

end A216101

/-! ## A216101.P17218203862225827296

`p?[-(A065091(n+1)*A073272(n+1))]`
-/

namespace A216101.P17218203862225827296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A065091 (n + 1) * A073272 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216101.P17218203862225827296

namespace A216101

/-- `p?[-(A065091(n+1)*A073272(n+1))]` -/
def P17218203862225827296.Spec : Prop :=
  ∀ n, P17218203862225827296.a n = A216101 (n + 1)

end A216101

/-! ## A216101.P15329505574070875181

`filter[A216098(n+3), A093521(#)]`
-/

namespace A216101.P15329505574070875181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216098 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A093521 (f1 j).toNat = 1) n)

end

end A216101.P15329505574070875181

namespace A216101

/-- `filter[A216098(n+3), A093521(#)]` -/
def P15329505574070875181.Spec : Prop :=
  ∀ n, P15329505574070875181.a n = A216101 (n + 1)

end A216101

/-! ## A216101.P3328827642651947405

`∩[A136491(n+1), A216098(n+1)]`
-/

namespace A216101.P3328827642651947405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136491 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216098 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216101.P3328827642651947405

namespace A216101

/-- `∩[A136491(n+1), A216098(n+1)]` -/
def P3328827642651947405.Spec : Prop :=
  ∀ n, (P3328827642651947405.a n : ℤ) = A216101 (n + 1)

end A216101

/-!
# A216102: 10's-complement of A216103.

The programs for A216102, there is no canonical definition to state claims against.
-/

/-! ## A216102.P8462950625727413140

`floor(acot(n))+9-A216103(n+1)`
-/

namespace A216102.P8462950625727413140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ)⌋ + (9 - A216103 (n + 1))

end

end A216102.P8462950625727413140

/-! ## A216102.P16955624947397970173

`A000007(n)+9-A216103(n+1)`
-/

namespace A216102.P16955624947397970173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (9 - A216103 (n + 1))

end

end A216102.P16955624947397970173

/-! ## A216102.P5908952949248396065

`10-(A216103(n+1)+A178334(n))`
-/

namespace A216102.P5908952949248396065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 - (A216103 (n + 1) + A178334 n)

end

end A216102.P5908952949248396065

/-! ## A216102.P6017762863749449312

`11-(A216103(n+1)+A040000(n))`
-/

namespace A216102.P6017762863749449312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 - (A216103 (n + 1) + A040000 n)

end

end A216102.P6017762863749449312

/-! ## A216102.P2514125620163912711

`or(9-A216103(n+1), floor(1/A000041(n)))`
-/

namespace A216102.P2514125620163912711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (9 - A216103 (n + 1)) ⌊1 / (A000041 n : ℚ)⌋

end

end A216102.P2514125620163912711

/-! ## A216102.P637754070262573028

`val(A000040(n+1), 2)+9-A216103(n+1)`
-/

namespace A216102.P637754070262573028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A000040 (n + 1)).toNat 2 : ℤ) + (9 - A216103 (n + 1))

end

end A216102.P637754070262573028

/-! ## A216102.P7025243605513834265

`9-A216103(n+1)-A008683(2*(n+1)²)`
-/

namespace A216102.P7025243605513834265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A216103 (n + 1) - A008683 (2 * (n + 1) ^ 2)

end

end A216102.P7025243605513834265

/-! ## A216102.P7010702925703886546

`char[n^5*A008683(n+2)]+9-A216103(n+1)`
-/

namespace A216102.P7010702925703886546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 5 : ℤ) * A008683 (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + (9 - A216103 (n + 1))

end

end A216102.P7010702925703886546

/-! ## A216102.P10346349720423433703

`A008683(A008574(n))+9-A216103(n+1)`
-/

namespace A216102.P10346349720423433703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A008574 n).toNat + (9 - A216103 (n + 1))

end

end A216102.P10346349720423433703

/-! ## A216102.P18345043575542152150

`A091663(n)+A018247(n)-A216103(n+1)`
-/

namespace A216102.P18345043575542152150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091663 n + A018247 n - A216103 (n + 1)

end

end A216102.P18345043575542152150

/-!
# A216103: [3^(5*10^(n+1)) mod 10^(2n+3) - 1]/(10^(2n+2)) mod 10.

The programs for A216103, there is no canonical definition to state claims against.
-/

/-! ## A216103.P4152096895661019166

`floor(acot(n))+9-A216102(n+1)`
-/

namespace A216103.P4152096895661019166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ)⌋ + (9 - A216102 (n + 1))

end

end A216103.P4152096895661019166

/-! ## A216103.P18181954865623727391

`A000007(n)+9-A216102(n+1)`
-/

namespace A216103.P18181954865623727391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (9 - A216102 (n + 1))

end

end A216103.P18181954865623727391

/-! ## A216103.P4047621887355960387

`10-(A216102(n+1)+A057427(n))`
-/

namespace A216103.P4047621887355960387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 - (A216102 (n + 1) + A057427 n)

end

end A216103.P4047621887355960387

/-! ## A216103.P11762640366591787987

`A057428(n)+10-A216102(n+1)`
-/

namespace A216103.P11762640366591787987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + (10 - A216102 (n + 1))

end

end A216103.P11762640366591787987

/-! ## A216103.P11763028406675908890

`A141044(n+1)+8-A216102(n+1)`
-/

namespace A216103.P11763028406675908890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141044 (n + 1) + 8 - A216102 (n + 1)

end

end A216103.P11763028406675908890

/-! ## A216103.P8791476885698386676

`A028310(n)+9-A216102(n+1)-n`
-/

namespace A216103.P8791476885698386676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n + (9 - A216102 (n + 1)) - (n : ℤ)

end

end A216103.P8791476885698386676

/-! ## A216103.P15768594554352984561

`A000010(n+2)%2-A216102(n+1)+9`
-/

namespace A216103.P15768594554352984561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000010 (n + 2)) 2 - A216102 (n + 1) + 9

end

end A216103.P15768594554352984561

/-! ## A216103.P11240731343796556663

`A000045(C(2, n+2))-A216102(n+1)+9`
-/

namespace A216103.P11240731343796556663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.choose 2 (n + 2)) - A216102 (n + 1) + 9

end

end A216103.P11240731343796556663

/-! ## A216103.P4547434035964654879

`9-A216102(n+1)-A008683(lcm(2, (n+1)²))`
-/

namespace A216103.P4547434035964654879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A216102 (n + 1) - A008683 (Nat.lcm 2 ((n + 1) ^ 2))

end

end A216103.P4547434035964654879

/-! ## A216103.P8905669459822217198

`A091663(n)+A018247(n)-A216102(n+1)`
-/

namespace A216103.P8905669459822217198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091663 n + A018247 n - A216102 (n + 1)

end

end A216103.P8905669459822217198

/-!
# A216104: 10's complement of A216105.

The programs for A216104, there is no canonical definition to state claims against.
-/

/-! ## A216104.P17395886159770616590

`floor(acot(n)+9-A216105(n+1))`
-/

namespace A216104.P17395886159770616590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ) + (9 - A216105 (n + 1) : ℝ)⌋

end

end A216104.P17395886159770616590

/-! ## A216104.P10836083302130077608

`A000007(n)+9-A216105(n+1)`
-/

namespace A216104.P10836083302130077608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (9 - A216105 (n + 1))

end

end A216104.P10836083302130077608

/-! ## A216104.P8661443366426526229

`A319394(∑[n])+9-A216105(n+1)`
-/

namespace A216104.P8661443366426526229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319394 (∑ j ∈ Finset.range (n + 1), f1 j) + (9 - A216105 (n + 1))

end

end A216104.P8661443366426526229

/-! ## A216104.P925574446555023745

`char[A075937(n)]+9-A216105(n+1)`
-/

namespace A216104.P925574446555023745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075937 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + (9 - A216105 (n + 1))

end

end A216104.P925574446555023745

/-! ## A216104.P10887054064855673605

`char[A075940(n)]+9-A216105(n+1)`
-/

namespace A216104.P10887054064855673605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075940 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + (9 - A216105 (n + 1))

end

end A216104.P10887054064855673605

/-! ## A216104.P18119329735564479858

`A063524(n+1)+9-A216105(n+1)`
-/

namespace A216104.P18119329735564479858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (n + 1) + (9 - A216105 (n + 1))

end

end A216104.P18119329735564479858

/-! ## A216104.P689829463313742256

`A036987(2*n)+9-A216105(n+1)`
-/

namespace A216104.P689829463313742256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (2 * n) + (9 - A216105 (n + 1))

end

end A216104.P689829463313742256

/-! ## A216104.P10078056621061889080

`A008486(n)%3+9-A216105(n+1)`
-/

namespace A216104.P10078056621061889080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008486 n) 3 + (9 - A216105 (n + 1))

end

end A216104.P10078056621061889080

/-! ## A216104.P5927609737797003514

`9-A216105(n+1)+A028310(n)-n`
-/

namespace A216104.P5927609737797003514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A216105 (n + 1) + (A028310 n - (n : ℤ))

end

end A216104.P5927609737797003514

/-! ## A216104.P2672447892348049866

`A008683((n+1)²)+9-A216105(n+1)`
-/

namespace A216104.P2672447892348049866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 ((n + 1) ^ 2) + (9 - A216105 (n + 1))

end

end A216104.P2672447892348049866

/-! ## A216104.P9655877220869940407

`char[A056466(n+1)]+9-A216105(n+1)`
-/

namespace A216104.P9655877220869940407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056466 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + (9 - A216105 (n + 1))

end

end A216104.P9655877220869940407

/-! ## A216104.P1061146859994251897

`or(9-A216105(n+1), char[A051022(n)-n])`
-/

namespace A216104.P1061146859994251897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051022 n - (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (9 - A216105 (n + 1)) ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A216104.P1061146859994251897

/-! ## A216104.P10145076831427990655

`val(A000040(n+1), 2)+9-A216105(n+1)`
-/

namespace A216104.P10145076831427990655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A000040 (n + 1)).toNat 2 : ℤ) + (9 - A216105 (n + 1))

end

end A216104.P10145076831427990655

/-! ## A216104.P14090348807554108518

`A000045(C(2, n+2))+9-A216105(n+1)`
-/

namespace A216104.P14090348807554108518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.choose 2 (n + 2)) + (9 - A216105 (n + 1))

end

end A216104.P14090348807554108518

/-! ## A216104.P2985040738540850316

`record[A006530(n+2)+1]%2+9-A216105(n+1)`
-/

namespace A216104.P2985040738540850316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 2 + (9 - A216105 (n + 1))

end

end A216104.P2985040738540850316

/-! ## A216104.P15971020670648355989

`C(2, n+2)*A000010(n+1)+9-A216105(n+1)`
-/

namespace A216104.P15971020670648355989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (n + 2) : ℤ) * A000010 (n + 1) + (9 - A216105 (n + 1))

end

end A216104.P15971020670648355989

/-! ## A216104.P11451785616496600162

`A018247(n)+A091663(n)-A216105(n+1)`
-/

namespace A216104.P11451785616496600162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018247 n + (A091663 n - A216105 (n + 1))

end

end A216104.P11451785616496600162

/-! ## A216104.P997530651001462402

`A018248(n)+A091664(n)-A216105(n+1)`
-/

namespace A216104.P997530651001462402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018248 n + (A091664 n - A216105 (n + 1))

end

end A216104.P997530651001462402

/-!
# A216105: [7^(5*10^(n+1)) mod 10^(2n+3) - 1]/(10^(2n+2)) mod 10.

The programs for A216105, there is no canonical definition to state claims against.
-/

/-! ## A216105.P2944588529382065326

`floor(acot(n)+9-A216104(n+1))`
-/

namespace A216105.P2944588529382065326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ) + (9 - A216104 (n + 1) : ℝ)⌋

end

end A216105.P2944588529382065326

/-! ## A216105.P17948523440587770709

`A000007(n)+9-A216104(n+1)`
-/

namespace A216105.P17948523440587770709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (9 - A216104 (n + 1))

end

end A216105.P17948523440587770709

/-! ## A216105.P9998994594190477572

`10-(A216104(1+n)+A057427(n))`
-/

namespace A216105.P9998994594190477572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 - (A216104 (1 + n) + A057427 n)

end

end A216105.P9998994594190477572

/-! ## A216105.P3145018303089309694

`10-(A216104(n+1)+A178334(n))`
-/

namespace A216105.P3145018303089309694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 - (A216104 (n + 1) + A178334 n)

end

end A216105.P3145018303089309694

/-! ## A216105.P1442495913442170568

`9-and(A198694(n), A216104(n+1))`
-/

namespace A216105.P1442495913442170568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - Int.land (A198694 n) (A216104 (n + 1))

end

end A216105.P1442495913442170568

/-! ## A216105.P3038443783422444183

`A084099(2*n)+9-A216104(n+1)`
-/

namespace A216105.P3038443783422444183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084099 (2 * n) + (9 - A216104 (n + 1))

end

end A216105.P3038443783422444183

/-! ## A216105.P1296632840369475742

`val(A011756(n+1), 2)+9-A216104(n+1)`
-/

namespace A216105.P1296632840369475742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A011756 (n + 1)).toNat 2 : ℤ) + (9 - A216104 (n + 1))

end

end A216105.P1296632840369475742

/-! ## A216105.P13881897082493077995

`A008683(6*(n+1)²)+9-A216104(n+1)`
-/

namespace A216105.P13881897082493077995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (6 * (n + 1) ^ 2) + (9 - A216104 (n + 1))

end

end A216105.P13881897082493077995

/-! ## A216105.P13296630663387762203

`A000035(A008458(n))+9-A216104(n+1)`
-/

namespace A216105.P13296630663387762203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A008458 n).toNat + (9 - A216104 (n + 1))

end

end A216105.P13296630663387762203

/-! ## A216105.P561463898545533228

`A091338(A008486(n))+9-A216104(n+1)`
-/

namespace A216105.P561463898545533228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091338 (A008486 n).toNat + (9 - A216104 (n + 1))

end

end A216105.P561463898545533228

/-! ## A216105.P12936059692472650250

`A018247(n)+A091663(n)-A216104(n+1)`
-/

namespace A216105.P12936059692472650250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018247 n + (A091663 n - A216104 (n + 1))

end

end A216105.P12936059692472650250

/-! ## A216105.P10243061466252260251

`A018248(n)+A091664(n)-A216104(n+1)`
-/

namespace A216105.P10243061466252260251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018248 n + (A091664 n - A216104 (n + 1))

end

end A216105.P10243061466252260251

/-! ## A216105.P16988753154115980947

`A063006(n)+A091661(n)-A216104(n+1)`
-/

namespace A216105.P16988753154115980947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063006 n + (A091661 n - A216104 (n + 1))

end

end A216105.P16988753154115980947

/-! ## A216105.P10833014936383329348

`A120817(n)+A120818(n)-A216104(n+1)`
-/

namespace A216105.P10833014936383329348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120817 n + (A120818 n - A216104 (n + 1))

end

end A216105.P10833014936383329348

/-! ## A216105.P4465716195472800006

`A225457(n)+A225460(n)-A216104(n+1)`
-/

namespace A216105.P4465716195472800006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225457 n + (A225460 n - A216104 (n + 1))

end

end A216105.P4465716195472800006

/-! ## A216105.P11117456491640897687

`A290372(n)+A290375(n)-A216104(n+1)`
-/

namespace A216105.P11117456491640897687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290372 n + (A290375 n - A216104 (n + 1))

end

end A216105.P11117456491640897687

/-! ## A216105.P17816950394682590531

`A290373(n)+A290374(n)-A216104(n+1)`
-/

namespace A216105.P17816950394682590531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290373 n + (A290374 n - A216104 (n + 1))

end

end A216105.P17816950394682590531

/-!
# A216106: The Wiener index of the tetrameric 1,3-adamantane TA(n) (see the Fath-Tabar et al. reference).

The programs for A216106, the canonical program `A216106.P7675420044983979802` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216106 has offset 1).

The definition of A216106 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216106.P8939837451873794402

`ogf((96+268x-64x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A216106.P8939837451873794402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [96, 268, -64] [1, -4, 6, -4, 1] n

end

end A216106.P8939837451873794402

namespace A216106

/-- `ogf((96+268x-64x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P8939837451873794402.Spec : Prop :=
  ∀ n, P8939837451873794402.a n = A216106 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8939837451873794402.correct : P8939837451873794402.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216106, Nat.add_sub_cancel, A216106.P8939837451873794402.a, A216106.P7675420044983979802.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A216106

/-! ## A216106.P7675420044983979802

`50*(n+1)^3+80*(n+1)²-34*(n+1)`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216106

/-- `50*(n+1)^3+80*(n+1)²-34*(n+1)` -/
def P7675420044983979802.Spec : Prop :=
  ∀ n, P7675420044983979802.a n = A216106 (n + 1)

theorem P7675420044983979802.correct : P7675420044983979802.Spec := by
  intro n
  simp only [A216106, Nat.add_sub_cancel]

end A216106

/-!
# A216107: The hyper-Wiener index of the tetrameric 1,3-adamantane TA(n) (see the Fath-Tabar et al. reference).

The programs for A216107, the canonical program `A216107.P7537143779098873090` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216107 has offset 1).

The definition of A216107 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216107.P7537143779098873090

`ogf((168+880x-284x^2+136x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216107

/-- `ogf((168+880x-284x^2+136x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P7537143779098873090.Spec : Prop :=
  ∀ n, P7537143779098873090.a n = A216107 (n + 1)

theorem P7537143779098873090.correct : P7537143779098873090.Spec := by
  intro n
  simp only [A216107, Nat.add_sub_cancel]

end A216107

/-! ## A216107.P10036006384444418253

`(75*(n+1)^4+210*(n+1)^3+229*(n+1)²-178*(n+1))/2`
-/

namespace A216107.P10036006384444418253
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((75 * (n + 1) ^ 4 + 210 * (n + 1) ^ 3 + 229 * (n + 1) ^ 2 : ℤ) - (178 * (n + 1) : ℤ) : ℚ) / 2

end

end A216107.P10036006384444418253

namespace A216107

/-- `(75*(n+1)^4+210*(n+1)^3+229*(n+1)²-178*(n+1))/2` -/
def P10036006384444418253.Spec : Prop :=
  ∀ n, P10036006384444418253.a n = (A216107 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10036006384444418253.correct : P10036006384444418253.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216107, Nat.add_sub_cancel, A216107.P10036006384444418253.a, A216107.P7537143779098873090.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A216107

/-!
# A216108: The Wiener index of the ortho-polyphenyl chain with n hexagons (see the Dou et al. and the Deng references).

The programs for A216108, the canonical program `A216108.P7944404653769243130` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216108 has offset 1).

The definition of A216108 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216108.P1024224760673718609

`ogf((27+90x-45x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A216108.P1024224760673718609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [27, 90, -45] [1, -4, 6, -4, 1] n

end

end A216108.P1024224760673718609

namespace A216108

/-- `ogf((27+90x-45x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P1024224760673718609.Spec : Prop :=
  ∀ n, P1024224760673718609.a n = A216108 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1024224760673718609.correct : P1024224760673718609.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216108, Nat.add_sub_cancel, A216108.P1024224760673718609.a, A216108.P7944404653769243130.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A216108

/-! ## A216108.P7944404653769243130

`12*(n+1)^3+36*(n+1)²-21*(n+1)`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216108

/-- `12*(n+1)^3+36*(n+1)²-21*(n+1)` -/
def P7944404653769243130.Spec : Prop :=
  ∀ n, P7944404653769243130.a n = A216108 (n + 1)

theorem P7944404653769243130.correct : P7944404653769243130.Spec := by
  intro n
  simp only [A216108, Nat.add_sub_cancel]

end A216108

/-! ## A216108.P11193611710537274149

`∑[27+12*n]*xor(1, 2*n)`
-/

namespace A216108.P11193611710537274149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  27 + 12 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * Nat.xor 1 (2 * n)

end

end A216108.P11193611710537274149

namespace A216108

/-- `∑[27+12*n]*xor(1, 2*n)` -/
def P11193611710537274149.Spec : Prop :=
  ∀ n, (P11193611710537274149.a n : ℤ) = A216108 (n + 1)

end A216108

/-! ## A216108.P10722112115388592682

`((2*n+5)²-16)*(record[xor(3, n)]-n)`
-/

namespace A216108.P10722112115388592682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((2 * n + 5) ^ 2 : ℤ) - 16) * ((f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - (n : ℤ))

end

end A216108.P10722112115388592682

namespace A216108

/-- `((2*n+5)²-16)*(record[xor(3, n)]-n)` -/
def P10722112115388592682.Spec : Prop :=
  ∀ n, P10722112115388592682.a n = A216108 (n + 1)

end A216108

/-! ## A216108.P11311469183607323483

`3*(n+1)*A145923(n)`
-/

namespace A216108.P11311469183607323483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((n + 1 : ℤ) * A145923 n)

end

end A216108.P11311469183607323483

namespace A216108

/-- `3*(n+1)*A145923(n)` -/
def P11311469183607323483.Spec : Prop :=
  ∀ n, P11311469183607323483.a n = A216108 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11311469183607323483.correct : P11311469183607323483.Spec := by
  intro n
  simp only [A216108, Nat.add_sub_cancel, A216108.P11311469183607323483.a, A216108.P7944404653769243130.a, A145923, A145923.P7531917158050139915.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216108

/-! ## A216108.P3008908424163462201

`A008486(n+1)*A145923(n)`
-/

namespace A216108.P3008908424163462201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (n + 1) * A145923 n

end

end A216108.P3008908424163462201

namespace A216108

/-- `A008486(n+1)*A145923(n)` -/
def P3008908424163462201.Spec : Prop :=
  ∀ n, P3008908424163462201.a n = A216108 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3008908424163462201.correct : P3008908424163462201.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216108] [A216108.P3008908424163462201.a, A216108.P7944404653769243130.a] [A008486, A008486.P11623131867527198563.a, A145923, A145923.P7531917158050139915.a]

end A216108

/-! ## A216108.P6373103144775243345

`(A059993(n+1)+n)*(6*n+3)`
-/

namespace A216108.P6373103144775243345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A059993 (n + 1) + (n : ℤ)) * (6 * n + 3 : ℤ)

end

end A216108.P6373103144775243345

namespace A216108

/-- `(A059993(n+1)+n)*(6*n+3)` -/
def P6373103144775243345.Spec : Prop :=
  ∀ n, P6373103144775243345.a n = A216108 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6373103144775243345.correct : P6373103144775243345.Spec := by
  intro n
  simp only [A216108, Nat.add_sub_cancel, A216108.P6373103144775243345.a, A216108.P7944404653769243130.a, A059993, A059993.P2562257220738069371.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216108

/-! ## A216108.P3544381768875315254

`(2*n+1)*3*(n+1)*A020742(n+1)`
-/

namespace A216108.P3544381768875315254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) * (3 * (n + 1)) : ℤ) * A020742 (n + 1)

end

end A216108.P3544381768875315254

namespace A216108

/-- `(2*n+1)*3*(n+1)*A020742(n+1)` -/
def P3544381768875315254.Spec : Prop :=
  ∀ n, P3544381768875315254.a n = A216108 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3544381768875315254.correct : P3544381768875315254.Spec := by
  intro n
  simp only [A216108, Nat.add_sub_cancel, A216108.P3544381768875315254.a, A216108.P7944404653769243130.a, A020742, A020742.P7099883194858047647.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216108

/-! ## A216108.P16005007080500690320

`(2*n+1)*∑[A017557(n+2)]`
-/

namespace A216108.P16005007080500690320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017557 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A216108.P16005007080500690320

namespace A216108

/-- `(2*n+1)*∑[A017557(n+2)]` -/
def P16005007080500690320.Spec : Prop :=
  ∀ n, P16005007080500690320.a n = A216108 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16005007080500690320.correct : P16005007080500690320.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216108] [A216108.P16005007080500690320.f1, A216108.P16005007080500690320.a, A216108.P7944404653769243130.a] [A017557, A017557.P7719209615978230604.a]

end A216108

/-! ## A216108.P3618311227345913660

`(2*n+1)*∑[A316320(n+3)]`
-/

namespace A216108.P3618311227345913660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316320 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A216108.P3618311227345913660

namespace A216108

/-- `(2*n+1)*∑[A316320(n+3)]` -/
def P3618311227345913660.Spec : Prop :=
  ∀ n, P3618311227345913660.a n = A216108 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3618311227345913660.correct : P3618311227345913660.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216108] [A216108.P3618311227345913660.f1, A216108.P3618311227345913660.a, A216108.P7944404653769243130.a] [A316320, A316320.P10287880958844604666.a]

end A216108

/-! ## A216108.P1750885749293392555

`A000217(2*n+1)*A016945(n+4)`
-/

namespace A216108.P1750885749293392555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (2 * n + 1) * A016945 (n + 4)

end

end A216108.P1750885749293392555

namespace A216108

/-- `A000217(2*n+1)*A016945(n+4)` -/
def P1750885749293392555.Spec : Prop :=
  ∀ n, P1750885749293392555.a n = A216108 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1750885749293392555.correct : P1750885749293392555.Spec := by
  intro n
  simp only [A216108, Nat.add_sub_cancel, A216108.P1750885749293392555.a, A216108.P7944404653769243130.a, A000217, A000217.P10269402890581615239.a, A016945, A016945.P12463160785118576711.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A216108

/-! ## A216108.P8742854470585238765

`9*A006503(1+2*n)`
-/

namespace A216108.P8742854470585238765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A006503 (1 + 2 * n)

end

end A216108.P8742854470585238765

namespace A216108

/-- `9*A006503(1+2*n)` -/
def P8742854470585238765.Spec : Prop :=
  ∀ n, P8742854470585238765.a n = A216108 (n + 1)

end A216108

/-! ## A216108.P14547708740687066303

`(A155212(2*n+1)+2)*(6*n+3)`
-/

namespace A216108.P14547708740687066303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A155212 (2 * n + 1) + 2) * (6 * n + 3 : ℤ)

end

end A216108.P14547708740687066303

namespace A216108

/-- `(A155212(2*n+1)+2)*(6*n+3)` -/
def P14547708740687066303.Spec : Prop :=
  ∀ n, P14547708740687066303.a n = A216108 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14547708740687066303.correct : P14547708740687066303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216108] [A216108.P14547708740687066303.a, A216108.P7944404653769243130.a] [A155212, A155212.P18289356943293586603.a]

end A216108

/-! ## A216108.P10831741392286699931

`(4*n+3-n)*A028566(2*n+1)`
-/

namespace A216108.P10831741392286699931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((4 * n + 3 : ℤ) - (n : ℤ)) * A028566 (2 * n + 1)

end

end A216108.P10831741392286699931

namespace A216108

/-- `(4*n+3-n)*A028566(2*n+1)` -/
def P10831741392286699931.Spec : Prop :=
  ∀ n, P10831741392286699931.a n = A216108 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10831741392286699931.correct : P10831741392286699931.Spec := by
  intro n
  simp only [A216108, Nat.add_sub_cancel, A216108.P10831741392286699931.a, A216108.P7944404653769243130.a, A028566, A028566.P16217811333001459457.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216108

/-! ## A216108.P6016583244389866734

`(A167614(2*n+1)+6*n+3)*(6*n+3)`
-/

namespace A216108.P6016583244389866734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A167614 (2 * n + 1) + (6 * n + 3 : ℤ)) * (6 * n + 3 : ℤ)

end

end A216108.P6016583244389866734

namespace A216108

/-- `(A167614(2*n+1)+6*n+3)*(6*n+3)` -/
def P6016583244389866734.Spec : Prop :=
  ∀ n, P6016583244389866734.a n = A216108 (n + 1)

end A216108

/-! ## A216108.P7672437909327137320

`(A028557(2*n+1)+6*n+3)*A008585(n+1)`
-/

namespace A216108.P7672437909327137320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A028557 (2 * n + 1) + (6 * n + 3 : ℤ)) * A008585 (n + 1)

end

end A216108.P7672437909327137320

namespace A216108

/-- `(A028557(2*n+1)+6*n+3)*A008585(n+1)` -/
def P7672437909327137320.Spec : Prop :=
  ∀ n, P7672437909327137320.a n = A216108 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7672437909327137320.correct : P7672437909327137320.Spec := by
  intro n
  simp only [A216108, Nat.add_sub_cancel, A216108.P7672437909327137320.a, A216108.P7944404653769243130.a, A008585, A008585.P13732812384316341435.a, A028557, A028557.P14629390258788046737.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216108

/-! ## A216108.P3663164367066024314

`A005408(n)*A151542(A005408(n)+1)`
-/

namespace A216108.P3663164367066024314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n * A151542 (A005408 n + 1).toNat

end

end A216108.P3663164367066024314

namespace A216108

/-- `A005408(n)*A151542(A005408(n)+1)` -/
def P3663164367066024314.Spec : Prop :=
  ∀ n, P3663164367066024314.a n = A216108 (n + 1)

end A216108

/-!
# A216109: The hyper-Wiener index of the ortho-polyphenyl chain with n hexagons (see the Dou et al. and the Deng references).

The programs for A216109, the canonical program `A216109.P4770101594163653047` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216109 has offset 0).

The definition of A216109 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216109.P4770101594163653047

`ogf((42+267x-264x^2+99x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216109

/-- `ogf((42+267x-264x^2+99x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P4770101594163653047.Spec : Prop :=
  ∀ n, P4770101594163653047.a n = A216109 n

theorem P4770101594163653047.correct : P4770101594163653047.Spec := by
  intro n
  simp only [A216109]

end A216109

/-! ## A216109.P7544569183048454133

`3*(n+1)*(4*n^3+32*n²+95*n+28)/2`
-/

namespace A216109.P7544569183048454133
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * (n + 1) * (4 * n ^ 3 + 32 * n ^ 2 + 95 * n + 28) : ℚ) / 2

end

end A216109.P7544569183048454133

namespace A216109

/-- `3*(n+1)*(4*n^3+32*n²+95*n+28)/2` -/
def P7544569183048454133.Spec : Prop :=
  ∀ n, P7544569183048454133.a n = (A216109 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7544569183048454133.correct : P7544569183048454133.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216109, Nat.add_sub_cancel, A216109.P7544569183048454133.a, A216109.P4770101594163653047.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A216109

/-!
# A216110: The Wiener index of the meta-polyphenyl chain with n hexagons (see the Dou et al. and the Deng references).

The programs for A216110, the canonical program `A216110.P1989251743280919882` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216110 has offset 1).

The definition of A216110 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216110.P1989251743280919882

`ogf((27+90x-9x^2)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216110

/-- `ogf((27+90x-9x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P1989251743280919882.Spec : Prop :=
  ∀ n, P1989251743280919882.a n = A216110 (n + 1)

theorem P1989251743280919882.correct : P1989251743280919882.Spec := by
  intro n
  simp only [A216110, Nat.add_sub_cancel]

end A216110

/-! ## A216110.P418463700043355387

`9*(n+1)*(2*(n+1)*(n+2)-1)`
-/

namespace A216110.P418463700043355387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 * (n + 1) : ℤ) * ((2 * (n + 1) * (n + 2) : ℤ) - 1)

end

end A216110.P418463700043355387

namespace A216110

/-- `9*(n+1)*(2*(n+1)*(n+2)-1)` -/
def P418463700043355387.Spec : Prop :=
  ∀ n, P418463700043355387.a n = A216110 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P418463700043355387.correct : P418463700043355387.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216110, Nat.add_sub_cancel, A216110.P418463700043355387.a, A216110.P1989251743280919882.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216110

/-! ## A216110.P6499654888858704970

`A224454(n+1)+A163758(n)`
-/

namespace A216110.P6499654888858704970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224454 (n + 1) + A163758 n

end

end A216110.P6499654888858704970

namespace A216110

/-- `A224454(n+1)+A163758(n)` -/
def P6499654888858704970.Spec : Prop :=
  ∀ n, P6499654888858704970.a n = A216110 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6499654888858704970.correct : P6499654888858704970.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216110] [A216110.P6499654888858704970.a, A216110.P1989251743280919882.a] [A163758, A163758.P16330388119460632135.a, A224454, A224454.P15166075221710493676.a]

end A216110

/-! ## A216110.P15489890601372282172

`A253707(n+1)+A207449(n+1)`
-/

namespace A216110.P15489890601372282172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253707 (n + 1) + A207449 (n + 1)

end

end A216110.P15489890601372282172

namespace A216110

/-- `A253707(n+1)+A207449(n+1)` -/
def P15489890601372282172.Spec : Prop :=
  ∀ n, P15489890601372282172.a n = A216110 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15489890601372282172.correct : P15489890601372282172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216110] [A216110.P15489890601372282172.a, A216110.P1989251743280919882.a] [A207449, A207449.P658974316993984427.a, A253707, A253707.P12961067894391411365.a]

end A216110

/-! ## A216110.P738713380341967945

`Δ[(3*n*(n+2)+n-1)*A045943(n)]`
-/

namespace A216110.P738713380341967945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((3 * (n * (n + 2)) : ℤ) + ((n : ℤ) - 1)) * A045943 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A216110.P738713380341967945

namespace A216110

/-- `Δ[(3*n*(n+2)+n-1)*A045943(n)]` -/
def P738713380341967945.Spec : Prop :=
  ∀ n, P738713380341967945.a n = A216110 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P738713380341967945.correct : P738713380341967945.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216110] [A216110.P738713380341967945.f1, A216110.P738713380341967945.a, A216110.P1989251743280919882.a] [A045943, A045943.P17051650107671239344.a]

end A216110

/-! ## A216110.P16362686648688138154

`∑[3*A059993(A016777(n))]`
-/

namespace A216110.P16362686648688138154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A059993 (A016777 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216110.P16362686648688138154

namespace A216110

/-- `∑[3*A059993(A016777(n))]` -/
def P16362686648688138154.Spec : Prop :=
  ∀ n, P16362686648688138154.a n = A216110 (n + 1)

end A216110

/-! ## A216110.P13168040627744487512

`∑[A049598(A016789(n))-9]`
-/

namespace A216110.P13168040627744487512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049598 (A016789 n).toNat - 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216110.P13168040627744487512

namespace A216110

/-- `∑[A049598(A016789(n))-9]` -/
def P13168040627744487512.Spec : Prop :=
  ∀ n, P13168040627744487512.a n = A216110 (n + 1)

end A216110

/-! ## A216110.P2473019389611628904

`∑[A032528(A016969(n))-10]`
-/

namespace A216110.P2473019389611628904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032528 (A016969 n).toNat - 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216110.P2473019389611628904

namespace A216110

/-- `∑[A032528(A016969(n))-10]` -/
def P2473019389611628904.Spec : Prop :=
  ∀ n, P2473019389611628904.a n = A216110 (n + 1)

end A216110

/-! ## A216110.P3602685557688517674

`A152994((n+1)*(n+2))/(n+2)`
-/

namespace A216110.P3602685557688517674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152994 ((n + 1) * (n + 2)) : ℚ) / (n + 2 : ℚ)

end

end A216110.P3602685557688517674

namespace A216110

/-- `A152994((n+1)*(n+2))/(n+2)` -/
def P3602685557688517674.Spec : Prop :=
  ∀ n, P3602685557688517674.a n = (A216110 (n + 1) : ℚ)

end A216110

/-! ## A216110.P14263720716796024661

`A139271(A045943(n+1))/(n+2)`
-/

namespace A216110.P14263720716796024661
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139271 (A045943 (n + 1)).toNat : ℚ) / (n + 2 : ℚ)

end

end A216110.P14263720716796024661

namespace A216110

/-- `A139271(A045943(n+1))/(n+2)` -/
def P14263720716796024661.Spec : Prop :=
  ∀ n, P14263720716796024661.a n = (A216110 (n + 1) : ℚ)

end A216110

/-!
# A216111: The hyper-Wiener index of the meta-polyphenyl chain with n hexagons (see the Dou et al. and the Deng references).

The programs for A216111, the canonical program `A216111.P1694549062386838807` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216111 has offset 1).

The definition of A216111 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216111.P1694549062386838807

`ogf((42+267x-12x^2+27x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216111

/-- `ogf((42+267x-12x^2+27x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P1694549062386838807.Spec : Prop :=
  ∀ n, P1694549062386838807.a n = A216111 (n + 1)

theorem P1694549062386838807.correct : P1694549062386838807.Spec := by
  intro n
  simp only [A216111, Nat.add_sub_cancel]

end A216111

/-! ## A216111.P11007944334480008267

`3*(n+1)*((n+1)*(9*(n+1)*(n+3)+14)-13)/2`
-/

namespace A216111.P11007944334480008267
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * (n + 1) : ℤ) * (((n + 1) * (9 * (n + 1) * (n + 3) + 14) : ℤ) - 13) : ℚ) / 2

end

end A216111.P11007944334480008267

namespace A216111

/-- `3*(n+1)*((n+1)*(9*(n+1)*(n+3)+14)-13)/2` -/
def P11007944334480008267.Spec : Prop :=
  ∀ n, P11007944334480008267.a n = (A216111 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11007944334480008267.correct : P11007944334480008267.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216111, Nat.add_sub_cancel, A216111.P11007944334480008267.a, A216111.P1694549062386838807.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A216111

/-! ## A216111.P6709221774979641650

`A000338(A000326(n+2))+A000332(3*(n+1))`
-/

namespace A216111.P6709221774979641650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000338 (A000326 (n + 2)).toNat + A000332 (3 * (n + 1))

end

end A216111.P6709221774979641650

namespace A216111

/-- `A000338(A000326(n+2))+A000332(3*(n+1))` -/
def P6709221774979641650.Spec : Prop :=
  ∀ n, P6709221774979641650.a n = A216111 (n + 1)

end A216111

/-!
# A216112: The Wiener index of the para-polyphenyl chain with n hexagons (see the Dou et al. and the Deng references).

The programs for A216112, the canonical program `A216112.P2967297440361560891` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216112 has offset 1).

The definition of A216112 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216112.P15128848291930565820

`ogf((27+90x+27x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A216112.P15128848291930565820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [27, 90, 27] [1, -4, 6, -4, 1] n

end

end A216112.P15128848291930565820

namespace A216112

/-- `ogf((27+90x+27x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P15128848291930565820.Spec : Prop :=
  ∀ n, P15128848291930565820.a n = A216112 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15128848291930565820.correct : P15128848291930565820.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216112, Nat.add_sub_cancel, A216112.P15128848291930565820.a, A216112.P2967297440361560891.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A216112

/-! ## A216112.P2967297440361560891

`24*(n+1)^3+3*(n+1)`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216112

/-- `24*(n+1)^3+3*(n+1)` -/
def P2967297440361560891.Spec : Prop :=
  ∀ n, (P2967297440361560891.a n : ℤ) = A216112 (n + 1)

theorem P2967297440361560891.correct : P2967297440361560891.Spec := by
  intro n
  simp only [A216112, Nat.add_sub_cancel]

end A216112

/-! ## A216112.P849627362544510319

`9*Δ[C(Δ[n²]², 2)/12]`
-/

namespace A216112.P849627362544510319
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (((f2 (n + 1) : ℤ) - (f2 n : ℤ)) ^ 2).toNat 2 : ℚ) / 12

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  9 * (f1 (n + 1) - f1 n)

end

end A216112.P849627362544510319

namespace A216112

/-- `9*Δ[C(Δ[n²]², 2)/12]` -/
def P849627362544510319.Spec : Prop :=
  ∀ n, P849627362544510319.a n = (A216112 (n + 1) : ℚ)

end A216112

/-! ## A216112.P6895528972802819841

`(n+1)*or(3, 24*(n+1)²)`
-/

namespace A216112.P6895528972802819841
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.lor 3 (24 * (n + 1) ^ 2)

end

end A216112.P6895528972802819841

namespace A216112

/-- `(n+1)*or(3, 24*(n+1)²)` -/
def P6895528972802819841.Spec : Prop :=
  ∀ n, (P6895528972802819841.a n : ℤ) = A216112 (n + 1)

end A216112

/-! ## A216112.P5235867755631183676

`(n+1)*xor(3, 24*(n+1)²)`
-/

namespace A216112.P5235867755631183676
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.xor 3 (24 * (n + 1) ^ 2)

end

end A216112.P5235867755631183676

namespace A216112

/-- `(n+1)*xor(3, 24*(n+1)²)` -/
def P5235867755631183676.Spec : Prop :=
  ∀ n, (P5235867755631183676.a n : ℤ) = A216112 (n + 1)

end A216112

/-! ## A216112.P5346447173630056931

`Δ[3*A339483(n)]`
-/

namespace A216112.P5346447173630056931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A339483 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A216112.P5346447173630056931

namespace A216112

/-- `Δ[3*A339483(n)]` -/
def P5346447173630056931.Spec : Prop :=
  ∀ n, P5346447173630056931.a n = A216112 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5346447173630056931.correct : P5346447173630056931.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216112] [A216112.P5346447173630056931.f1, A216112.P5346447173630056931.a, A216112.P2967297440361560891.a] [A339483, A339483.P797388226000704005.a]

end A216112

/-! ## A216112.P593520980327884733

`(n+1)*(A158547(n+1)+2)`
-/

namespace A216112.P593520980327884733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A158547 (n + 1) + 2)

end

end A216112.P593520980327884733

namespace A216112

/-- `(n+1)*(A158547(n+1)+2)` -/
def P593520980327884733.Spec : Prop :=
  ∀ n, P593520980327884733.a n = A216112 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P593520980327884733.correct : P593520980327884733.Spec := by
  intro n
  simp only [A216112, Nat.add_sub_cancel, A216112.P593520980327884733.a, A216112.P2967297440361560891.a, A158547, A158547.P1924341594523569015.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216112

/-! ## A216112.P2477460167201978569

`3*(A016743(n+1)+n+1)`
-/

namespace A216112.P2477460167201978569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A016743 (n + 1) + (n + 1 : ℤ))

end

end A216112.P2477460167201978569

namespace A216112

/-- `3*(A016743(n+1)+n+1)` -/
def P2477460167201978569.Spec : Prop :=
  ∀ n, P2477460167201978569.a n = A216112 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2477460167201978569.correct : P2477460167201978569.Spec := by
  intro n
  simp only [A216112, Nat.add_sub_cancel, A216112.P2477460167201978569.a, A216112.P2967297440361560891.a, A016743, A016743.P7621108068918767533.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216112

/-! ## A216112.P7742291507355268221

`(n+1)*(A158544(n+1)+4)`
-/

namespace A216112.P7742291507355268221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A158544 (n + 1) + 4)

end

end A216112.P7742291507355268221

namespace A216112

/-- `(n+1)*(A158544(n+1)+4)` -/
def P7742291507355268221.Spec : Prop :=
  ∀ n, P7742291507355268221.a n = A216112 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7742291507355268221.correct : P7742291507355268221.Spec := by
  intro n
  simp only [A216112, Nat.add_sub_cancel, A216112.P7742291507355268221.a, A216112.P2967297440361560891.a, A158544, A158544.P3199639721512580159.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216112

/-! ## A216112.P13241279194051348164

`3*(n+1)*A081585(n+1)`
-/

namespace A216112.P13241279194051348164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((n + 1 : ℤ) * A081585 (n + 1))

end

end A216112.P13241279194051348164

namespace A216112

/-- `3*(n+1)*A081585(n+1)` -/
def P13241279194051348164.Spec : Prop :=
  ∀ n, P13241279194051348164.a n = A216112 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13241279194051348164.correct : P13241279194051348164.Spec := by
  intro n
  simp only [A216112, Nat.add_sub_cancel, A216112.P13241279194051348164.a, A216112.P2967297440361560891.a, A081585, A081585.P16109978161650450954.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216112

/-! ## A216112.P14017939809680029242

`3*A118465(n+1)`
-/

namespace A216112.P14017939809680029242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A118465 (n + 1)

end

end A216112.P14017939809680029242

namespace A216112

/-- `3*A118465(n+1)` -/
def P14017939809680029242.Spec : Prop :=
  ∀ n, P14017939809680029242.a n = A216112 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14017939809680029242.correct : P14017939809680029242.Spec := by
  intro n
  simp only [A216112, Nat.add_sub_cancel, A216112.P14017939809680029242.a, A216112.P2967297440361560891.a, A118465, A118465.P10404194839924419518.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216112

/-! ## A216112.P17894964759063227303

`9*A143166(n+1)`
-/

namespace A216112.P17894964759063227303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A143166 (n + 1)

end

end A216112.P17894964759063227303

namespace A216112

/-- `9*A143166(n+1)` -/
def P17894964759063227303.Spec : Prop :=
  ∀ n, P17894964759063227303.a n = A216112 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17894964759063227303.correct : P17894964759063227303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216112] [A216112.P17894964759063227303.a, A216112.P2967297440361560891.a] [A143166, A143166.P18077000197895037110.a]

end A216112

/-! ## A216112.P12424711223314502583

`Δ[Δ[n²]*A220443(n)]`
-/

namespace A216112.P12424711223314502583
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) * A220443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A216112.P12424711223314502583

namespace A216112

/-- `Δ[Δ[n²]*A220443(n)]` -/
def P12424711223314502583.Spec : Prop :=
  ∀ n, P12424711223314502583.a n = A216112 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12424711223314502583.correct : P12424711223314502583.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216112] [A216112.P12424711223314502583.f2, A216112.P12424711223314502583.f1, A216112.P12424711223314502583.a, A216112.P2967297440361560891.a] [A220443, A220443.P13166015038943470805.a]

end A216112

/-! ## A216112.P9050446831130232918

`3*(A255877(n+2)-n)`
-/

namespace A216112.P9050446831130232918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A255877 (n + 2) - (n : ℤ))

end

end A216112.P9050446831130232918

namespace A216112

/-- `3*(A255877(n+2)-n)` -/
def P9050446831130232918.Spec : Prop :=
  ∀ n, P9050446831130232918.a n = A216112 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9050446831130232918.correct : P9050446831130232918.Spec := by
  intro n
  simp only [A216112, Nat.add_sub_cancel, A216112.P9050446831130232918.a, A216112.P2967297440361560891.a, A255877, A255877.P4619512482949105729.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216112

/-! ## A216112.P7590096415234993962

`(n+1)*(A010014(n+1)+1)`
-/

namespace A216112.P7590096415234993962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A010014 (n + 1) + 1)

end

end A216112.P7590096415234993962

namespace A216112

/-- `(n+1)*(A010014(n+1)+1)` -/
def P7590096415234993962.Spec : Prop :=
  ∀ n, P7590096415234993962.a n = A216112 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7590096415234993962.correct : P7590096415234993962.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216112] [A216112.P7590096415234993962.a, A216112.P2967297440361560891.a] [A010014, A010014.P9318243435609865965.a, A005899, A005899.P4162979677913820766.a, A195322, A195322.P14642345599838426870.a]

end A216112

/-! ## A216112.P7733466552967505694

`(n+1)*(A195824(n+1)+3)`
-/

namespace A216112.P7733466552967505694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A195824 (n + 1) + 3)

end

end A216112.P7733466552967505694

namespace A216112

/-- `(n+1)*(A195824(n+1)+3)` -/
def P7733466552967505694.Spec : Prop :=
  ∀ n, P7733466552967505694.a n = A216112 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7733466552967505694.correct : P7733466552967505694.Spec := by
  intro n
  simp only [A216112, Nat.add_sub_cancel, A216112.P7733466552967505694.a, A216112.P2967297440361560891.a, A195824, A195824.P11133924317718936141.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216112

/-! ## A216112.P11913595276015853791

`Δ[A016945(n)*A059270(n)]`
-/

namespace A216112.P11913595276015853791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016945 n * A059270 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A216112.P11913595276015853791

namespace A216112

/-- `Δ[A016945(n)*A059270(n)]` -/
def P11913595276015853791.Spec : Prop :=
  ∀ n, P11913595276015853791.a n = A216112 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11913595276015853791.correct : P11913595276015853791.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216112] [A216112.P11913595276015853791.f1, A216112.P11913595276015853791.a, A216112.P2967297440361560891.a] [A016945, A016945.P12463160785118576711.a, A059270, A059270.P10030755250085824300.a]

end A216112

/-! ## A216112.P2742315795600765040

`A008585(n+1)*A081585(n+1)`
-/

namespace A216112.P2742315795600765040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 (n + 1) * A081585 (n + 1)

end

end A216112.P2742315795600765040

namespace A216112

/-- `A008585(n+1)*A081585(n+1)` -/
def P2742315795600765040.Spec : Prop :=
  ∀ n, P2742315795600765040.a n = A216112 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2742315795600765040.correct : P2742315795600765040.Spec := by
  intro n
  simp only [A216112, Nat.add_sub_cancel, A216112.P2742315795600765040.a, A216112.P2967297440361560891.a, A008585, A008585.P13732812384316341435.a, A081585, A081585.P16109978161650450954.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216112

/-! ## A216112.P864544940860187702

`(A244630(n+1)-A136016(n+1))*A008585(n+1)`
-/

namespace A216112.P864544940860187702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A244630 (n + 1) - A136016 (n + 1)) * A008585 (n + 1)

end

end A216112.P864544940860187702

namespace A216112

/-- `(A244630(n+1)-A136016(n+1))*A008585(n+1)` -/
def P864544940860187702.Spec : Prop :=
  ∀ n, P864544940860187702.a n = A216112 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P864544940860187702.correct : P864544940860187702.Spec := by
  intro n
  simp only [A216112, Nat.add_sub_cancel, A216112.P864544940860187702.a, A216112.P2967297440361560891.a, A008585, A008585.P13732812384316341435.a, A136016, A136016.P11569950937608206989.a, A244630, A244630.P17246717711598176874.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216112

/-! ## A216112.P10099231359836800942

`(n+1)*A097803(2*(n+1))`
-/

namespace A216112.P10099231359836800942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A097803 (2 * (n + 1))

end

end A216112.P10099231359836800942

namespace A216112

/-- `(n+1)*A097803(2*(n+1))` -/
def P10099231359836800942.Spec : Prop :=
  ∀ n, P10099231359836800942.a n = A216112 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10099231359836800942.correct : P10099231359836800942.Spec := by
  intro n
  simp only [A216112, Nat.add_sub_cancel, A216112.P10099231359836800942.a, A216112.P2967297440361560891.a, A097803, A097803.P14601754456533614847.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216112

/-!
# A216113: The hyper-Wiener index of the meta-polyphenyl chain with n hexagons (see the Dou et al. and the Deng references).

The programs for A216113, the canonical program `A216113.P13165076602776171078` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216113 has offset 1).

The definition of A216113 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216113.P13165076602776171078

`ogf((42+267x+276x^2-9x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216113

/-- `ogf((42+267x+276x^2-9x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P13165076602776171078.Spec : Prop :=
  ∀ n, P13165076602776171078.a n = A216113 (n + 1)

theorem P13165076602776171078.correct : P13165076602776171078.Spec := by
  intro n
  simp only [A216113, Nat.add_sub_cancel]

end A216113

/-! ## A216113.P13605779067305026473

`3*(n+1)*(16*(n+1)^3+8*(n+1)²-5*(n+1)+9)/2`
-/

namespace A216113.P13605779067305026473
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * (n + 1) : ℤ) * ((16 * (n + 1) ^ 3 + 8 * (n + 1) ^ 2 : ℤ) - (5 * (n + 1) : ℤ) + 9) : ℚ) / 2

end

end A216113.P13605779067305026473

namespace A216113

/-- `3*(n+1)*(16*(n+1)^3+8*(n+1)²-5*(n+1)+9)/2` -/
def P13605779067305026473.Spec : Prop :=
  ∀ n, P13605779067305026473.a n = (A216113 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13605779067305026473.correct : P13605779067305026473.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216113, Nat.add_sub_cancel, A216113.P13605779067305026473.a, A216113.P13165076602776171078.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A216113

/-!
# A216114: The Wiener index of a link of n fullerenes C_{20} (see the Ghorbani and Hosseinzadeh reference).

The programs for A216114, the canonical program `A216114.P13249325965262882362` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216114 has offset 1).

The definition of A216114 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216114.P13249325965262882362

`100*(n+1)*(2*(n+1)²+6*(n+1)-3)`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216114

/-- `100*(n+1)*(2*(n+1)²+6*(n+1)-3)` -/
def P13249325965262882362.Spec : Prop :=
  ∀ n, P13249325965262882362.a n = A216114 (n + 1)

theorem P13249325965262882362.correct : P13249325965262882362.Spec := by
  intro n
  simp only [A216114, Nat.add_sub_cancel]

end A216114

/-!
# A216115: The hyper-Wiener index of a link of n fullerenes C_{20} (see the Ghorbani and Hosseinzadeh reference).

The programs for A216115, the canonical program `A216115.P14208328309592154764` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216115 has offset 1).

The definition of A216115 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216115.P14208328309592154764

`10*(n+1)*((n+1)*(5*(n+1)*(3*(n+1)+14)+134)-117)`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216115

/-- `10*(n+1)*((n+1)*(5*(n+1)*(3*(n+1)+14)+134)-117)` -/
def P14208328309592154764.Spec : Prop :=
  ∀ n, P14208328309592154764.a n = A216115 (n + 1)

theorem P14208328309592154764.correct : P14208328309592154764.Spec := by
  intro n
  simp only [A216115, Nat.add_sub_cancel]

end A216115

/-!
# A216116: G.f. satisfies: A(x) = (1 + x*A(x)) * (1 + x^4*A(x)).

The programs for A216116, there is no canonical definition to state claims against.
-/

/-! ## A216116.P12030735828476840473

`A023427(n+1)`
-/

namespace A216116.P12030735828476840473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023427 (n + 1)

end

end A216116.P12030735828476840473

/-! ## A216116.P17477335896351076182

`ratio[A023427(n)]*a(n-1)` with `a(0)=1`
-/

namespace A216116.P17477335896351076182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023427 n

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * a (n - 1)

end

end A216116.P17477335896351076182

/-! ## A216116.P17187381400386043311

`ratio[A023427(n)]*A023427(n)`
-/

namespace A216116.P17187381400386043311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023427 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A023427 n : ℚ)

end

end A216116.P17187381400386043311

/-! ## A216116.P3998011136031883716

`A212363(A052905(n+3))`
-/

namespace A216116.P3998011136031883716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212363 (A052905 (n + 3)).toNat

end

end A216116.P3998011136031883716

/-! ## A216116.P12352718656315293056

`A202845(A025692(n))`
-/

namespace A216116.P12352718656315293056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202845 (A025692 n).toNat

end

end A216116.P12352718656315293056

/-!
# A216118: Triangle read by rows: T(n,k) is the number of stretching pairs in all permutations in S_{n,k} (=set of permutations in S_n with k cycles) (n >= 3; 1 <= k <= n-2).

The programs for A216118, the canonical program `A216118.P11166527456352675968` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216118 has offset 3).

The definition of A216118 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2278 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216118.P11166527456352675968

`A130518(A127739(1+n))*A130534(n)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A216118

/-- `A130518(A127739(1+n))*A130534(n)` -/
def P11166527456352675968.Spec : Prop :=
  ∀ n, P11166527456352675968.a n = A216118 (n + 3)

theorem P11166527456352675968.correct : P11166527456352675968.Spec := by
  intro n
  simp only [A216118, Nat.add_sub_cancel]

end A216118

/-!
# A216119: Number of stretching pairs in all permutations in S_n.

The programs for A216119, there is no canonical definition to state claims against.
-/

/-! ## A216119.P16689132596543365834

`abs(1-n)!*∑[C(n, 3)]`
-/

namespace A216119.P16689132596543365834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial |1 - (n : ℤ)|.toNat * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A216119.P16689132596543365834

/-! ## A216119.P5951217735584821110

`abs(1-n)!*C(n+1, 4)`
-/

namespace A216119.P5951217735584821110
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial |1 - (n : ℤ)|.toNat * Nat.choose (n + 1) 4

end

end A216119.P5951217735584821110

/-! ## A216119.P14779561721249202450

`A317487(n+1)/3`
-/

namespace A216119.P14779561721249202450
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A317487 (n + 1) : ℚ) / 3

end

end A216119.P14779561721249202450

/-! ## A216119.P7440883472825702849

`C(n+1, 4)*A104150(n)`
-/

namespace A216119.P7440883472825702849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) 4 : ℤ) * A104150 n

end

end A216119.P7440883472825702849

/-! ## A216119.P11817984201663989915

`(abs(1-n)!+2*char[2])*A000332(n+1)`
-/

namespace A216119.P11817984201663989915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial |1 - (n : ℤ)|.toNat + 2 * (if ∃ j, f1 j = n then 1 else 0) : ℕ) : ℤ) * A000332 (n + 1)

end

end A216119.P11817984201663989915

/-! ## A216119.P12890832329795575335

`A000142(abs(1-n))*A000332(n+1)`
-/

namespace A216119.P12890832329795575335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 |1 - (n : ℤ)|.toNat * A000332 (n + 1)

end

end A216119.P12890832329795575335

/-! ## A216119.P3584615501201839132

`A000332(n+1)*A132393(A000124(n))`
-/

namespace A216119.P3584615501201839132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (n + 1) * A132393 (A000124 n).toNat

end

end A216119.P3584615501201839132

/-! ## A216119.P4506377773313129804

`A000332(n+1)*A094587(A161680(n))`
-/

namespace A216119.P4506377773313129804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (n + 1) * A094587 (A161680 n).toNat

end

end A216119.P4506377773313129804

/-! ## A216119.P10151436209404142931

`A000332(n+1)*A111146(A238531(n+2))`
-/

namespace A216119.P10151436209404142931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (n + 1) * A111146 (A238531 (n + 2)).toNat

end

end A216119.P10151436209404142931

/-!
# A216124: Primes which are the nearest integer to the geometric mean of the previous prime and the following prime.

The programs for A216124, the canonical program `A216124.P18024191600111702472` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216124 has offset 1).

The definition of A216124 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 453 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216124.P4557592864799752667

`p?[or(1, A073271(n+1))]`
-/

namespace A216124.P4557592864799752667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A073271 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216124.P4557592864799752667

namespace A216124

/-- `p?[or(1, A073271(n+1))]` -/
def P4557592864799752667.Spec : Prop :=
  ∀ n, P4557592864799752667.a n = A216124 (n + 1)

end A216124

/-! ## A216124.P16785517495504662071

`p?[round(sqrt(A090076(n+1)))]`
-/

namespace A216124.P16785517495504662071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A090076 (n + 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216124.P16785517495504662071

namespace A216124

/-- `p?[round(sqrt(A090076(n+1)))]` -/
def P16785517495504662071.Spec : Prop :=
  ∀ n, P16785517495504662071.a n = A216124 (n + 1)

end A216124

/-! ## A216124.P18024191600111702472

`p?[floor(sqrt(A152530(n+1)))+1]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A216124

/-- `p?[floor(sqrt(A152530(n+1)))+1]` -/
def P18024191600111702472.Spec : Prop :=
  ∀ n, P18024191600111702472.a n = A216124 (n + 1)

theorem P18024191600111702472.correct : P18024191600111702472.Spec := by
  intro n
  simp only [A216124, Nat.add_sub_cancel]

end A216124

/-! ## A216124.P3423739019305483036

`p?[or(1, A000040(n+2)-A073272(n+1))]`
-/

namespace A216124.P3423739019305483036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A000040 (n + 2) - A073272 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216124.P3423739019305483036

namespace A216124

/-- `p?[or(1, A000040(n+2)-A073272(n+1))]` -/
def P3423739019305483036.Spec : Prop :=
  ∀ n, P3423739019305483036.a n = A216124 (n + 1)

end A216124

/-! ## A216124.P17920721280900586798

`record[A006530(or(1, A073271(n+1)))]`
-/

namespace A216124.P17920721280900586798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Int.lor 1 (A073271 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216124.P17920721280900586798

namespace A216124

/-- `record[A006530(or(1, A073271(n+1)))]` -/
def P17920721280900586798.Spec : Prop :=
  ∀ n, P17920721280900586798.a n = A216124 (n + 1)

end A216124

/-!
# A216125: a(n) = 5^n mod 1000.

The programs for A216125, the canonical program `A216125.P14756105448010863061` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216125 has offset 0).

The definition of A216125 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(5^n)%1000` (program `A216125.P14756105448010863061`, by `A216125.P14756105448010863061.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A216125.P2014353390438106575

`ogf((1+5x+24x^2+120x^3+600x^4)/(1-x^2))`
-/

namespace A216125.P2014353390438106575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, 24, 120, 600] [1, 0, -1] n

end

end A216125.P2014353390438106575

namespace A216125

/-- `ogf((1+5x+24x^2+120x^3+600x^4)/(1-x^2))` -/
def P2014353390438106575.Spec : Prop :=
  ∀ n, P2014353390438106575.a n = A216125 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2014353390438106575.correct : P2014353390438106575.Spec := by
  sequence_tactic Tactics.keepers_merged [A216125] [A216125.P2014353390438106575.a, A216125.P14756105448010863061.a] []

end A216125

/-! ## A216125.P14756105448010863061

`(5^n)%1000`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216125

/-- `(5^n)%1000` -/
def P14756105448010863061.Spec : Prop :=
  ∀ n, (P14756105448010863061.a n : ℤ) = A216125 n

theorem P14756105448010863061.correct : P14756105448010863061.Spec := by
  intro n
  simp only [A216125]

end A216125

/-!
# A216127: a(n) = 6^n mod 1000.

The programs for A216127, the canonical program `A216127.P12132393127736959698` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216127 has offset 0).

The definition of A216127 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(6^n)%1000` (program `A216127.P12132393127736959698`, by `A216127.P12132393127736959698.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A216127.P12132393127736959698

`(6^n)%1000`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216127

/-- `(6^n)%1000` -/
def P12132393127736959698.Spec : Prop :=
  ∀ n, (P12132393127736959698.a n : ℤ) = A216127 n

theorem P12132393127736959698.correct : P12132393127736959698.Spec := by
  intro n
  simp only [A216127]

end A216127

/-!
# A216129: a(n) = 7^n mod 1000.

The programs for A216129, the canonical program `A216129.P12531464742619376231` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216129 has offset 0).

The definition of A216129 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7^n)%1000` (program `A216129.P12531464742619376231`, by `A216129.P12531464742619376231.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A216129.P12531464742619376231

`(7^n)%1000`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216129

/-- `(7^n)%1000` -/
def P12531464742619376231.Spec : Prop :=
  ∀ n, (P12531464742619376231.a n : ℤ) = A216129 n

theorem P12531464742619376231.correct : P12531464742619376231.Spec := by
  intro n
  simp only [A216129]

end A216129

/-!
# A216131: a(n) = 11^n mod 1000.

The programs for A216131, the canonical program `A216131.P17467187946309871166` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216131 has offset 0).

The definition of A216131 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(11^n)%1000` (program `A216131.P17467187946309871166`, by `A216131.P17467187946309871166.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A216131.P17467187946309871166

`(11^n)%1000`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216131

/-- `(11^n)%1000` -/
def P17467187946309871166.Spec : Prop :=
  ∀ n, (P17467187946309871166.a n : ℤ) = A216131 n

theorem P17467187946309871166.correct : P17467187946309871166.Spec := by
  intro n
  simp only [A216131]

end A216131

/-!
# A216133: In the decimal expansion of Pi, the first occurrence of these primes begins at a prime position.

The programs for A216133, there is no canonical definition to state claims against.
-/

/-! ## A216133.P12916439797571363626

`p?[n*A001222(A014777(n))]`
-/

namespace A216133.P12916439797571363626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A001222 (A014777 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216133.P12916439797571363626

/-! ## A216133.P5473121166915923726

`eq[A000005(A014777(n)), A005128(n)]`
-/

namespace A216133.P5473121166915923726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A014777 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005128 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216133.P5473121166915923726

/-! ## A216133.P68417991637783064

`eq[A005171(A014777(n)), A082023(n)]`
-/

namespace A216133.P68417991637783064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A014777 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082023 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216133.P68417991637783064

/-! ## A216133.P10336922257931621109

`eq[A032742(A014777(n)), A105700(n)]`
-/

namespace A216133.P10336922257931621109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A014777 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216133.P10336922257931621109

/-! ## A216133.P16201927169281231324

`p?[A000040(n+1)*A001222(A037024(n+1))]`
-/

namespace A216133.P16201927169281231324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A001222 (A037024 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216133.P16201927169281231324

/-!
# A216134: Numbers k such that 2 * A000217(k) + 1 is triangular.

The programs for A216134, the canonical program `A216134.P4956538792221097694` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216134 has offset 0).

The definition of A216134 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216134.P4956538792221097694

`ogf((x+3x^2-x^3-x^4)/(1-x-6x^2+6x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216134

/-- `ogf((x+3x^2-x^3-x^4)/(1-x-6x^2+6x^3+x^4-x^5))` -/
def P4956538792221097694.Spec : Prop :=
  ∀ n, P4956538792221097694.a n = A216134 n

theorem P4956538792221097694.correct : P4956538792221097694.Spec := by
  intro n
  simp only [A216134]

end A216134

/-! ## A216134.P15814920964220726133

`∑[6*a(n-2)-a(n-4)]-1` with `a(0)=1, a(1)=1, a(2)=3, a(3)=5`
-/

namespace A216134.P15814920964220726133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 5] fun n f1 =>
  6 * f1 (n - 2) - f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A216134.P15814920964220726133

namespace A216134

/-- `∑[6*a(n-2)-a(n-4)]-1` -/
def P15814920964220726133.Spec : Prop :=
  ∀ n, P15814920964220726133.a n = A216134 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15814920964220726133.correct : P15814920964220726133.Spec := by
  sequence_tactic Tactics.keepers_merged [A216134] [A216134.P15814920964220726133.f1, A216134.P15814920964220726133.a, A216134.P4956538792221097694.a] []

end A216134

/-! ## A216134.P2823639946727907163

`A216162(Δ[n²])`
-/

namespace A216134.P2823639946727907163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216162 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A216134.P2823639946727907163

namespace A216134

/-- `A216162(Δ[n²])` -/
def P2823639946727907163.Spec : Prop :=
  ∀ n, P2823639946727907163.a n = A216134 n

end A216134

/-! ## A216134.P16507216506881535121

`∑[A079496(n)]-1`
-/

namespace A216134.P16507216506881535121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079496 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A216134.P16507216506881535121

namespace A216134

/-- `∑[A079496(n)]-1` -/
def P16507216506881535121.Spec : Prop :=
  ∀ n, P16507216506881535121.a n = A216134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16507216506881535121.correct : P16507216506881535121.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216134] [A216134.P16507216506881535121.f1, A216134.P16507216506881535121.a, A216134.P4956538792221097694.a] [A079496, A079496.P13642259077477733113.a]

end A216134

/-! ## A216134.P8320406787340965739

`record[A216162(A000265(n+1))]`
-/

namespace A216134.P8320406787340965739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216162 (A000265 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216134.P8320406787340965739

namespace A216134

/-- `record[A216162(A000265(n+1))]` -/
def P8320406787340965739.Spec : Prop :=
  ∀ n, P8320406787340965739.a n = A216134 n

end A216134

/-! ## A216134.P11972575487636947164

`A124124(n+1)-A006452(n)`
-/

namespace A216134.P11972575487636947164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124124 (n + 1) - A006452 n

end

end A216134.P11972575487636947164

namespace A216134

/-- `A124124(n+1)-A006452(n)` -/
def P11972575487636947164.Spec : Prop :=
  ∀ n, P11972575487636947164.a n = A216134 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11972575487636947164.correct : P11972575487636947164.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216134, Nat.add_sub_cancel, A216134.P11972575487636947164.a, A216134.P4956538792221097694.a, A006452, A006452.P10442096349668342578.a, A124124, A124124.P2045263938805169186.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 11 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [0, 1, 3, -1, -1] [1, -1, -6, 6, 1, -1] [1, 0, -7, 0, 7, 0, -1] [1, -1, -13, 13, 50, -50, -50, 50, 13, -13, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega, show m + 11 - 1 = m + 10 by omega, show m + 12 - 1 = m + 11 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 9 < m + 11 by omega, show m + 11 - 4 = m + 7 by omega, show m + 7 < m + 11 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 11 - 6 = m + 5 by omega, show m + 5 < m + 11 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216134

/-! ## A216134.P15357136511514958987

`A124124(n+1)-A216162(2*n)`
-/

namespace A216134.P15357136511514958987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124124 (n + 1) - A216162 (2 * n)

end

end A216134.P15357136511514958987

namespace A216134

/-- `A124124(n+1)-A216162(2*n)` -/
def P15357136511514958987.Spec : Prop :=
  ∀ n, P15357136511514958987.a n = A216134 n

end A216134

/-! ## A216134.P16709399601275046105

`∑[∑[A000129(2*A004526(n))]+1]-1`
-/

namespace A216134.P16709399601275046105
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (2 * A004526 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A216134.P16709399601275046105

namespace A216134

/-- `∑[∑[A000129(2*A004526(n))]+1]-1` -/
def P16709399601275046105.Spec : Prop :=
  ∀ n, P16709399601275046105.a n = A216134 n

end A216134

/-! ## A216134.P4809268679609247582

`A006451(n)+A079496(n)-A006452(n+1)`
-/

namespace A216134.P4809268679609247582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006451 n + (A079496 n - A006452 (n + 1))

end

end A216134.P4809268679609247582

namespace A216134

/-- `A006451(n)+A079496(n)-A006452(n+1)` -/
def P4809268679609247582.Spec : Prop :=
  ∀ n, P4809268679609247582.a n = A216134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4809268679609247582.correct : P4809268679609247582.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216134] [A216134.P4809268679609247582.a, A216134.P4956538792221097694.a] [A006451, A006451.P9202226410721621247.a, A006452, A006452.P10442096349668342578.a, A079496, A079496.P13642259077477733113.a]

end A216134

/-! ## A216134.P9486863783637512264

`floor(A077442(n)/2)`
-/

namespace A216134.P9486863783637512264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077442 n : ℚ) / 2⌋

end

end A216134.P9486863783637512264

namespace A216134

/-- `floor(A077442(n)/2)` -/
def P9486863783637512264.Spec : Prop :=
  ∀ n, P9486863783637512264.a n = A216134 n

end A216134

/-! ## A216134.P5661216203335937959

`(A082981(Δ[n²])-1)/2`
-/

namespace A216134.P5661216203335937959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082981 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1 : ℚ) / 2

end

end A216134.P5661216203335937959

namespace A216134

/-- `(A082981(Δ[n²])-1)/2` -/
def P5661216203335937959.Spec : Prop :=
  ∀ n, P5661216203335937959.a n = (A216134 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5661216203335937959.correct : P5661216203335937959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216134] [A216134.P5661216203335937959.f1, A216134.P5661216203335937959.a, A216134.P4956538792221097694.a] [A082981, A082981.P10374681041219865112.a]

end A216134

/-! ## A216134.P432655099870255216

`floor(A082981(2*n+1)/2)`
-/

namespace A216134.P432655099870255216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A082981 (2 * n + 1) : ℚ) / 2⌋

end

end A216134.P432655099870255216

namespace A216134

/-- `floor(A082981(2*n+1)/2)` -/
def P432655099870255216.Spec : Prop :=
  ∀ n, P432655099870255216.a n = A216134 n

end A216134

/-! ## A216134.P10609506974762092883

`A048739(n)-A006452(n+1)`
-/

namespace A216134.P10609506974762092883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048739 n - A006452 (n + 1)

end

end A216134.P10609506974762092883

namespace A216134

/-- `A048739(n)-A006452(n+1)` -/
def P10609506974762092883.Spec : Prop :=
  ∀ n, P10609506974762092883.a n = A216134 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10609506974762092883.correct : P10609506974762092883.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216134, Nat.add_sub_cancel, A216134.P10609506974762092883.a, A216134.P4956538792221097694.a, A006452, A006452.P10442096349668342578.a, A048739, A048739.P4331701808788193341.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 3, -1, -1] [1, -1, -6, 6, 1, -1] [1] [1, -1, -6, 6, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -3, 1, 1] [1, 2, -1] [1, -1, -6, 6, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216134

/-! ## A216134.P13646107475367615423

`A154138(n+1)-A077241(n)`
-/

namespace A216134.P13646107475367615423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154138 (n + 1) - A077241 n

end

end A216134.P13646107475367615423

namespace A216134

/-- `A154138(n+1)-A077241(n)` -/
def P13646107475367615423.Spec : Prop :=
  ∀ n, P13646107475367615423.a n = A216134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13646107475367615423.correct : P13646107475367615423.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216134] [A216134.P13646107475367615423.a, A216134.P4956538792221097694.a] [A077241, A077241.P9167837334375106320.a, A154138, A154138.P16631486895031572867.a]

end A216134

/-! ## A216134.P9122319866468019823

`floor(A266504(lt[n, A266491(n)])/2)`
-/

namespace A216134.P9122319866468019823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266491 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A266504 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) : ℚ) / 2⌋

end

end A216134.P9122319866468019823

namespace A216134

/-- `floor(A266504(lt[n, A266491(n)])/2)` -/
def P9122319866468019823.Spec : Prop :=
  ∀ n, P9122319866468019823.a n = A216134 n

end A216134

/-! ## A216134.P14929187745367649036

`(A266504(A042964(n+1))-1)/2`
-/

namespace A216134.P14929187745367649036
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266504 (A042964 (n + 1)).toNat - 1 : ℚ) / 2

end

end A216134.P14929187745367649036

namespace A216134

/-- `(A266504(A042964(n+1))-1)/2` -/
def P14929187745367649036.Spec : Prop :=
  ∀ n, P14929187745367649036.a n = (A216134 n : ℚ)

end A216134

/-! ## A216134.P2446229217704945965

`(A266506(A047406(n+1))-1)/2`
-/

namespace A216134.P2446229217704945965
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266506 (A047406 (n + 1)).toNat - 1 : ℚ) / 2

end

end A216134.P2446229217704945965

namespace A216134

/-- `(A266506(A047406(n+1))-1)/2` -/
def P2446229217704945965.Spec : Prop :=
  ∀ n, P2446229217704945965.a n = (A216134 n : ℚ)

end A216134

/-! ## A216134.P859135928475669455

`(A266504(A338064(n+1))-1)/2`
-/

namespace A216134.P859135928475669455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266504 (A338064 (n + 1)).toNat - 1 : ℚ) / 2

end

end A216134.P859135928475669455

namespace A216134

/-- `(A266504(A338064(n+1))-1)/2` -/
def P859135928475669455.Spec : Prop :=
  ∀ n, P859135928475669455.a n = (A216134 n : ℚ)

end A216134

/-! ## A216134.P10436117404145660103

`A154141(n+1)-A276601(n+1)`
-/

namespace A216134.P10436117404145660103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154141 (n + 1) - A276601 (n + 1)

end

end A216134.P10436117404145660103

namespace A216134

/-- `A154141(n+1)-A276601(n+1)` -/
def P10436117404145660103.Spec : Prop :=
  ∀ n, P10436117404145660103.a n = A216134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10436117404145660103.correct : P10436117404145660103.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216134] [A216134.P10436117404145660103.a, A216134.P4956538792221097694.a] [A154141, A154141.P15143111333930356715.a, A276601, A276601.P10375617308700922939.a]

end A216134

/-! ## A216134.P14097719163065064569

`A006451(n+1)-A006452(n+2)`
-/

namespace A216134.P14097719163065064569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006451 (n + 1) - A006452 (n + 2)

end

end A216134.P14097719163065064569

namespace A216134

/-- `A006451(n+1)-A006452(n+2)` -/
def P14097719163065064569.Spec : Prop :=
  ∀ n, P14097719163065064569.a n = A216134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14097719163065064569.correct : P14097719163065064569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216134] [A216134.P14097719163065064569.a, A216134.P4956538792221097694.a] [A006451, A006451.P9202226410721621247.a, A006452, A006452.P10442096349668342578.a]

end A216134

/-!
# A216135: E.g.f. A(x) satisfies: A(x)^A(x) = 1/(1 - x*A(x)^2).

The programs for A216135, there is no canonical definition to state claims against.
-/

/-! ## A216135.P7480716188220489693

`A085880(n)+A011371(A052885(n))`
-/

namespace A216135.P7480716188220489693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085880 n + A011371 (A052885 n).toNat

end

end A216135.P7480716188220489693

/-!
# A216136: E.g.f. A(x) satisfies: A(x)^A(x) = 1/(1 - x*A(x)^3).

The programs for A216136, there is no canonical definition to state claims against.
-/

/-! ## A216136.P15281136633479355656

`A327743(∏[A127864(n)])`
-/

namespace A216136.P15281136633479355656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127864 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327743 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A216136.P15281136633479355656

/-!
# A216143: E.g.f.: exp( Shw(x) ) where Shw(x) = Sum_{n>=0} (2*n+2)^(2*n) * x^(2*n+1)/(2*n+1)!.

The programs for A216143, there is no canonical definition to state claims against.
-/

/-! ## A216143.P6555323066885676127

`A127003(A308750(n))-2`
-/

namespace A216143.P6555323066885676127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127003 (A308750 n).toNat - 2

end

end A216143.P6555323066885676127

/-! ## A216143.P3122020642041239483

`A087232(A087214(n)*A087219(n))`
-/

namespace A216143.P3122020642041239483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087232 (A087214 n * A087219 n).toNat

end

end A216143.P3122020642041239483

/-!
# A216144: Square root of smallest square greater than the product of first n primes.

The programs for A216144, the canonical program `A216144.P10868306596373888871` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216144 has offset 1).

The definition of A216144 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216144.P10868306596373888871

`A060797(n+1)+1`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A216144

/-- `A060797(n+1)+1` -/
def P10868306596373888871.Spec : Prop :=
  ∀ n, P10868306596373888871.a n = A216144 (n + 1)

theorem P10868306596373888871.correct : P10868306596373888871.Spec := by
  intro n
  simp only [A216144, Nat.add_sub_cancel]

end A216144

/-! ## A216144.P2561368373740586790

`sqrt(A002110(n+1)+A145781(n+1))`
-/

namespace A216144.P2561368373740586790
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A002110 (n + 1) + A145781 (n + 1) : ℝ)

end

end A216144.P2561368373740586790

namespace A216144

/-- `sqrt(A002110(n+1)+A145781(n+1))` -/
def P2561368373740586790.Spec : Prop :=
  ∀ n, P2561368373740586790.a n = (A216144 (n + 1) : ℝ)

end A216144

/-! ## A216144.P12070223645032325222

`ceil(A173631(n+1)/2)`
-/

namespace A216144.P12070223645032325222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A173631 (n + 1) : ℚ) / 2⌉

end

end A216144.P12070223645032325222

namespace A216144

/-- `ceil(A173631(n+1)/2)` -/
def P12070223645032325222.Spec : Prop :=
  ∀ n, P12070223645032325222.a n = A216144 (n + 1)

end A216144

/-! ## A216144.P17827053575073237270

`ceil(∏[sqrt(A000040(n+1))])`
-/

namespace A216144.P17827053575073237270
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A000040 (n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∏ j ∈ Finset.range (n + 1), f1 j⌉

end

end A216144.P17827053575073237270

namespace A216144

/-- `ceil(∏[sqrt(A000040(n+1))])` -/
def P17827053575073237270.Spec : Prop :=
  ∀ n, P17827053575073237270.a n = A216144 (n + 1)

end A216144

/-! ## A216144.P3058157522379967993

`ceil(∏[record[sqrt(A006530(n+2))]])`
-/

namespace A216144.P3058157522379967993
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A006530 (n + 2) : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∏ j ∈ Finset.range (n + 1), f1 j⌉

end

end A216144.P3058157522379967993

namespace A216144

/-- `ceil(∏[record[sqrt(A006530(n+2))]])` -/
def P3058157522379967993.Spec : Prop :=
  ∀ n, P3058157522379967993.a n = A216144 (n + 1)

end A216144

/-! ## A216144.P15724476056964834455

`ceil(∏[record[sqrt(A020639(n+2))]])`
-/

namespace A216144.P15724476056964834455
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A020639 (n + 2) : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∏ j ∈ Finset.range (n + 1), f1 j⌉

end

end A216144.P15724476056964834455

namespace A216144

/-- `ceil(∏[record[sqrt(A020639(n+2))]])` -/
def P15724476056964834455.Spec : Prop :=
  ∀ n, P15724476056964834455.a n = A216144 (n + 1)

end A216144

/-! ## A216144.P7199433575015136220

`ceil(sqrt(A062797(n)))`
-/

namespace A216144.P7199433575015136220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A062797 n : ℝ)⌉

end

end A216144.P7199433575015136220

namespace A216144

/-- `ceil(sqrt(A062797(n)))` -/
def P7199433575015136220.Spec : Prop :=
  ∀ n, P7199433575015136220.a n = A216144 (n + 1)

end A216144

/-! ## A216144.P10025049464889561394

`ceil(sqrt(A002110(n+1)))`
-/

namespace A216144.P10025049464889561394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A002110 (n + 1) : ℝ)⌉

end

end A216144.P10025049464889561394

namespace A216144

/-- `ceil(sqrt(A002110(n+1)))` -/
def P10025049464889561394.Spec : Prop :=
  ∀ n, P10025049464889561394.a n = A216144 (n + 1)

end A216144

/-! ## A216144.P137895294671002874

`ceil(sqrt(A006862(n+1)))`
-/

namespace A216144.P137895294671002874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A006862 (n + 1) : ℝ)⌉

end

end A216144.P137895294671002874

namespace A216144

/-- `ceil(sqrt(A006862(n+1)))` -/
def P137895294671002874.Spec : Prop :=
  ∀ n, P137895294671002874.a n = A216144 (n + 1)

end A216144

/-! ## A216144.P7897022563540311245

`ceil(sqrt(A007014(n+1)))`
-/

namespace A216144.P7897022563540311245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A007014 (n + 1) : ℝ)⌉

end

end A216144.P7897022563540311245

namespace A216144

/-- `ceil(sqrt(A007014(n+1)))` -/
def P7897022563540311245.Spec : Prop :=
  ∀ n, P7897022563540311245.a n = A216144 (n + 1)

end A216144

/-!
# A216145: Primes p such that p (mod 5) = p (mod 7).

The programs for A216145, the canonical program `A216145.P6584478330158211666` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216145 has offset 1).

The definition of A216145 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216145.P6584478330158211666

`p?[a(n-4)+35]` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216145

/-- `p?[a(n-4)+35]` -/
def P6584478330158211666.Spec : Prop :=
  ∀ n, (P6584478330158211666.a n : ℤ) = A216145 (n + 1)

theorem P6584478330158211666.correct : P6584478330158211666.Spec := by
  intro n
  simp only [A216145, Nat.add_sub_cancel]

end A216145

/-! ## A216145.P4360114259743388310

`p?[6*(n-n%5)+n]`
-/

namespace A216145.P4360114259743388310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * ((n : ℤ) - ((n % 5 : ℕ) : ℤ)) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216145.P4360114259743388310

namespace A216145

/-- `p?[6*(n-n%5)+n]` -/
def P4360114259743388310.Spec : Prop :=
  ∀ n, P4360114259743388310.a n = A216145 (n + 1)

end A216145

/-! ## A216145.P4525148479736494277

`A000040(eq[A039703(n+1), A039705(n+1)]+1)`
-/

namespace A216145.P4525148479736494277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039703 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039705 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A216145.P4525148479736494277

namespace A216145

/-- `A000040(eq[A039703(n+1), A039705(n+1)]+1)` -/
def P4525148479736494277.Spec : Prop :=
  ∀ n, P4525148479736494277.a n = A216145 (n + 1)

end A216145

/-! ## A216145.P14994803385893018721

`p?[A008597(2*A002266(n))+n]`
-/

namespace A216145.P14994803385893018721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008597 (2 * A002266 n).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216145.P14994803385893018721

namespace A216145

/-- `p?[A008597(2*A002266(n))+n]` -/
def P14994803385893018721.Spec : Prop :=
  ∀ n, P14994803385893018721.a n = A216145 (n + 1)

end A216145

/-! ## A216145.P12455454439352367568

`p?[n*A014044(n)]`
-/

namespace A216145.P12455454439352367568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A014044 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216145.P12455454439352367568

namespace A216145

/-- `p?[n*A014044(n)]` -/
def P12455454439352367568.Spec : Prop :=
  ∀ n, P12455454439352367568.a n = A216145 (n + 1)

end A216145

/-! ## A216145.P12539210624366205143

`eq[A003415(n), A014044(n)]`
-/

namespace A216145.P12539210624366205143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014044 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216145.P12539210624366205143

namespace A216145

/-- `eq[A003415(n), A014044(n)]` -/
def P12539210624366205143.Spec : Prop :=
  ∀ n, (P12539210624366205143.a n : ℤ) = A216145 (n + 1)

end A216145

/-! ## A216145.P18315354433346434900

`eq[A014044(n), A018783(n)]`
-/

namespace A216145.P18315354433346434900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216145.P18315354433346434900

namespace A216145

/-- `eq[A014044(n), A018783(n)]` -/
def P18315354433346434900.Spec : Prop :=
  ∀ n, (P18315354433346434900.a n : ℤ) = A216145 (n + 1)

end A216145

/-! ## A216145.P9941869678505841220

`eq[A014044(n), A032741(n)]`
-/

namespace A216145.P9941869678505841220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216145.P9941869678505841220

namespace A216145

/-- `eq[A014044(n), A032741(n)]` -/
def P9941869678505841220.Spec : Prop :=
  ∀ n, (P9941869678505841220.a n : ℤ) = A216145 (n + 1)

end A216145

/-! ## A216145.P5235312770034217359

`eq[A014044(n), A175126(n)]`
-/

namespace A216145.P5235312770034217359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216145.P5235312770034217359

namespace A216145

/-- `eq[A014044(n), A175126(n)]` -/
def P5235312770034217359.Spec : Prop :=
  ∀ n, (P5235312770034217359.a n : ℤ) = A216145 (n + 1)

end A216145

/-! ## A216145.P16608209101639867940

`eq[A014044(n), A302055(n)]`
-/

namespace A216145.P16608209101639867940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302055 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216145.P16608209101639867940

namespace A216145

/-- `eq[A014044(n), A302055(n)]` -/
def P16608209101639867940.Spec : Prop :=
  ∀ n, (P16608209101639867940.a n : ℤ) = A216145 (n + 1)

end A216145

/-! ## A216145.P16127279544133438880

`eq[A014044(n), A328771(n)]`
-/

namespace A216145.P16127279544133438880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328771 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216145.P16127279544133438880

namespace A216145

/-- `eq[A014044(n), A328771(n)]` -/
def P16127279544133438880.Spec : Prop :=
  ∀ n, (P16127279544133438880.a n : ℤ) = A216145 (n + 1)

end A216145

/-! ## A216145.P11369192597475892616

`eq[A014044(n), A328772(n)]`
-/

namespace A216145.P11369192597475892616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328772 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216145.P11369192597475892616

namespace A216145

/-- `eq[A014044(n), A328772(n)]` -/
def P11369192597475892616.Spec : Prop :=
  ∀ n, (P11369192597475892616.a n : ℤ) = A216145 (n + 1)

end A216145

/-! ## A216145.P16666278779012386441

`eq[A014044(n), A328847(n)]`
-/

namespace A216145.P16666278779012386441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328847 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216145.P16666278779012386441

namespace A216145

/-- `eq[A014044(n), A328847(n)]` -/
def P16666278779012386441.Spec : Prop :=
  ∀ n, (P16666278779012386441.a n : ℤ) = A216145 (n + 1)

end A216145

/-! ## A216145.P9547525441767097254

`eq[A014044(n), A388303(n)]`
-/

namespace A216145.P9547525441767097254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388303 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216145.P9547525441767097254

namespace A216145

/-- `eq[A014044(n), A388303(n)]` -/
def P9547525441767097254.Spec : Prop :=
  ∀ n, (P9547525441767097254.a n : ℤ) = A216145 (n + 1)

end A216145

/-! ## A216145.P12042405996163091727

`eq[A014044(n), A389146(n)]`
-/

namespace A216145.P12042405996163091727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389146 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216145.P12042405996163091727

namespace A216145

/-- `eq[A014044(n), A389146(n)]` -/
def P12042405996163091727.Spec : Prop :=
  ∀ n, (P12042405996163091727.a n : ℤ) = A216145 (n + 1)

end A216145

/-! ## A216145.P13790549677882501268

`eq[A014044(n), A391024(n)]`
-/

namespace A216145.P13790549677882501268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391024 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216145.P13790549677882501268

namespace A216145

/-- `eq[A014044(n), A391024(n)]` -/
def P13790549677882501268.Spec : Prop :=
  ∀ n, (P13790549677882501268.a n : ℤ) = A216145 (n + 1)

end A216145

/-! ## A216145.P12718128434449253998

`eq[A014044(n), A400259(n)]`
-/

namespace A216145.P12718128434449253998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400259 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216145.P12718128434449253998

namespace A216145

/-- `eq[A014044(n), A400259(n)]` -/
def P12718128434449253998.Spec : Prop :=
  ∀ n, (P12718128434449253998.a n : ℤ) = A216145 (n + 1)

end A216145

/-! ## A216145.P13709556947898942512

`eq[A014044(n), A400262(n)]`
-/

namespace A216145.P13709556947898942512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400262 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216145.P13709556947898942512

namespace A216145

/-- `eq[A014044(n), A400262(n)]` -/
def P13709556947898942512.Spec : Prop :=
  ∀ n, (P13709556947898942512.a n : ℤ) = A216145 (n + 1)

end A216145

/-! ## A216145.P17722004730681225890

`eq[A014044(n), A053989(n+1)]`
-/

namespace A216145.P17722004730681225890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053989 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216145.P17722004730681225890

namespace A216145

/-- `eq[A014044(n), A053989(n+1)]` -/
def P17722004730681225890.Spec : Prop :=
  ∀ n, (P17722004730681225890.a n : ℤ) = A216145 (n + 1)

end A216145

/-! ## A216145.P13745467867407677066

`eq[A014044(n), A231820(n+1)]`
-/

namespace A216145.P13745467867407677066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231820 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216145.P13745467867407677066

namespace A216145

/-- `eq[A014044(n), A231820(n+1)]` -/
def P13745467867407677066.Spec : Prop :=
  ∀ n, (P13745467867407677066.a n : ℤ) = A216145 (n + 1)

end A216145

/-!
# A216147: a(n) = 2*n^n + 1.

The programs for A216147, the canonical program `A216147.P7516139435454444731` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216147 has offset 0).

The definition of A216147 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*n^n+1` (program `A216147.P7516139435454444731`, by `A216147.P7516139435454444731.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A216147.P7516139435454444731

`2*n^n+1`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216147

/-- `2*n^n+1` -/
def P7516139435454444731.Spec : Prop :=
  ∀ n, (P7516139435454444731.a n : ℤ) = A216147 n

theorem P7516139435454444731.correct : P7516139435454444731.Spec := by
  intro n
  simp only [A216147]

end A216147

/-! ## A216147.P4214518141134760859

`or(1, 2*n^n)`
-/

namespace A216147.P4214518141134760859
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * n ^ n)

end

end A216147.P4214518141134760859

namespace A216147

/-- `or(1, 2*n^n)` -/
def P4214518141134760859.Spec : Prop :=
  ∀ n, (P4214518141134760859.a n : ℤ) = A216147 n

end A216147

/-! ## A216147.P11696719272651363767

`xor(1, 2*n^n)`
-/

namespace A216147.P11696719272651363767
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * n ^ n)

end

end A216147.P11696719272651363767

namespace A216147

/-- `xor(1, 2*n^n)` -/
def P11696719272651363767.Spec : Prop :=
  ∀ n, (P11696719272651363767.a n : ℤ) = A216147 n

end A216147

/-! ## A216147.P17089495259351380493

`∑{#}[1, (2*n^n)^#]`
-/

namespace A216147.P17089495259351380493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (2 * n ^ n) ^ k

end

end A216147.P17089495259351380493

namespace A216147

/-- `∑{#}[1, (2*n^n)^#]` -/
def P17089495259351380493.Spec : Prop :=
  ∀ n, (P17089495259351380493.a n : ℤ) = A216147 n

/-- Found by the tactic `unfold_simp`. -/
theorem P17089495259351380493.correct : P17089495259351380493.Spec := by
  intro n
  simp only [A216147, Nat.add_sub_cancel, A216147.P17089495259351380493.f1, A216147.P17089495259351380493.a, A216147.P7516139435454444731.a, SequenceMachineLib.memo_apply]
  try simp

end A216147

/-! ## A216147.P1126317148927510310

`(2+4*A000312(n))/2`
-/

namespace A216147.P1126317148927510310
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 + 4 * A000312 n : ℚ) / 2

end

end A216147.P1126317148927510310

namespace A216147

/-- `(2+4*A000312(n))/2` -/
def P1126317148927510310.Spec : Prop :=
  ∀ n, P1126317148927510310.a n = (A216147 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1126317148927510310.correct : P1126317148927510310.Spec := by
  intro n
  simp only [A216147, Nat.add_sub_cancel, A216147.P1126317148927510310.a, A216147.P7516139435454444731.a, A000312, A000312.P3932771318196185165.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216147

/-!
# A216150: Smallest prime q such that sum(i=1..n-1, q mod(prime(i))) == q mod prime(n).

The programs for A216150, there is no canonical definition to state claims against.
-/

/-! ## A216150.P15346689778313025915

`A227828(lcm(n+2, (1-n)²))`
-/

namespace A216150.P15346689778313025915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227828 (Int.lcm (n + 2 : ℤ) ((1 - (n : ℤ)) ^ 2))

end

end A216150.P15346689778313025915

/-!
# A216151: a(n+1) = (Product_{k=1..n} a(k)) * Sum_{k=1..n} a(k), a(1)=1, a(2)=2.

The programs for A216151, there is no canonical definition to state claims against.
-/

/-! ## A216151.P5017796927672459018

`3*A348507(a(n-1))*a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A216151.P5017796927672459018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  3 * A348507 (a (n - 1)).toNat * a (n - 1)

end

end A216151.P5017796927672459018

/-!
# A216152: A205957(n) where n is a nonprime number.

The programs for A216152, there is no canonical definition to state claims against.
-/

/-! ## A216152.P3712057829990729659

`A205957(A018252(n+1))`
-/

namespace A216152.P3712057829990729659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205957 (A018252 (n + 1)).toNat

end

end A216152.P3712057829990729659

/-! ## A216152.P9360311527840296698

`record[A205957(col(n))]`
-/

namespace A216152.P9360311527840296698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205957 (SequenceMachineLib.triCol n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216152.P9360311527840296698

/-! ## A216152.P4461775408162203365

`∏[A216153(n+1)]`
-/

namespace A216152.P4461775408162203365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216153 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A216152.P4461775408162203365

/-! ## A216152.P2639885239398590261

`record[A205959(n+1)*a(n-1)]` with `a(0)=1, a(1)=0, a(2)=-1, a(3)=2`
-/

namespace A216152.P2639885239398590261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, -1, 2] fun n f1 =>
  A205959 (n + 1) * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216152.P2639885239398590261

/-! ## A216152.P16905290381333022559

`A205957(A118742(n))`
-/

namespace A216152.P16905290381333022559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205957 (A118742 n).toNat

end

end A216152.P16905290381333022559

/-!
# A216153: The partial products of a(n) are the distinct values of the exponential of the von Mangoldt function modified by restricting the divisors to prime divisors (A205957).

The programs for A216153, the canonical program `A216153.P5579884660821979486` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216153 has offset 1).

The definition of A216153 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216153.P5579884660821979486

`A205959(comp[p?[xor(1, n)]-1]+1)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A216153

/-- `A205959(comp[p?[xor(1, n)]-1]+1)` -/
def P5579884660821979486.Spec : Prop :=
  ∀ n, P5579884660821979486.a n = A216153 (n + 1)

theorem P5579884660821979486.correct : P5579884660821979486.Spec := by
  intro n
  simp only [A216153, Nat.add_sub_cancel]

end A216153

/-!
# A216154: Triangle read by rows, T(n,k) n>=0, k>=0, generalization of A000255.

The programs for A216154, the canonical program `A216154.P18202773118227979055` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216154 has offset 0).

The definition of A216154 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216154.P18202773118227979055

`T(n-1,k-1)+(1+2*col(n))*T(n-1,k)+(col(n)+1)*(col(n)+2)*T(n-1,k+1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216154

/-- `T(n-1,k-1)+(1+2*col(n))*T(n-1,k)+(col(n)+1)*(col(n)+2)*T(n-1,k+1)` -/
def P18202773118227979055.Spec : Prop :=
  ∀ n, (P18202773118227979055.a n : ℤ) = A216154 n

theorem P18202773118227979055.correct : P18202773118227979055.Spec := by
  intro n
  simp only [A216154]

end A216154

/-! ## A216154.P14662151753754382888

`A007318(n)*A086764(comp[∑[n]])`
-/

namespace A216154.P14662151753754382888
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A086764 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A216154.P14662151753754382888

namespace A216154

/-- `A007318(n)*A086764(comp[∑[n]])` -/
def P14662151753754382888.Spec : Prop :=
  ∀ n, P14662151753754382888.a n = A216154 n

end A216154

/-! ## A216154.P6477165859087281010

`abs(A086764(A014132(n+1))*A130595(n))`
-/

namespace A216154.P6477165859087281010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A086764 (A014132 (n + 1)).toNat * A130595 n|

end

end A216154.P6477165859087281010

namespace A216154

/-- `abs(A086764(A014132(n+1))*A130595(n))` -/
def P6477165859087281010.Spec : Prop :=
  ∀ n, P6477165859087281010.a n = A216154 n

end A216154

/-! ## A216154.P7905791655403860680

`(A014473(n)+1)*A086764(A014132(n+1))`
-/

namespace A216154.P7905791655403860680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014473 n + 1) * A086764 (A014132 (n + 1)).toNat

end

end A216154.P7905791655403860680

namespace A216154

/-- `(A014473(n)+1)*A086764(A014132(n+1))` -/
def P7905791655403860680.Spec : Prop :=
  ∀ n, P7905791655403860680.a n = A216154 n

end A216154

/-! ## A216154.P5508050952837580303

`ceil(A109128(n)/2)*A086764(A014132(n+1))`
-/

namespace A216154.P5508050952837580303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A109128 n : ℚ) / 2⌉ * A086764 (A014132 (n + 1)).toNat

end

end A216154.P5508050952837580303

namespace A216154

/-- `ceil(A109128(n)/2)*A086764(A014132(n+1))` -/
def P5508050952837580303.Spec : Prop :=
  ∀ n, P5508050952837580303.a n = A216154 n

end A216154

/-! ## A216154.P8055914196427606404

`(A206735(n)+A073424(n))*A086764(A014132(n+1))`
-/

namespace A216154.P8055914196427606404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A206735 n + A073424 n) * A086764 (A014132 (n + 1)).toNat

end

end A216154.P8055914196427606404

namespace A216154

/-- `(A206735(n)+A073424(n))*A086764(A014132(n+1))` -/
def P8055914196427606404.Spec : Prop :=
  ∀ n, P8055914196427606404.a n = A216154 n

end A216154

/-!
# A216155: Numbers n such that floor(sqrt(n + n^3)) = 1 + floor(sqrt(n^3)) = 1 + A000093(n).

The programs for A216155, there is no canonical definition to state claims against.
-/

/-! ## A216155.P10516265577201984658

`lt[A121489(n+1), n+1]+1`
-/

namespace A216155.P10516265577201984658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121489 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A216155.P10516265577201984658

/-! ## A216155.P15981226434375892419

`lt[A121489(A028310(n)), n]`
-/

namespace A216155.P15981226434375892419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121489 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A216155.P15981226434375892419

/-! ## A216155.P71339434359218018

`lt[A121489(A000007(n)+n), n]`
-/

namespace A216155.P71339434359218018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121489 (A000007 n + (n : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A216155.P71339434359218018

/-! ## A216155.P11924632022018896121

`lt[A121489(A000038(n)+n), n]`
-/

namespace A216155.P11924632022018896121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121489 (A000038 n + (n : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A216155.P11924632022018896121

/-! ## A216155.P7548945651580809181

`∩[A198832(n+1), A268509(n+1)]`
-/

namespace A216155.P7548945651580809181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268509 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216155.P7548945651580809181

/-!
# A216156: Period of powers of 11 mod 10^n.

The programs for A216156, the canonical program `A216156.P15653339692435918465` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216156 has offset 1).

The definition of A216156 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216156.P6590224159897190714

`ogf((10-50x)/(1-10x))`
-/

namespace A216156.P6590224159897190714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, -50] [1, -10] n

end

end A216156.P6590224159897190714

namespace A216156

/-- `ogf((10-50x)/(1-10x))` -/
def P6590224159897190714.Spec : Prop :=
  ∀ n, P6590224159897190714.a n = A216156 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6590224159897190714.correct : P6590224159897190714.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216156, Nat.add_sub_cancel, A216156.P6590224159897190714.a, A216156.P15653339692435918465.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216156

/-! ## A216156.P15653339692435918465

`10*a(n-1)` with `a(0)=10, a(1)=50`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216156

/-- `10*a(n-1)` -/
def P15653339692435918465.Spec : Prop :=
  ∀ n, (P15653339692435918465.a n : ℤ) = A216156 (n + 1)

theorem P15653339692435918465.correct : P15653339692435918465.Spec := by
  intro n
  simp only [A216156, Nat.add_sub_cancel]

end A216156

/-! ## A216156.P5439443133668605951

`10*A093143(n)`
-/

namespace A216156.P5439443133668605951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A093143 n

end

end A216156.P5439443133668605951

namespace A216156

/-- `10*A093143(n)` -/
def P5439443133668605951.Spec : Prop :=
  ∀ n, P5439443133668605951.a n = A216156 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5439443133668605951.correct : P5439443133668605951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216156] [A216156.P5439443133668605951.a, A216156.P15653339692435918465.a] [A093143, A093143.P12805157431638662158.a]

end A216156

/-! ## A216156.P13044919465981012066

`A216099(n+3)/10`
-/

namespace A216156.P13044919465981012066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216099 (n + 3) : ℚ) / 10

end

end A216156.P13044919465981012066

namespace A216156

/-- `A216099(n+3)/10` -/
def P13044919465981012066.Spec : Prop :=
  ∀ n, P13044919465981012066.a n = (A216156 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13044919465981012066.correct : P13044919465981012066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216156] [A216156.P13044919465981012066.a, A216156.P15653339692435918465.a] [A216099, A216099.P15034398000034203957.a, A216164, A216164.P15416127847896782329.a]

end A216156

/-! ## A216156.P16660965246579693948

`lcm(2, 5*10^n)`
-/

namespace A216156.P16660965246579693948
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (5 * 10 ^ n)

end

end A216156.P16660965246579693948

namespace A216156

/-- `lcm(2, 5*10^n)` -/
def P16660965246579693948.Spec : Prop :=
  ∀ n, (P16660965246579693948.a n : ℤ) = A216156 (n + 1)

end A216156

/-! ## A216156.P6646132685195650150

`10*ceil(10^n/2)`
-/

namespace A216156.P6646132685195650150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * ⌈(10 ^ n : ℚ) / 2⌉

end

end A216156.P6646132685195650150

namespace A216156

/-- `10*ceil(10^n/2)` -/
def P6646132685195650150.Spec : Prop :=
  ∀ n, P6646132685195650150.a n = A216156 (n + 1)

end A216156

/-! ## A216156.P3575628824634957398

`lcm(4, 10^(n+1))/2`
-/

namespace A216156.P3575628824634957398
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 4 (10 ^ (n + 1)) : ℚ) / 2

end

end A216156.P3575628824634957398

namespace A216156

/-- `lcm(4, 10^(n+1))/2` -/
def P3575628824634957398.Spec : Prop :=
  ∀ n, P3575628824634957398.a n = (A216156 (n + 1) : ℚ)

end A216156

/-! ## A216156.P5870572919040406728

`abs(∏[-a(n-1)])` with `a(0)=10, a(1)=5, a(2)=10`
-/

namespace A216156.P5870572919040406728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [10, 5, 10] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∏ j ∈ Finset.range (n + 1), f1 j|

end

end A216156.P5870572919040406728

namespace A216156

/-- `abs(∏[-a(n-1)])` -/
def P5870572919040406728.Spec : Prop :=
  ∀ n, P5870572919040406728.a n = A216156 (n + 1)

end A216156

/-! ## A216156.P11909526843784751033

`10^(n+1)/ceil(atan(n+1))`
-/

namespace A216156.P11909526843784751033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 ^ (n + 1) : ℚ) / (⌈Real.arctan (n + 1 : ℝ)⌉ : ℚ)

end

end A216156.P11909526843784751033

namespace A216156

/-- `10^(n+1)/ceil(atan(n+1))` -/
def P11909526843784751033.Spec : Prop :=
  ∀ n, P11909526843784751033.a n = (A216156 (n + 1) : ℚ)

end A216156

/-! ## A216156.P5505331435681393708

`A051109(A008486(n)+2)`
-/

namespace A216156.P5505331435681393708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051109 (A008486 n + 2).toNat

end

end A216156.P5505331435681393708

namespace A216156

/-- `A051109(A008486(n)+2)` -/
def P5505331435681393708.Spec : Prop :=
  ∀ n, P5505331435681393708.a n = A216156 (n + 1)

end A216156

/-! ## A216156.P2228877020200953833

`A268100(A004273(n)+2)`
-/

namespace A216156.P2228877020200953833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268100 (A004273 n + 2).toNat

end

end A216156.P2228877020200953833

namespace A216156

/-- `A268100(A004273(n)+2)` -/
def P2228877020200953833.Spec : Prop :=
  ∀ n, P2228877020200953833.a n = A216156 (n + 1)

end A216156

/-! ## A216156.P11292267627799763334

`∩[A083490(n), A268100(n)]`
-/

namespace A216156.P11292267627799763334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083490 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216156.P11292267627799763334

namespace A216156

/-- `∩[A083490(n), A268100(n)]` -/
def P11292267627799763334.Spec : Prop :=
  ∀ n, (P11292267627799763334.a n : ℤ) = A216156 (n + 1)

end A216156

/-! ## A216156.P9736166178311381968

`A039690(A135042(n+1)+2)`
-/

namespace A216156.P9736166178311381968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039690 (A135042 (n + 1) + 2).toNat

end

end A216156.P9736166178311381968

namespace A216156

/-- `A039690(A135042(n+1)+2)` -/
def P9736166178311381968.Spec : Prop :=
  ∀ n, P9736166178311381968.a n = A216156 (n + 1)

end A216156

/-! ## A216156.P17926827152559023906

`A178501(n+2)/A040000(n)`
-/

namespace A216156.P17926827152559023906
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178501 (n + 2) : ℚ) / (A040000 n : ℚ)

end

end A216156.P17926827152559023906

namespace A216156

/-- `A178501(n+2)/A040000(n)` -/
def P17926827152559023906.Spec : Prop :=
  ∀ n, P17926827152559023906.a n = (A216156 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17926827152559023906.correct : P17926827152559023906.Spec := by
  sequence_tactic Tactics.window7_closers_references [A216156] [A216156.P17926827152559023906.a, A216156.P15653339692435918465.a] [A040000, A040000.P13981935369101830614.a, A178501, A178501.P17615775985067343271.a]

end A216156

/-! ## A216156.P340702187504116866

`∩[A025625(n+1), A083490(n)]`
-/

namespace A216156.P340702187504116866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025625 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083490 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216156.P340702187504116866

namespace A216156

/-- `∩[A025625(n+1), A083490(n)]` -/
def P340702187504116866.Spec : Prop :=
  ∀ n, (P340702187504116866.a n : ℤ) = A216156 (n + 1)

end A216156

/-! ## A216156.P5395605992839326529

`∩[A083490(n), A250602(n+1)]`
-/

namespace A216156.P5395605992839326529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083490 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250602 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216156.P5395605992839326529

namespace A216156

/-- `∩[A083490(n), A250602(n+1)]` -/
def P5395605992839326529.Spec : Prop :=
  ∀ n, (P5395605992839326529.a n : ℤ) = A216156 (n + 1)

end A216156

/-! ## A216156.P14233457381456656762

`∩[A229363(n+1), A268100(n)]`
-/

namespace A216156.P14233457381456656762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229363 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216156.P14233457381456656762

namespace A216156

/-- `∩[A229363(n+1), A268100(n)]` -/
def P14233457381456656762.Spec : Prop :=
  ∀ n, (P14233457381456656762.a n : ℤ) = A216156 (n + 1)

end A216156

/-! ## A216156.P2604287914228493156

`A011557(n+1)/(A057427(n)+1)`
-/

namespace A216156.P2604287914228493156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011557 (n + 1) : ℚ) / (A057427 n + 1 : ℚ)

end

end A216156.P2604287914228493156

namespace A216156

/-- `A011557(n+1)/(A057427(n)+1)` -/
def P2604287914228493156.Spec : Prop :=
  ∀ n, P2604287914228493156.a n = (A216156 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2604287914228493156.correct : P2604287914228493156.Spec := by
  sequence_tactic Tactics.window7_closers_references [A216156] [A216156.P2604287914228493156.a, A216156.P15653339692435918465.a] [A011557, A011557.P11220211478167790856.a, A057427, A057427.P17645173493419391152.a]

end A216156

/-! ## A216156.P14250849468056244769

`∩[A025625(n+1), A229363(n+1)]`
-/

namespace A216156.P14250849468056244769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025625 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229363 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216156.P14250849468056244769

namespace A216156

/-- `∩[A025625(n+1), A229363(n+1)]` -/
def P14250849468056244769.Spec : Prop :=
  ∀ n, (P14250849468056244769.a n : ℤ) = A216156 (n + 1)

end A216156

/-! ## A216156.P8526954978760842416

`∩[A229363(n+1), A250602(n+1)]`
-/

namespace A216156.P8526954978760842416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229363 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250602 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216156.P8526954978760842416

namespace A216156

/-- `∩[A229363(n+1), A250602(n+1)]` -/
def P8526954978760842416.Spec : Prop :=
  ∀ n, (P8526954978760842416.a n : ℤ) = A216156 (n + 1)

end A216156

/-!
# A216157: Difference between the sum of the even divisors and the sum of the odd divisors of phi(n).

The programs for A216157, the canonical program `A216157.P8603189553484057325` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216157 has offset 3).

The definition of A216157 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9998 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216157.P8603189553484057325

`A113184(A000010(3+n))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A216157

/-- `A113184(A000010(3+n))` -/
def P8603189553484057325.Spec : Prop :=
  ∀ n, P8603189553484057325.a n = A216157 (n + 3)

theorem P8603189553484057325.correct : P8603189553484057325.Spec := by
  intro n
  simp only [A216157, Nat.add_sub_cancel]

end A216157

/-! ## A216157.P9074214760756241277

`A215947(A023022(3+n))`
-/

namespace A216157.P9074214760756241277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215947 (A023022 (3 + n)).toNat

end

end A216157.P9074214760756241277

namespace A216157

/-- `A215947(A023022(3+n))` -/
def P9074214760756241277.Spec : Prop :=
  ∀ n, P9074214760756241277.a n = A216157 (n + 3)

end A216157

/-! ## A216157.P13461590200863035212

`-A002129(Δ[A005728(n+2)])`
-/

namespace A216157.P13461590200863035212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A002129 (f1 (n + 1) - f1 n).toNat

end

end A216157.P13461590200863035212

namespace A216157

/-- `-A002129(Δ[A005728(n+2)])` -/
def P13461590200863035212.Spec : Prop :=
  ∀ n, P13461590200863035212.a n = A216157 (n + 3)

end A216157

/-! ## A216157.P4769821712571120657

`A193388(n+3)-A193454(n+3)`
-/

namespace A216157.P4769821712571120657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193388 (n + 3) - A193454 (n + 3)

end

end A216157.P4769821712571120657

namespace A216157

/-- `A193388(n+3)-A193454(n+3)` -/
def P4769821712571120657.Spec : Prop :=
  ∀ n, P4769821712571120657.a n = A216157 (n + 3)

end A216157

/-!
# A216158: The total number of nonempty words in all length n finite languages on an alphabet of two letters.

The programs for A216158, there is no canonical definition to state claims against.
-/

/-! ## A216158.P5530705882938550607

`A000792(3*n)-A002260(A068199(n))`
-/

namespace A216158.P5530705882938550607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000792 (3 * n) - A002260 (A068199 n).toNat

end

end A216158.P5530705882938550607

/-! ## A216158.P11430071538757655037

`2*A054404(A129722(2*n)+A122367(n))`
-/

namespace A216158.P11430071538757655037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054404 (A129722 (2 * n) + A122367 n).toNat

end

end A216158.P11430071538757655037

/-! ## A216158.P535483688947404680

`2*A054404(A121486(n+1)+A121483(n+1))`
-/

namespace A216158.P535483688947404680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054404 (A121486 (n + 1) + A121483 (n + 1)).toNat

end

end A216158.P535483688947404680

/-!
# A216159: 10's-complement of A216161.

The programs for A216159, there is no canonical definition to state claims against.
-/

/-! ## A216159.P2734792125893071749

`or(9-A216161(n+1), C(2, n))`
-/

namespace A216159.P2734792125893071749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (9 - A216161 (n + 1)) (Nat.choose 2 n : ℤ)

end

end A216159.P2734792125893071749

/-! ## A216159.P11433381768397657815

`9-A216161(round(acot(n)+n)+1)`
-/

namespace A216159.P11433381768397657815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A216161 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ)) + 1).toNat

end

end A216159.P11433381768397657815

/-! ## A216159.P5542082519901312147

`9-A216161(A233583(n+1)+1)`
-/

namespace A216159.P5542082519901312147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A216161 (A233583 (n + 1) + 1).toNat

end

end A216159.P5542082519901312147

/-! ## A216159.P18192906679882891384

`A000007(n)+9-A216161(n+1)`
-/

namespace A216159.P18192906679882891384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (9 - A216161 (n + 1))

end

end A216159.P18192906679882891384

/-! ## A216159.P17647804352244083340

`10-(A216161(n+1)+A057427(n))`
-/

namespace A216159.P17647804352244083340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 - (A216161 (n + 1) + A057427 n)

end

end A216159.P17647804352244083340

/-! ## A216159.P13309359479544484113

`9-and(A198694(n), A216161(n+1))`
-/

namespace A216159.P13309359479544484113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - Int.land (A198694 n) (A216161 (n + 1))

end

end A216159.P13309359479544484113

/-! ## A216159.P7775250781861123137

`or(9-A216161(n+1), A036987(n²))`
-/

namespace A216159.P7775250781861123137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (9 - A216161 (n + 1)) (A036987 (n ^ 2))

end

end A216159.P7775250781861123137

/-! ## A216159.P664595119873749018

`A036987(2*n)+9-A216161(n+1)`
-/

namespace A216159.P664595119873749018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (2 * n) + (9 - A216161 (n + 1))

end

end A216159.P664595119873749018

/-! ## A216159.P12540298501500205671

`A000038(n)/2+9-A216161(n+1)`
-/

namespace A216159.P12540298501500205671
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000038 n : ℚ) / 2 + (9 - A216161 (n + 1) : ℚ)

end

end A216159.P12540298501500205671

/-! ## A216159.P12060977542760127679

`A008458(n)%2+9-A216161(n+1)`
-/

namespace A216159.P12060977542760127679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008458 n) 2 + (9 - A216161 (n + 1))

end

end A216159.P12060977542760127679

/-! ## A216159.P9618229058145993165

`or(9-A216161(n+1), A099894(2*n))`
-/

namespace A216159.P9618229058145993165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (9 - A216161 (n + 1)) (A099894 (2 * n))

end

end A216159.P9618229058145993165

/-! ## A216159.P13054789287391383605

`or(9-A216161(n+1), A171919(n²+1))`
-/

namespace A216159.P13054789287391383605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (9 - A216161 (n + 1)) (A171919 (n ^ 2 + 1))

end

end A216159.P13054789287391383605

/-! ## A216159.P8824248829259861426

`val(A000040(n+1), 2)+9-A216161(n+1)`
-/

namespace A216159.P8824248829259861426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A000040 (n + 1)).toNat 2 : ℤ) + (9 - A216161 (n + 1))

end

end A216159.P8824248829259861426

/-! ## A216159.P15122182035941734613

`and(1, A006093(n+1))+9-A216161(n+1)`
-/

namespace A216159.P15122182035941734613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A006093 (n + 1)) + (9 - A216161 (n + 1))

end

end A216159.P15122182035941734613

/-! ## A216159.P11279485396241960655

`A000045(C(2, n+2))+9-A216161(n+1)`
-/

namespace A216159.P11279485396241960655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.choose 2 (n + 2)) + (9 - A216161 (n + 1))

end

end A216159.P11279485396241960655

/-! ## A216159.P10062426139969346014

`or(9-A216161(n+1), A000010(n+1)%2)`
-/

namespace A216159.P10062426139969346014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (9 - A216161 (n + 1)) (Int.tmod (A000010 (n + 1)) 2)

end

end A216159.P10062426139969346014

/-! ## A216159.P5382805289567604579

`9-A216161(n+1)+A004277(n)-2*n`
-/

namespace A216159.P5382805289567604579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A216161 (n + 1) + (A004277 n - (2 * n : ℤ))

end

end A216159.P5382805289567604579

/-! ## A216159.P2624018816358417747

`A008683(A008574(n))+9-A216161(n+1)`
-/

namespace A216159.P2624018816358417747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A008574 n).toNat + (9 - A216161 (n + 1))

end

end A216159.P2624018816358417747

/-! ## A216159.P4402267455456265183

`A018247(n)+A091663(n)-A216161(n+1)`
-/

namespace A216159.P4402267455456265183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018247 n + (A091663 n - A216161 (n + 1))

end

end A216159.P4402267455456265183

/-! ## A216159.P6588518198812030438

`A018248(n)+A091664(n)-A216161(n+1)`
-/

namespace A216159.P6588518198812030438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018248 n + (A091664 n - A216161 (n + 1))

end

end A216159.P6588518198812030438

/-!
# A216161: [11^(5*10^n) mod 10^(2n+2) - 1]/(10^(2n+1)) mod 10.

The programs for A216161, there is no canonical definition to state claims against.
-/

/-! ## A216161.P13303586168862195881

`floor(acot(n))+9-A216159(n+1)`
-/

namespace A216161.P13303586168862195881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ)⌋ + (9 - A216159 (n + 1))

end

end A216161.P13303586168862195881

/-! ## A216161.P8855135517981293443

`A000007(n)+9-A216159(n+1)`
-/

namespace A216161.P8855135517981293443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (9 - A216159 (n + 1))

end

end A216161.P8855135517981293443

/-! ## A216161.P17546069133044904418

`char[A075943(n)]+9-A216159(n+1)`
-/

namespace A216161.P17546069133044904418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075943 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + (9 - A216159 (n + 1))

end

end A216161.P17546069133044904418

/-! ## A216161.P4075212890489690652

`or(9-A216159(n+1), char[A065949(n)])`
-/

namespace A216161.P4075212890489690652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065949 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (9 - A216159 (n + 1)) ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A216161.P4075212890489690652

/-! ## A216161.P16624794432668574120

`or(9-A216159(n+1), char[A129868(n)])`
-/

namespace A216161.P16624794432668574120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129868 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (9 - A216159 (n + 1)) ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A216161.P16624794432668574120

/-! ## A216161.P490213802890063154

`A019590(n+2)+9-A216159(n+1)`
-/

namespace A216161.P490213802890063154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019590 (n + 2) + (9 - A216159 (n + 1))

end

end A216161.P490213802890063154

/-! ## A216161.P13192003649072068535

`A036987(2*n)+9-A216159(n+1)`
-/

namespace A216161.P13192003649072068535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (2 * n) + (9 - A216159 (n + 1))

end

end A216161.P13192003649072068535

/-! ## A216161.P10562651672167547276

`9-A216159(n+1)-A073097(2*n)`
-/

namespace A216161.P10562651672167547276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A216159 (n + 1) - A073097 (2 * n)

end

end A216161.P10562651672167547276

/-! ## A216161.P7718308985809863614

`or(9-A216159(n+1), char[A061858(n)²])`
-/

namespace A216161.P7718308985809863614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061858 n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (9 - A216159 (n + 1)) ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A216161.P7718308985809863614

/-! ## A216161.P5551782736985929143

`A008683((n+1)²)+9-A216159(n+1)`
-/

namespace A216161.P5551782736985929143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 ((n + 1) ^ 2) + (9 - A216159 (n + 1))

end

end A216161.P5551782736985929143

/-! ## A216161.P15940564902838828384

`char[A129857(n+1)]+9-A216159(n+1)`
-/

namespace A216161.P15940564902838828384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129857 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + (9 - A216159 (n + 1))

end

end A216161.P15940564902838828384

/-! ## A216161.P11714881906533531534

`C(2, comp[A000032(n)])+9-A216159(n+1)`
-/

namespace A216161.P11714881906533531534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) : ℤ) + (9 - A216159 (n + 1))

end

end A216161.P11714881906533531534

/-! ## A216161.P5606596600712936264

`A000010(n+2)%2+9-A216159(n+1)`
-/

namespace A216161.P5606596600712936264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000010 (n + 2)) 2 + (9 - A216159 (n + 1))

end

end A216161.P5606596600712936264

/-! ## A216161.P1483897589247822967

`val(A000040(n+1), 2)+9-A216159(n+1)`
-/

namespace A216161.P1483897589247822967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A000040 (n + 1)).toNat 2 : ℤ) + (9 - A216159 (n + 1))

end

end A216161.P1483897589247822967

/-! ## A216161.P9333887640615255939

`A000045(C(2, n+2))+9-A216159(n+1)`
-/

namespace A216161.P9333887640615255939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.choose 2 (n + 2)) + (9 - A216159 (n + 1))

end

end A216161.P9333887640615255939

/-! ## A216161.P4150259176263406217

`A018247(n)+A091663(n)-A216159(n+1)`
-/

namespace A216161.P4150259176263406217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018247 n + (A091663 n - A216159 (n + 1))

end

end A216161.P4150259176263406217

/-! ## A216161.P11969489143220886912

`A018248(n)+A091664(n)-A216159(n+1)`
-/

namespace A216161.P11969489143220886912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018248 n + (A091664 n - A216159 (n + 1))

end

end A216161.P11969489143220886912

/-!
# A216162: Sequences A006452 and A216134 interlaced.

The programs for A216162, the canonical program `A216162.P16698667562609771538` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216162 has offset 0).

The definition of A216162 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 523 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216162.P16698667562609771538

`floor(A266504(A080412(n))/2)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A216162

/-- `floor(A266504(A080412(n))/2)` -/
def P16698667562609771538.Spec : Prop :=
  ∀ n, P16698667562609771538.a n = A216162 n

theorem P16698667562609771538.correct : P16698667562609771538.Spec := by
  intro n
  simp only [A216162]

end A216162

/-! ## A216162.P16664579071757128793

`(A266504(A080412(n))-A000035(n))/2`
-/

namespace A216162.P16664579071757128793
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266504 (A080412 n).toNat - A000035 n : ℚ) / 2

end

end A216162.P16664579071757128793

namespace A216162

/-- `(A266504(A080412(n))-A000035(n))/2` -/
def P16664579071757128793.Spec : Prop :=
  ∀ n, P16664579071757128793.a n = (A216162 n : ℚ)

end A216162

/-! ## A216162.P6463006521165469384

`A266504(A080412(n))/2-and(1, n)/A141310(n)`
-/

namespace A216162.P6463006521165469384
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266504 (A080412 n).toNat : ℚ) / 2 - (Nat.land 1 n : ℚ) / (A141310 n : ℚ)

end

end A216162.P6463006521165469384

namespace A216162

/-- `A266504(A080412(n))/2-and(1, n)/A141310(n)` -/
def P6463006521165469384.Spec : Prop :=
  ∀ n, P6463006521165469384.a n = (A216162 n : ℚ)

end A216162

/-!
# A216164: Period of powers of 7 mod 10^n.

The programs for A216164, the canonical program `A216164.P15416127847896782329` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216164 has offset 1).

The definition of A216164 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216164.P14054285337110788104

`ogf((4-36x-20x^2-100x^3-500x^4)/(1-10x))`
-/

namespace A216164.P14054285337110788104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -36, -20, -100, -500] [1, -10] n

end

end A216164.P14054285337110788104

namespace A216164

/-- `ogf((4-36x-20x^2-100x^3-500x^4)/(1-10x))` -/
def P14054285337110788104.Spec : Prop :=
  ∀ n, P14054285337110788104.a n = A216164 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14054285337110788104.correct : P14054285337110788104.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216164, Nat.add_sub_cancel, A216164.P14054285337110788104.a, A216164.P15416127847896782329.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216164

/-! ## A216164.P15416127847896782329

`10*a(n-1)` with `a(0)=4, a(1)=4, a(2)=20, a(3)=100, a(4)=500`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216164

/-- `10*a(n-1)` -/
def P15416127847896782329.Spec : Prop :=
  ∀ n, (P15416127847896782329.a n : ℤ) = A216164 (n + 1)

theorem P15416127847896782329.correct : P15416127847896782329.Spec := by
  intro n
  simp only [A216164, Nat.add_sub_cancel]

end A216164

/-! ## A216164.P5232441132571943675

`lcm(4, ceil(10^(n-1)/2))`
-/

namespace A216164.P5232441132571943675
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 ⌈(10 : ℚ) ^ ((n : ℤ) - 1 : ℤ) / 2⌉

end

end A216164.P5232441132571943675

namespace A216164

/-- `lcm(4, ceil(10^(n-1)/2))` -/
def P5232441132571943675.Spec : Prop :=
  ∀ n, (P5232441132571943675.a n : ℤ) = A216164 (n + 1)

end A216164

/-! ## A216164.P7766923472688548136

`A216099(n%a(n-1))` with `a(0)=4`
-/

namespace A216164.P7766923472688548136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A216099 (Int.tmod (n : ℤ) (a (n - 1))).toNat

end

end A216164.P7766923472688548136

namespace A216164

/-- `A216099(n%a(n-1))` -/
def P7766923472688548136.Spec : Prop :=
  ∀ n, P7766923472688548136.a n = A216164 (n + 1)

end A216164

/-!
# A216165: Composite numbers and 1 which yield a prime whenever a 1 is inserted anywhere in them, including at the beginning or end.

The programs for A216165, there is no canonical definition to state claims against.
-/

/-! ## A216165.P13653214176762878080

`record[A171435(A068679(1+n))]`
-/

namespace A216165.P13653214176762878080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A068679 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216165.P13653214176762878080

/-! ## A216165.P14306102259558536874

`filter[A068679(1+n), A005171(#)]`
-/

namespace A216165.P14306102259558536874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068679 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A216165.P14306102259558536874

/-! ## A216165.P9693184042469779164

`filter[A068679(n+1), A292438(#)]`
-/

namespace A216165.P9693184042469779164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068679 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A216165.P9693184042469779164

/-! ## A216165.P10922082493028848031

`∩[A068679(n+1), A179445(n+1)]`
-/

namespace A216165.P10922082493028848031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068679 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179445 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216165.P10922082493028848031

/-! ## A216165.P12130678023398161672

`∩[A068679(n+1), A100490(n)]`
-/

namespace A216165.P12130678023398161672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068679 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100490 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216165.P12130678023398161672

/-! ## A216165.P1575405093328498920

`∩[A014076(n+1), A068679(n+1)]`
-/

namespace A216165.P1575405093328498920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068679 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216165.P1575405093328498920

/-! ## A216165.P16440765242681115424

`∩[A067800(n+1), A068679(n+1)]`
-/

namespace A216165.P16440765242681115424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068679 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216165.P16440765242681115424

/-! ## A216165.P17736491013017686858

`∩[A068679(n+1), A264828(n+1)]`
-/

namespace A216165.P17736491013017686858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068679 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264828 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216165.P17736491013017686858

/-! ## A216165.P17311744140891480044

`record[A056583(A068679(n+2))]`
-/

namespace A216165.P17311744140891480044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056583 (A068679 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216165.P17311744140891480044

/-! ## A216165.P5590745983082640787

`∩[A018252(n+1), A068679(n+1)]`
-/

namespace A216165.P5590745983082640787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068679 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216165.P5590745983082640787

/-!
# A216166: Composite numbers and 1 which yield a prime whenever a 3 is inserted anywhere in them (including at the beginning or end).

The programs for A216166, there is no canonical definition to state claims against.
-/

/-! ## A216166.P17521204404484020351

`record[A171435(A158594(n+1))]`
-/

namespace A216166.P17521204404484020351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A158594 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216166.P17521204404484020351

/-! ## A216166.P6816546684860300794

`filter[A158594(1+n), A005171(#)]`
-/

namespace A216166.P6816546684860300794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158594 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A216166.P6816546684860300794

/-! ## A216166.P13250044600612532535

`filter[A158594(1+n), A292438(#)]`
-/

namespace A216166.P13250044600612532535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158594 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A216166.P13250044600612532535

/-! ## A216166.P8436284650629282087

`∩[A067794(n+1), A158594(n+1)]`
-/

namespace A216166.P8436284650629282087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067794 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216166.P8436284650629282087

/-! ## A216166.P11146028439677422968

`∩[A067793(n+1), A158594(n+1)]`
-/

namespace A216166.P11146028439677422968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216166.P11146028439677422968

/-!
# A216168: Composite numbers and 1 which yield a prime whenever a 7 is inserted anywhere in them, including at the beginning or end.

The programs for A216168, there is no canonical definition to state claims against.
-/

/-! ## A216168.P521449193010518434

`record[A171435(A069832(1+n))]`
-/

namespace A216168.P521449193010518434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A069832 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216168.P521449193010518434

/-! ## A216168.P2130703936123023863

`filter[A069832(1+n), A005171(#)]`
-/

namespace A216168.P2130703936123023863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069832 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A216168.P2130703936123023863

/-! ## A216168.P1875948592044987395

`filter[A069832(1+n), A292438(#)]`
-/

namespace A216168.P1875948592044987395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069832 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A216168.P1875948592044987395

/-! ## A216168.P11247963101207054862

`∩[A069832(n+1), A100490(n)]`
-/

namespace A216168.P11247963101207054862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100490 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216168.P11247963101207054862

/-! ## A216168.P3029355791621840955

`∩[A014076(n+1), A069832(n+1)]`
-/

namespace A216168.P3029355791621840955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069832 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216168.P3029355791621840955

/-!
# A216169: Composite numbers > 9 which yield a prime whenever a 0 is inserted between any two digits.

The programs for A216169, there is no canonical definition to state claims against.
-/

/-! ## A216169.P7361650769100820804

`filter[A164329(1+n), A005171(#)]`
-/

namespace A216169.P7361650769100820804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A216169.P7361650769100820804

/-! ## A216169.P11050400548573847292

`filter[A164329(1+n), A066247(#)]`
-/

namespace A216169.P11050400548573847292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A216169.P11050400548573847292

/-! ## A216169.P13134840822946761722

`filter[A164329(1+n), A202238(#)]`
-/

namespace A216169.P13134840822946761722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A216169.P13134840822946761722

/-! ## A216169.P16138389614283560779

`filter[A164329(n+1), A292438(#)]`
-/

namespace A216169.P16138389614283560779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A216169.P16138389614283560779

/-! ## A216169.P8325487130851778321

`filter[A164329(n+1), A323162(#)]`
-/

namespace A216169.P8325487130851778321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A216169.P8325487130851778321

/-! ## A216169.P17008366937012953157

`∩[A038510(n+1), A164329(n+1)]`
-/

namespace A216169.P17008366937012953157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038510 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216169.P17008366937012953157

/-! ## A216169.P536259424468398343

`∩[A067793(n+1), A164329(n+1)]`
-/

namespace A216169.P536259424468398343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216169.P536259424468398343

/-! ## A216169.P17281863247574005134

`∩[A038509(n+1), A164329(n+1)]`
-/

namespace A216169.P17281863247574005134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038509 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216169.P17281863247574005134

/-! ## A216169.P14216068870941828006

`∩[A164329(n+1), A100490(n)]`
-/

namespace A216169.P14216068870941828006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100490 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216169.P14216068870941828006

/-! ## A216169.P12762997249922870893

`∩[A053795(n+1), A164329(n+1)]`
-/

namespace A216169.P12762997249922870893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053795 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216169.P12762997249922870893

/-! ## A216169.P17573104557766280303

`∩[A069063(n+1), A164329(n+1)]`
-/

namespace A216169.P17573104557766280303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069063 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216169.P17573104557766280303

/-! ## A216169.P17644404057932927848

`∩[A090818(n+1), A164329(n+1)]`
-/

namespace A216169.P17644404057932927848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090818 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216169.P17644404057932927848

/-! ## A216169.P776170361729350575

`∩[A067800(n+1), A164329(n+1)]`
-/

namespace A216169.P776170361729350575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216169.P776170361729350575

/-! ## A216169.P4600985108441034808

`∩[A014076(n+1), A164329(n+1)]`
-/

namespace A216169.P4600985108441034808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216169.P4600985108441034808

/-! ## A216169.P10002142282406303326

`∩[A067887(n+1), A164329(n+1)]`
-/

namespace A216169.P10002142282406303326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067887 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216169.P10002142282406303326

/-! ## A216169.P9100053910735553485

`∩[A071904(n+1), A164329(n+1)]`
-/

namespace A216169.P9100053910735553485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216169.P9100053910735553485

/-! ## A216169.P317831188369815858

`∩[A164329(n+1), A333039(n+1)]`
-/

namespace A216169.P317831188369815858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333039 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216169.P317831188369815858

/-! ## A216169.P12142343040097404582

`∩[A078505(n+1), A164329(n+1)]`
-/

namespace A216169.P12142343040097404582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216169.P12142343040097404582

/-! ## A216169.P164069374511874834

`∩[A164329(n+1), A270574(n+1)]`
-/

namespace A216169.P164069374511874834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270574 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216169.P164069374511874834

/-! ## A216169.P15144030687756485266

`∩[A083247(n+1), A164329(n+1)]`
-/

namespace A216169.P15144030687756485266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083247 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216169.P15144030687756485266

/-!
# A216170: Fermat pseudoprimes to base 2 of the form (n^2 + 2*n)/3.

The programs for A216170, there is no canonical definition to state claims against.
-/

/-! ## A216170.P7115071158927469119

`record[A321868(A304745(n))]`
-/

namespace A216170.P7115071158927469119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321868 (A304745 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216170.P7115071158927469119

/-! ## A216170.P15982267574446127666

`record[A321868(A134478(n))]`
-/

namespace A216170.P15982267574446127666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321868 (A134478 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216170.P15982267574446127666

/-! ## A216170.P5704475470607826804

`∩[A001567(n+1), A014641(n)]`
-/

namespace A216170.P5704475470607826804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014641 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216170.P5704475470607826804

/-! ## A216170.P12802022395684090222

`∩[A178723(n+1), A014641(n)]`
-/

namespace A216170.P12802022395684090222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014641 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216170.P12802022395684090222

/-! ## A216170.P16412933482583658209

`∩[A215326(n+1), A014641(n)]`
-/

namespace A216170.P16412933482583658209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215326 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014641 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216170.P16412933482583658209

/-! ## A216170.P14282153250462021671

`∩[A001567(n+1), A000567(n)]`
-/

namespace A216170.P14282153250462021671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000567 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216170.P14282153250462021671

/-! ## A216170.P16298951392569101447

`∩[A178723(n+1), A000567(n)]`
-/

namespace A216170.P16298951392569101447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000567 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216170.P16298951392569101447

/-! ## A216170.P1753491297991436437

`∩[A215326(n+1), A000567(n)]`
-/

namespace A216170.P1753491297991436437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215326 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000567 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216170.P1753491297991436437

/-! ## A216170.P7380157537727235249

`∩[A001567(n+1), A256320(n)]`
-/

namespace A216170.P7380157537727235249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256320 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216170.P7380157537727235249

/-! ## A216170.P14307712618439590534

`∩[A178723(n+1), A256320(n)]`
-/

namespace A216170.P14307712618439590534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256320 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216170.P14307712618439590534

/-! ## A216170.P686125634709450895

`∩[A215326(n+1), A256320(n)]`
-/

namespace A216170.P686125634709450895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215326 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256320 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216170.P686125634709450895

/-! ## A216170.P15299691508944668493

`∩[A001567(n+1), A184637(n+1)]`
-/

namespace A216170.P15299691508944668493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184637 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216170.P15299691508944668493

/-! ## A216170.P7534848329089315328

`∩[A178723(n+1), A184637(n+1)]`
-/

namespace A216170.P7534848329089315328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184637 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216170.P7534848329089315328

/-! ## A216170.P9662629816700927621

`∩[A184637(n+1), A215326(n+1)]`
-/

namespace A216170.P9662629816700927621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184637 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215326 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216170.P9662629816700927621

/-!
# A216171: G.f. A(x) satisfies: A( x - A(x)^3 ) = x+x^3 - A(x)^3.

The programs for A216171, there is no canonical definition to state claims against.
-/

/-! ## A216171.P17172177479693792384

`A322036(A125500(n+1)+1)`
-/

namespace A216171.P17172177479693792384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322036 (A125500 (n + 1) + 1).toNat

end

end A216171.P17172177479693792384

/-! ## A216171.P2494790217523591466

`A063198(A049377(n)+A045847(n))`
-/

namespace A216171.P2494790217523591466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063198 (A049377 n + A045847 n).toNat

end

end A216171.P2494790217523591466

/-!
# A216172: Number of all possible tetrahedra of any size, having reverse orientation to the original regular tetrahedron, formed when intersecting the latter by planes parallel to its sides and dividing its edges into n equal parts.

The programs for A216172, the canonical program `A216172.P10107018854047336257` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216172 has offset 1).

The definition of A216172 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216172.P4523917602664183881

`ogf(x^2/(1-4x+6x^2-5x^3+5x^4-6x^5+4x^6-x^7))`
-/

namespace A216172.P4523917602664183881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1] [1, -4, 6, -5, 5, -6, 4, -1] n

end

end A216172.P4523917602664183881

namespace A216172

/-- `ogf(x^2/(1-4x+6x^2-5x^3+5x^4-6x^5+4x^6-x^7))` -/
def P4523917602664183881.Spec : Prop :=
  ∀ n, P4523917602664183881.a n = A216172 (n + 1)

end A216172

/-! ## A216172.P10107018854047336257

`((n+1)^4+2*(n+1)^3-5*(n+1)²-6*(n+1)+4-4*(-1)^((n+1)%3))/72`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216172

/-- `((n+1)^4+2*(n+1)^3-5*(n+1)²-6*(n+1)+4-4*(-1)^((n+1)%3))/72` -/
def P10107018854047336257.Spec : Prop :=
  ∀ n, P10107018854047336257.a n = (A216172 (n + 1) : ℚ)

end A216172

/-! ## A216172.P4242451879573798402

`∑[∑[floor(∑[n/3])]]`
-/

namespace A216172.P4242451879573798402
noncomputable section

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f3 j⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216172.P4242451879573798402

namespace A216172

/-- `∑[∑[floor(∑[n/3])]]` -/
def P4242451879573798402.Spec : Prop :=
  ∀ n, P4242451879573798402.a n = A216172 (n + 1)

end A216172

/-! ## A216172.P13443476745585221398

`∑[C(n, 2)]+a(n-3)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A216172.P13443476745585221398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 3)

end

end A216172.P13443476745585221398

namespace A216172

/-- `∑[C(n, 2)]+a(n-3)` -/
def P13443476745585221398.Spec : Prop :=
  ∀ n, (P13443476745585221398.a n : ℤ) = A216172 (n + 1)

end A216172

/-! ## A216172.P17889758613337237113

`∑[∑[∑[a(n-3)+1]]]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A216172.P17889758613337237113
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f3 =>
  f3 (n - 3) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216172.P17889758613337237113

namespace A216172

/-- `∑[∑[∑[a(n-3)+1]]]` -/
def P17889758613337237113.Spec : Prop :=
  ∀ n, (P17889758613337237113.a n : ℤ) = A216172 (n + 1)

end A216172

/-! ## A216172.P17385778401708023344

`∑[∑[∑[∑[a(n-3)²]]]]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A216172.P17385778401708023344
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f4 =>
  f4 (n - 3) ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216172.P17385778401708023344

namespace A216172

/-- `∑[∑[∑[∑[a(n-3)²]]]]` -/
def P17385778401708023344.Spec : Prop :=
  ∀ n, (P17385778401708023344.a n : ℤ) = A216172 (n + 1)

end A216172

/-! ## A216172.P15664737230092096259

`∑[∑[∑[∑[floor(a(n-3))]]]]` with `a(0)=0, a(1)=0, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A216172.P15664737230092096259
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f4 =>
  f4 (n - 3)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216172.P15664737230092096259

namespace A216172

/-- `∑[∑[∑[∑[floor(a(n-3))]]]]` -/
def P15664737230092096259.Spec : Prop :=
  ∀ n, (P15664737230092096259.a n : ℤ) = A216172 (n + 1)

end A216172

/-! ## A216172.P13503109630269355366

`C(n+1, 3)+a(n-3)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A216172.P13503109630269355366
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  Nat.choose (n + 1) 3 + a (n - 3)

end

end A216172.P13503109630269355366

namespace A216172

/-- `C(n+1, 3)+a(n-3)` -/
def P13503109630269355366.Spec : Prop :=
  ∀ n, (P13503109630269355366.a n : ℤ) = A216172 (n + 1)

end A216172

/-! ## A216172.P14309748543910432969

`∑[∑[∑[∑[a(n-3)^3]]]]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A216172.P14309748543910432969
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f4 =>
  f4 (n - 3) ^ 3

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216172.P14309748543910432969

namespace A216172

/-- `∑[∑[∑[∑[a(n-3)^3]]]]` -/
def P14309748543910432969.Spec : Prop :=
  ∀ n, (P14309748543910432969.a n : ℤ) = A216172 (n + 1)

end A216172

/-! ## A216172.P3598861224869184151

`a(n-3)-∑[n-∑[n]]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A216172.P3598861224869184151
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  a (n - 3) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216172.P3598861224869184151

namespace A216172

/-- `a(n-3)-∑[n-∑[n]]` -/
def P3598861224869184151.Spec : Prop :=
  ∀ n, P3598861224869184151.a n = A216172 (n + 1)

end A216172

/-! ## A216172.P1489676738121718031

`floor(C(A000217(n)+n, 2)/9)`
-/

namespace A216172.P1489676738121718031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (A000217 n + (n : ℤ)).toNat 2 : ℚ) / 9⌋

end

end A216172.P1489676738121718031

namespace A216172

/-- `floor(C(A000217(n)+n, 2)/9)` -/
def P1489676738121718031.Spec : Prop :=
  ∀ n, P1489676738121718031.a n = A216172 (n + 1)

end A216172

/-! ## A216172.P4163203685308097253

`A055278(n+4)-A057524(n)`
-/

namespace A216172.P4163203685308097253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055278 (n + 4) - A057524 n

end

end A216172.P4163203685308097253

namespace A216172

/-- `A055278(n+4)-A057524(n)` -/
def P4163203685308097253.Spec : Prop :=
  ∀ n, P4163203685308097253.a n = A216172 (n + 1)

end A216172

/-! ## A216172.P5425574075434256209

`A216175(n+1)-A070893(n+1)`
-/

namespace A216172.P5425574075434256209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216175 (n + 1) - A070893 (n + 1)

end

end A216172.P5425574075434256209

namespace A216172

/-- `A216175(n+1)-A070893(n+1)` -/
def P5425574075434256209.Spec : Prop :=
  ∀ n, P5425574075434256209.a n = A216172 (n + 1)

end A216172

/-! ## A216172.P3920492382809962863

`A216173(n+1)%A067047(n+1)`
-/

namespace A216172.P3920492382809962863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A216173 (n + 1)) (A067047 (n + 1))

end

end A216172.P3920492382809962863

namespace A216172

/-- `A216173(n+1)%A067047(n+1)` -/
def P3920492382809962863.Spec : Prop :=
  ∀ n, P3920492382809962863.a n = A216172 (n + 1)

end A216172

/-! ## A216172.P11293845699828879599

`A115264(2*n)-A002623(n)`
-/

namespace A216172.P11293845699828879599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115264 (2 * n) - A002623 n

end

end A216172.P11293845699828879599

namespace A216172

/-- `A115264(2*n)-A002623(n)` -/
def P11293845699828879599.Spec : Prop :=
  ∀ n, P11293845699828879599.a n = A216172 (n + 1)

end A216172

/-! ## A216172.P10584810231323666488

`A115376(2*(n+1))-A115375(2*n+1)`
-/

namespace A216172.P10584810231323666488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115376 (2 * (n + 1)) - A115375 (2 * n + 1)

end

end A216172.P10584810231323666488

namespace A216172

/-- `A115376(2*(n+1))-A115375(2*n+1)` -/
def P10584810231323666488.Spec : Prop :=
  ∀ n, P10584810231323666488.a n = A216172 (n + 1)

end A216172

/-! ## A216172.P18281473485160463027

`A115376(2*n+2)%A115375(2*n+1)`
-/

namespace A216172.P18281473485160463027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A115376 (2 * n + 2)) (A115375 (2 * n + 1))

end

end A216172.P18281473485160463027

namespace A216172

/-- `A115376(2*n+2)%A115375(2*n+1)` -/
def P18281473485160463027.Spec : Prop :=
  ∀ n, P18281473485160463027.a n = A216172 (n + 1)

end A216172

/-! ## A216172.P14130237839808208008

`∑[A165188(2*(n+1))]-A165188(2*(n+1))`
-/

namespace A216172.P14130237839808208008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165188 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A165188 (2 * (n + 1))

end

end A216172.P14130237839808208008

namespace A216172

/-- `∑[A165188(2*(n+1))]-A165188(2*(n+1))` -/
def P14130237839808208008.Spec : Prop :=
  ∀ n, P14130237839808208008.a n = A216172 (n + 1)

end A216172

/-! ## A216172.P13274301722442940389

`A210631(2*n+9)`
-/

namespace A216172.P13274301722442940389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210631 (2 * n + 9)

end

end A216172.P13274301722442940389

namespace A216172

/-- `A210631(2*n+9)` -/
def P13274301722442940389.Spec : Prop :=
  ∀ n, P13274301722442940389.a n = A216172 (n + 1)

end A216172

/-! ## A216172.P5694949521508844259

`floor((C(record[A347633(n+1)]+1, 2)+1)/9)`
-/

namespace A216172.P5694949521508844259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347633 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1).toNat 2 + 1 : ℚ) / 9⌋

end

end A216172.P5694949521508844259

namespace A216172

/-- `floor((C(record[A347633(n+1)]+1, 2)+1)/9)` -/
def P5694949521508844259.Spec : Prop :=
  ∀ n, P5694949521508844259.a n = A216172 (n + 1)

end A216172

/-!
# A216173: Number of all possible tetrahedra of any size and orientation, formed when intersecting the original regular tetrahedron by planes parallel to its sides and dividing its edges into n equal parts.

The programs for A216173, the canonical program `A216173.P1512218337134807179` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216173 has offset 1).

The definition of A216173 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216173.P9483494649852870001

`ogf((1+x+2x^2)/(1-4x+6x^2-5x^3+5x^4-6x^5+4x^6-x^7))`
-/

namespace A216173.P9483494649852870001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2] [1, -4, 6, -5, 5, -6, 4, -1] n

end

end A216173.P9483494649852870001

namespace A216173

/-- `ogf((1+x+2x^2)/(1-4x+6x^2-5x^3+5x^4-6x^5+4x^6-x^7))` -/
def P9483494649852870001.Spec : Prop :=
  ∀ n, P9483494649852870001.a n = A216173 (n + 1)

end A216173

/-! ## A216173.P4080812243584532438

`1/18*(1-(-1)^((n+1)%3)+3*(n+1)+7*(n+1)²+5*(n+1)^3+(n+1)^4)`
-/

namespace A216173.P4080812243584532438
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 18 * (1 - (-1) ^ ((n + 1) % 3) + (3 * (n + 1) : ℤ) + (7 * (n + 1) ^ 2 : ℤ) + (5 * (n + 1) ^ 3 : ℤ) + ((n + 1) ^ 4 : ℤ) : ℚ)

end

end A216173.P4080812243584532438

namespace A216173

/-- `1/18*(1-(-1)^((n+1)%3)+3*(n+1)+7*(n+1)²+5*(n+1)^3+(n+1)^4)` -/
def P4080812243584532438.Spec : Prop :=
  ∀ n, P4080812243584532438.a n = (A216173 (n + 1) : ℚ)

end A216173

/-! ## A216173.P1512218337134807179

`A000332(n+4)+A216172(n+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A216173

/-- `A000332(n+4)+A216172(n+1)` -/
def P1512218337134807179.Spec : Prop :=
  ∀ n, P1512218337134807179.a n = A216173 (n + 1)

theorem P1512218337134807179.correct : P1512218337134807179.Spec := by
  intro n
  simp only [A216173, Nat.add_sub_cancel]

end A216173

/-! ## A216173.P6374771027265904452

`∑[∑[∑[∑[(n%3)!]]]]`
-/

namespace A216173.P6374771027265904452
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n % 3)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216173.P6374771027265904452

namespace A216173

/-- `∑[∑[∑[∑[(n%3)!]]]]` -/
def P6374771027265904452.Spec : Prop :=
  ∀ n, (P6374771027265904452.a n : ℤ) = A216173 (n + 1)

end A216173

/-! ## A216173.P15975859057465216977

`∑[∑[∑[floor(4*(n+1)/3)]]]`
-/

namespace A216173.P15975859057465216977
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊4 * ((n + 1 : ℚ) / 3)⌋

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216173.P15975859057465216977

namespace A216173

/-- `∑[∑[∑[floor(4*(n+1)/3)]]]` -/
def P15975859057465216977.Spec : Prop :=
  ∀ n, P15975859057465216977.a n = A216173 (n + 1)

end A216173

/-! ## A216173.P13296449811950818678

`∑[∑[∑[a(n-3)+4]]]` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A216173.P13296449811950818678
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n f3 =>
  f3 (n - 3) + 4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216173.P13296449811950818678

namespace A216173

/-- `∑[∑[∑[a(n-3)+4]]]` -/
def P13296449811950818678.Spec : Prop :=
  ∀ n, (P13296449811950818678.a n : ℤ) = A216173 (n + 1)

end A216173

/-! ## A216173.P11205766601595714254

`∑[∑[∑[∑[floor(a(n-3))]]]]` with `a(0)=1, a(1)=1, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A216173.P11205766601595714254
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n f4 =>
  f4 (n - 3)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216173.P11205766601595714254

namespace A216173

/-- `∑[∑[∑[∑[floor(a(n-3))]]]]` -/
def P11205766601595714254.Spec : Prop :=
  ∀ n, (P11205766601595714254.a n : ℤ) = A216173 (n + 1)

end A216173

/-! ## A216173.P5663235873419552625

`∑[∑[∑[∑[a(n-3)^a(n-1)]]]]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A216173.P5663235873419552625
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n f4 =>
  f4 (n - 3) ^ f4 (n - 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216173.P5663235873419552625

namespace A216173

/-- `∑[∑[∑[∑[a(n-3)^a(n-1)]]]]` -/
def P5663235873419552625.Spec : Prop :=
  ∀ n, (P5663235873419552625.a n : ℤ) = A216173 (n + 1)

end A216173

/-! ## A216173.P3978342923540688063

`A092498(n)+a(n-1)` with `a(0)=1`
-/

namespace A216173.P3978342923540688063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A092498 n + a (n - 1)

end

end A216173.P3978342923540688063

namespace A216173

/-- `A092498(n)+a(n-1)` -/
def P3978342923540688063.Spec : Prop :=
  ∀ n, P3978342923540688063.a n = A216173 (n + 1)

end A216173

/-! ## A216173.P5851250927958510429

`∑[A000969(n)]+a(n-1)` with `a(0)=1`
-/

namespace A216173.P5851250927958510429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000969 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1)

end

end A216173.P5851250927958510429

namespace A216173

/-- `∑[A000969(n)]+a(n-1)` -/
def P5851250927958510429.Spec : Prop :=
  ∀ n, P5851250927958510429.a n = A216173 (n + 1)

end A216173

/-! ## A216173.P8715259246576468486

`A238702(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A216173.P8715259246576468486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A238702 (n + 1) - a (n - 1)

end

end A216173.P8715259246576468486

namespace A216173

/-- `A238702(n+1)-a(n-1)` -/
def P8715259246576468486.Spec : Prop :=
  ∀ n, P8715259246576468486.a n = A216173 (n + 1)

end A216173

/-! ## A216173.P15054277916224049435

`A216172(n+1)+A176145(n+4)-A117662(n+1)`
-/

namespace A216173.P15054277916224049435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216172 (n + 1) + (A176145 (n + 4) - A117662 (n + 1))

end

end A216173.P15054277916224049435

namespace A216173

/-- `A216172(n+1)+A176145(n+4)-A117662(n+1)` -/
def P15054277916224049435.Spec : Prop :=
  ∀ n, P15054277916224049435.a n = A216173 (n + 1)

end A216173

/-! ## A216173.P49657393353454966

`A216172(n+1)+A211380(n+4)-A211381(n+4)`
-/

namespace A216173.P49657393353454966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216172 (n + 1) + (A211380 (n + 4) - A211381 (n + 4))

end

end A216173.P49657393353454966

namespace A216173

/-- `A216172(n+1)+A211380(n+4)-A211381(n+4)` -/
def P49657393353454966.Spec : Prop :=
  ∀ n, P49657393353454966.a n = A216173 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P49657393353454966.correct : P49657393353454966.Spec := by
  intro n
  simp only [A216173, Nat.add_sub_cancel, A216173.P49657393353454966.a, A216173.P1512218337134807179.a, A000332, A000332.P5946310388023661265.a, A211380, A211380.P10347912893481084075.a, A211381, A211381.P2497063138568768857.a, A216172, A216172.P10107018854047336257.a, A176145, A176145.P8711913731725986993.a, A211379, A211379.P867255150479231691.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A216173

/-! ## A216173.P2202477170153342125

`A000601(2*n)+a(n-1)` with `a(0)=1`
-/

namespace A216173.P2202477170153342125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000601 (2 * n) + a (n - 1)

end

end A216173.P2202477170153342125

namespace A216173

/-- `A000601(2*n)+a(n-1)` -/
def P2202477170153342125.Spec : Prop :=
  ∀ n, P2202477170153342125.a n = A216173 (n + 1)

end A216173

/-! ## A216173.P2986516195429707392

`A097701(2*n)`
-/

namespace A216173.P2986516195429707392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097701 (2 * n)

end

end A216173.P2986516195429707392

namespace A216173

/-- `A097701(2*n)` -/
def P2986516195429707392.Spec : Prop :=
  ∀ n, P2986516195429707392.a n = A216173 (n + 1)

end A216173

/-! ## A216173.P15641393875099374727

`A006918(2*n+1)+∑[∑[A130518(2*n)]]`
-/

namespace A216173.P15641393875099374727
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 (2 * n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216173.P15641393875099374727

namespace A216173

/-- `A006918(2*n+1)+∑[∑[A130518(2*n)]]` -/
def P15641393875099374727.Spec : Prop :=
  ∀ n, P15641393875099374727.a n = A216173 (n + 1)

end A216173

/-! ## A216173.P15736232232931998874

`A053307(2*n+1)+∑[∑[A130518(2*n)]]`
-/

namespace A216173.P15736232232931998874
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053307 (2 * n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216173.P15736232232931998874

namespace A216173

/-- `A053307(2*n+1)+∑[∑[A130518(2*n)]]` -/
def P15736232232931998874.Spec : Prop :=
  ∀ n, P15736232232931998874.a n = A216173 (n + 1)

end A216173

/-! ## A216173.P10636961190444665869

`A115270(4*n)`
-/

namespace A216173.P10636961190444665869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115270 (4 * n)

end

end A216173.P10636961190444665869

namespace A216173

/-- `A115270(4*n)` -/
def P10636961190444665869.Spec : Prop :=
  ∀ n, P10636961190444665869.a n = A216173 (n + 1)

end A216173

/-!
# A216174: Number of Schroeder n-paths with no flat steps at ground level and equally spaced returns.

The programs for A216174, there is no canonical definition to state claims against.
-/

/-! ## A216174.P9777962378801086778

`or(A081562(n), A132224(A081562(n)))`
-/

namespace A216174.P9777962378801086778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A081562 n) (A132224 (A081562 n).toNat)

end

end A216174.P9777962378801086778

/-! ## A216174.P305609545072525704

`or(A081562(n), A170974(A077999(n)))`
-/

namespace A216174.P305609545072525704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A081562 n) (A170974 (A077999 n).toNat)

end

end A216174.P305609545072525704

/-! ## A216174.P17663827653667593065

`A299478(A032256(n+2))`
-/

namespace A216174.P17663827653667593065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299478 (A032256 (n + 2)).toNat

end

end A216174.P17663827653667593065

/-!
# A216175: Number of all polyhedra (tetrahedra of any orientation and octahedra) of any size, formed when intersecting a regular tetrahedron by planes parallel to its sides and dividing its edges into n equal parts.

The programs for A216175, the canonical program `A216175.P8214070435478218039` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216175 has offset 1).

The definition of A216175 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216175.P8214070435478218039

`ogf((1+3x+4x^2+3x^3)/(1-3x+2x^2+x^3-x^5-2x^6+3x^7-x^8))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216175

/-- `ogf((1+3x+4x^2+3x^3)/(1-3x+2x^2+x^3-x^5-2x^6+3x^7-x^8))` -/
def P8214070435478218039.Spec : Prop :=
  ∀ n, P8214070435478218039.a n = A216175 (n + 1)

theorem P8214070435478218039.correct : P8214070435478218039.Spec := by
  intro n
  simp only [A216175, Nat.add_sub_cancel]

end A216175

/-! ## A216175.P1653521909649373928

`∑[∑[∑[A106252(1+n)]]]`
-/

namespace A216175.P1653521909649373928
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106252 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216175.P1653521909649373928

namespace A216175

/-- `∑[∑[∑[A106252(1+n)]]]` -/
def P1653521909649373928.Spec : Prop :=
  ∀ n, P1653521909649373928.a n = A216175 (n + 1)

end A216175

/-! ## A216175.P6954050772063516081

`∑[A173196(1+n)+A092498(n)]`
-/

namespace A216175.P6954050772063516081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173196 (1 + n) + A092498 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216175.P6954050772063516081

namespace A216175

/-- `∑[A173196(1+n)+A092498(n)]` -/
def P6954050772063516081.Spec : Prop :=
  ∀ n, P6954050772063516081.a n = A216175 (n + 1)

end A216175

/-! ## A216175.P10885911245382899742

`A216172(n+1)+A070893(n+1)`
-/

namespace A216175.P10885911245382899742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216172 (n + 1) + A070893 (n + 1)

end

end A216175.P10885911245382899742

namespace A216175

/-- `A216172(n+1)+A070893(n+1)` -/
def P10885911245382899742.Spec : Prop :=
  ∀ n, P10885911245382899742.a n = A216175 (n + 1)

end A216175

/-! ## A216175.P5900720766118764565

`∑[∑[A002620(n+1)+A000969(n)]]`
-/

namespace A216175.P5900720766118764565
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (n + 1) + A000969 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216175.P5900720766118764565

namespace A216175

/-- `∑[∑[A002620(n+1)+A000969(n)]]` -/
def P5900720766118764565.Spec : Prop :=
  ∀ n, P5900720766118764565.a n = A216175 (n + 1)

end A216175

/-! ## A216175.P3676844220242415220

`∑[∑[∑[A049625(n+1)-1]]]`
-/

namespace A216175.P3676844220242415220
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049625 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216175.P3676844220242415220

namespace A216175

/-- `∑[∑[∑[A049625(n+1)-1]]]` -/
def P3676844220242415220.Spec : Prop :=
  ∀ n, P3676844220242415220.a n = A216175 (n + 1)

end A216175

/-! ## A216175.P11255257501898114654

`∑[∑[∑[A063208(n+2)+n]]]`
-/

namespace A216175.P11255257501898114654
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063208 (n + 2) + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216175.P11255257501898114654

namespace A216175

/-- `∑[∑[∑[A063208(n+2)+n]]]` -/
def P11255257501898114654.Spec : Prop :=
  ∀ n, P11255257501898114654.a n = A216175 (n + 1)

end A216175

/-! ## A216175.P508902385663709107

`∑[A000601(2*n)+∑[A002620(n+1)]]`
-/

namespace A216175.P508902385663709107
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000601 (2 * n) + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216175.P508902385663709107

namespace A216175

/-- `∑[A000601(2*n)+∑[A002620(n+1)]]` -/
def P508902385663709107.Spec : Prop :=
  ∀ n, P508902385663709107.a n = A216175 (n + 1)

end A216175

/-! ## A216175.P7336331718863334172

`∑[∑[A002620(n+1)+A001840(2*n+1)]]`
-/

namespace A216175.P7336331718863334172
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (n + 1) + A001840 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216175.P7336331718863334172

namespace A216175

/-- `∑[∑[A002620(n+1)+A001840(2*n+1)]]` -/
def P7336331718863334172.Spec : Prop :=
  ∀ n, P7336331718863334172.a n = A216175 (n + 1)

end A216175

/-!
# A216176: Inner product of the Zeckendorf binary representation of n and its reverse.

The programs for A216176, the canonical program `A216176.P2544016362055679949` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216176 has offset 1).

The definition of A216176 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 842 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216176.P2544016362055679949

`A159780(∑[A129761(n)])`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A216176

/-- `A159780(∑[A129761(n)])` -/
def P2544016362055679949.Spec : Prop :=
  ∀ n, P2544016362055679949.a n = A216176 (n + 1)

theorem P2544016362055679949.correct : P2544016362055679949.Spec := by
  intro n
  simp only [A216176, Nat.add_sub_cancel]

end A216176

/-! ## A216176.P11914528681920813299

`A000120(A003714(n+1))-A095734(n+1)`
-/

namespace A216176.P11914528681920813299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A003714 (n + 1)).toNat - A095734 (n + 1)

end

end A216176.P11914528681920813299

namespace A216176

/-- `A000120(A003714(n+1))-A095734(n+1)` -/
def P11914528681920813299.Spec : Prop :=
  ∀ n, P11914528681920813299.a n = A216176 (n + 1)

end A216176

/-! ## A216176.P14555110751427803399

`A275342(A061535(n+2))`
-/

namespace A216176.P14555110751427803399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275342 (A061535 (n + 2)).toNat

end

end A216176.P14555110751427803399

namespace A216176

/-- `A275342(A061535(n+2))` -/
def P14555110751427803399.Spec : Prop :=
  ∀ n, P14555110751427803399.a n = A216176 (n + 1)

end A216176

/-!
# A216177: Primes p=prime(i) of level (1,4), i.e., such that A118534(i) = prime(i-4).

The programs for A216177, there is no canonical definition to state claims against.
-/

/-! ## A216177.P16443633317919064023

`∩[A074982(n+1), A098032(n+1)]`
-/

namespace A216177.P16443633317919064023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074982 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098032 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216177.P16443633317919064023

/-!
# A216178: Period 4: repeat [4, 1, 0, -3].

The programs for A216178, the canonical program `A216178.P13197687666330955064` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216178 has offset 0).

The definition of A216178 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A216178.anchor (n : ℕ) : A216178 n = [4, 1, 0, -3].getD (n % 4) 0` in `Proof.A216.A216178`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A216178.P13197687666330955064

`ogf((4+x-3x^3)/(1-x^4))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216178

/-- `ogf((4+x-3x^3)/(1-x^4))` -/
def P13197687666330955064.Spec : Prop :=
  ∀ n, P13197687666330955064.a n = A216178 n

theorem P13197687666330955064.correct : P13197687666330955064.Spec := by
  intro n
  simp only [A216178]

end A216178

/-!
# A216179: a(n) = 10^n + 3.

The programs for A216179, the canonical program `A216179.P6172652376279185942` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216179 has offset 1).

The definition of A216179 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10^(n+1)+3` (program `A216179.P6172652376279185942`, by `A216179.P6172652376279185942.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A216179.P6172652376279185942

`10^(n+1)+3`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216179

/-- `10^(n+1)+3` -/
def P6172652376279185942.Spec : Prop :=
  ∀ n, (P6172652376279185942.a n : ℤ) = A216179 (n + 1)

theorem P6172652376279185942.correct : P6172652376279185942.Spec := by
  intro n
  simp only [A216179, Nat.add_sub_cancel]

end A216179

/-! ## A216179.P12272434932532873688

`ogf((13-40x)/(1-11x+10x^2))`
-/

namespace A216179.P12272434932532873688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [13, -40] [1, -11, 10] n

end

end A216179.P12272434932532873688

namespace A216179

/-- `ogf((13-40x)/(1-11x+10x^2))` -/
def P12272434932532873688.Spec : Prop :=
  ∀ n, P12272434932532873688.a n = A216179 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12272434932532873688.correct : P12272434932532873688.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216179, Nat.add_sub_cancel, A216179.P12272434932532873688.a, A216179.P6172652376279185942.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A216179

/-! ## A216179.P6923318662870370707

`10*a(n-1)-27` with `a(0)=13`
-/

namespace A216179.P6923318662870370707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [13] fun n a =>
  10 * a (n - 1) - 27

end

end A216179.P6923318662870370707

namespace A216179

/-- `10*a(n-1)-27` -/
def P6923318662870370707.Spec : Prop :=
  ∀ n, P6923318662870370707.a n = A216179 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P6923318662870370707.correct : P6923318662870370707.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A216179, Nat.add_sub_cancel, A216179.P6923318662870370707.a, A216179.P6172652376279185942.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A216179, Nat.add_sub_cancel, A216179.P6923318662870370707.a, A216179.P6172652376279185942.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A216179

/-! ## A216179.P13865199976395779683

`or(1, A133384(n))`
-/

namespace A216179.P13865199976395779683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A133384 n)

end

end A216179.P13865199976395779683

namespace A216179

/-- `or(1, A133384(n))` -/
def P13865199976395779683.Spec : Prop :=
  ∀ n, P13865199976395779683.a n = A216179 (n + 1)

end A216179

/-! ## A216179.P10079725937001851540

`A088265(4*n+2)`
-/

namespace A216179.P10079725937001851540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088265 (4 * n + 2)

end

end A216179.P10079725937001851540

namespace A216179

/-- `A088265(4*n+2)` -/
def P10079725937001851540.Spec : Prop :=
  ∀ n, P10079725937001851540.a n = A216179 (n + 1)

end A216179

/-! ## A216179.P13513887705518209382

`or(1, 2*A199685(n))`
-/

namespace A216179.P13513887705518209382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (2 * A199685 n)

end

end A216179.P13513887705518209382

namespace A216179

/-- `or(1, 2*A199685(n))` -/
def P13513887705518209382.Spec : Prop :=
  ∀ n, P13513887705518209382.a n = A216179 (n + 1)

end A216179

/-! ## A216179.P4771165017758814858

`or(1, 6*A126109(n))`
-/

namespace A216179.P4771165017758814858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (6 * A126109 n)

end

end A216179.P4771165017758814858

namespace A216179

/-- `or(1, 6*A126109(n))` -/
def P4771165017758814858.Spec : Prop :=
  ∀ n, P4771165017758814858.a n = A216179 (n + 1)

end A216179

/-! ## A216179.P9599533404040526188

`or(1, A011557(n+1)+2)`
-/

namespace A216179.P9599533404040526188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A011557 (n + 1) + 2)

end

end A216179.P9599533404040526188

namespace A216179

/-- `or(1, A011557(n+1)+2)` -/
def P9599533404040526188.Spec : Prop :=
  ∀ n, P9599533404040526188.a n = A216179 (n + 1)

end A216179

/-! ## A216179.P326381750125222678

`or(1, A178500(n+1)+2)`
-/

namespace A216179.P326381750125222678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A178500 (n + 1) + 2)

end

end A216179.P326381750125222678

namespace A216179

/-- `or(1, A178500(n+1)+2)` -/
def P326381750125222678.Spec : Prop :=
  ∀ n, P326381750125222678.a n = A216179 (n + 1)

end A216179

/-! ## A216179.P9004068222106196189

`or(1, A002283(n+1)+3)`
-/

namespace A216179.P9004068222106196189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A002283 (n + 1) + 3)

end

end A216179.P9004068222106196189

namespace A216179

/-- `or(1, A002283(n+1)+3)` -/
def P9004068222106196189.Spec : Prop :=
  ∀ n, P9004068222106196189.a n = A216179 (n + 1)

end A216179

/-!
# A216182: Riordan array ((1+x)/(1-x)^2, x(1+x)^2/(1-x)^2).

The programs for A216182, the canonical program `A216182.P7538114919619835934` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216182 has offset 0).

The definition of A216182 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2485 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216182.P12680990615558197956

`A008288((A214604(n+1)+1)/2+row(n))`
-/

namespace A216182.P12680990615558197956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008288 (SequenceMachineLib.roundAway ((A214604 (n + 1) + 1 : ℚ) / 2 + (SequenceMachineLib.triRow n : ℚ))).toNat

end

end A216182.P12680990615558197956

namespace A216182

/-- `A008288((A214604(n+1)+1)/2+row(n))` -/
def P12680990615558197956.Spec : Prop :=
  ∀ n, P12680990615558197956.a n = A216182 n

end A216182

/-! ## A216182.P7538114919619835934

`A112743(A185869(1+n))`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A216182

/-- `A112743(A185869(1+n))` -/
def P7538114919619835934.Spec : Prop :=
  ∀ n, P7538114919619835934.a n = A216182 n

theorem P7538114919619835934.correct : P7538114919619835934.Spec := by
  intro n
  simp only [A216182]

end A216182

/-! ## A216182.P7542119199541069134

`A140750(A361975(n+1))`
-/

namespace A216182.P7542119199541069134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140750 (A361975 (n + 1)).toNat

end

end A216182.P7542119199541069134

namespace A216182

/-- `A140750(A361975(n+1))` -/
def P7542119199541069134.Spec : Prop :=
  ∀ n, P7542119199541069134.a n = A216182 n

end A216182

/-!
# A216183: Numbers m such that A059514(m) = 0.

The programs for A216183, there is no canonical definition to state claims against.
-/

/-! ## A216183.P15430839776822780235

`eq[0, A059514(n+1)]+1`
-/

namespace A216183.P15430839776822780235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059514 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A216183.P15430839776822780235

/-! ## A216183.P12976519288851100555

`A063660(eq[0, A059514(n+1)])`
-/

namespace A216183.P12976519288851100555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063660 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A216183.P12976519288851100555

/-! ## A216183.P868479055392806104

`A153152(eq[0, A059514(n+1)])`
-/

namespace A216183.P868479055392806104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A216183.P868479055392806104

/-! ## A216183.P14712544047939686751

`eq[0, A059514(A000007(n)+n)]`
-/

namespace A216183.P14712544047939686751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059514 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216183.P14712544047939686751

/-! ## A216183.P17108044321774786960

`eq[0, A059514(A233583(n+1))]`
-/

namespace A216183.P17108044321774786960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059514 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216183.P17108044321774786960

/-!
# A216185: a(n) is the smallest odd number k with GCD(k,n)=1 such that all the powers of 2 mod k are distinct from n mod k, or 0 if n is a power of 2.

The programs for A216185, there is no canonical definition to state claims against.
-/

/-! ## A216185.P18023103405225793579

`A316553(A037284(n+2)+1)`
-/

namespace A216185.P18023103405225793579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316553 (A037284 (n + 2) + 1).toNat

end

end A216185.P18023103405225793579

/-!
# A216187: Number of labeled rooted trees on n nodes such that each internal node has an odd number of children.

The programs for A216187, there is no canonical definition to state claims against.
-/

/-! ## A216187.P106810442488496931

`n*A162653(abs(1-n))`
-/

namespace A216187.P106810442488496931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A162653 |1 - (n : ℤ)|.toNat

end

end A216187.P106810442488496931

/-! ## A216187.P9809439844116641081

`n*A003602(A112934(n))`
-/

namespace A216187.P9809439844116641081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A003602 (A112934 n).toNat

end

end A216187.P9809439844116641081

/-! ## A216187.P4789744820131474549

`n*A003602(A113143(∑[n+3]))`
-/

namespace A216187.P4789744820131474549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A003602 (A113143 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A216187.P4789744820131474549

/-!
# A216188: Number of unordered pairs of anagrammatic (positive) integers adding to n.

The programs for A216188, there is no canonical definition to state claims against.
-/

/-! ## A216188.P738168721200850733

`ceil(A331218(1+n)/2)`
-/

namespace A216188.P738168721200850733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A331218 (1 + n) : ℚ) / 2⌉

end

end A216188.P738168721200850733

/-! ## A216188.P7388383638732039204

`A110654(A331218(1+n))`
-/

namespace A216188.P7388383638732039204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A331218 (1 + n)).toNat

end

end A216188.P7388383638732039204

/-! ## A216188.P8224711532649490967

`A004526(A331218(1+n)+1)`
-/

namespace A216188.P8224711532649490967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A331218 (1 + n) + 1).toNat

end

end A216188.P8224711532649490967

/-! ## A216188.P8642708945675575720

`A123108(A331218(n+1)+1)`
-/

namespace A216188.P8642708945675575720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A331218 (n + 1) + 1).toNat

end

end A216188.P8642708945675575720

/-! ## A216188.P6943019354543222468

`A008619(A331218(n+1)+1)-1`
-/

namespace A216188.P6943019354543222468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A331218 (n + 1) + 1).toNat - 1

end

end A216188.P6943019354543222468

/-! ## A216188.P237469077259065557

`val(A038754(A331218(n+1)+1), 3)`
-/

namespace A216188.P237469077259065557
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A038754 (A331218 (n + 1) + 1).toNat).toNat 3

end

end A216188.P237469077259065557

/-! ## A216188.P1793408347812580573

`(A331218(n+1)+A059841(n+1))/2`
-/

namespace A216188.P1793408347812580573
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331218 (n + 1) + A059841 (n + 1) : ℚ) / 2

end

end A216188.P1793408347812580573

/-! ## A216188.P11222975784230656765

`∑{e}[A016116(A331218(n+1)+1), #]`
-/

namespace A216188.P11222975784230656765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (A331218 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A216188.P11222975784230656765

/-! ## A216188.P15901145543063191544

`A200748(n)%A008619(A331218(n+1)+1)`
-/

namespace A216188.P15901145543063191544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A200748 n) (A008619 (A331218 (n + 1) + 1).toNat)

end

end A216188.P15901145543063191544

/-! ## A216188.P12326453251840257640

`A348213(A371443(n+1))`
-/

namespace A216188.P12326453251840257640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348213 (A371443 (n + 1)).toNat

end

end A216188.P12326453251840257640

/-!
# A216189: Numbers n whose odd Collatz steps (except for 1) are all primes.

The programs for A216189, there is no canonical definition to state claims against.
-/

/-! ## A216189.P7264633053315232326

`eq[A026492(A274741(n)), A135136(n)]`
-/

namespace A216189.P7264633053315232326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026492 (A274741 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135136 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216189.P7264633053315232326

/-! ## A216189.P7890821962276165238

`eq[A135136(n), A208673(A331562(n))]`
-/

namespace A216189.P7890821962276165238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135136 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208673 (A331562 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216189.P7890821962276165238

/-! ## A216189.P15526035154336747113

`eq[A137331(n), A208673(A331562(n))]`
-/

namespace A216189.P15526035154336747113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137331 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208673 (A331562 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216189.P15526035154336747113

/-! ## A216189.P9027262354710879880

`lt[A056239(n+1), A112966(A102377(n))]`
-/

namespace A216189.P9027262354710879880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112966 (A102377 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A216189.P9027262354710879880

/-! ## A216189.P10479130439883787696

`lt[A347270(n+1), A198197(A102376(n))]`
-/

namespace A216189.P10479130439883787696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347270 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198197 (A102376 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A216189.P10479130439883787696

/-!
# A216191: Triangle T read by rows: T(n,k) equals the Manhattan distance between n and k when integers are arranged in a spiral.

The programs for A216191, there is no canonical definition to state claims against.
-/

/-! ## A216191.P10888951719371588901

`A303536(A095859(n+1)%record[A107230(n)])`
-/

namespace A216191.P10888951719371588901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107230 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303536 (Int.tmod (A095859 (n + 1)) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))).toNat

end

end A216191.P10888951719371588901

/-! ## A216191.P11959288450182118012

`A001222((A140303(n)%A075935(n))%A273456(n))`
-/

namespace A216191.P11959288450182118012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.tmod (Int.tmod (A140303 n) (A075935 n)) (A273456 n)).toNat

end

end A216191.P11959288450182118012

/-! ## A216191.P11324053161330406091

`A303536(A095859(n+1))`
-/

namespace A216191.P11324053161330406091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303536 (A095859 (n + 1)).toNat

end

end A216191.P11324053161330406091

/-! ## A216191.P9592904558008978986

`A020639(A250336(n+1))%A004736(n+1)`
-/

namespace A216191.P9592904558008978986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020639 (A250336 (n + 1)).toNat) (A004736 (n + 1))

end

end A216191.P9592904558008978986

/-! ## A216191.P18415445305046012037

`A332202(A278882(n+1))`
-/

namespace A216191.P18415445305046012037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332202 (A278882 (n + 1)).toNat

end

end A216191.P18415445305046012037

/-!
# A216195: Abelian complexity function of the period-doubling sequence (A096268).

The programs for A216195, the canonical program `A216195.P5070679371522791591` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216195 has offset 1).

The definition of A216195 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216195.P5070679371522791591

`A007302(n+1)+1`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A216195

/-- `A007302(n+1)+1` -/
def P5070679371522791591.Spec : Prop :=
  ∀ n, P5070679371522791591.a n = A216195 (n + 1)

theorem P5070679371522791591.correct : P5070679371522791591.Spec := by
  intro n
  simp only [A216195, Nat.add_sub_cancel]

end A216195

/-! ## A216195.P16832425817581459757

`A280737(1+n)+2`
-/

namespace A216195.P16832425817581459757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280737 (1 + n) + 2

end

end A216195.P16832425817581459757

namespace A216195

/-- `A280737(1+n)+2` -/
def P16832425817581459757.Spec : Prop :=
  ∀ n, P16832425817581459757.a n = A216195 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16832425817581459757.correct : P16832425817581459757.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216195] [A216195.P16832425817581459757.a, A216195.P5070679371522791591.a] [A007302, A007302.P9391695390720510300.a, A280737, A280737.P4532675294742488203.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a]

end A216195

/-! ## A216195.P17646986956482557644

`∑[1-A101660(n)]+1`
-/

namespace A216195.P17646986956482557644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A101660 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A216195.P17646986956482557644

namespace A216195

/-- `∑[1-A101660(n)]+1` -/
def P17646986956482557644.Spec : Prop :=
  ∀ n, P17646986956482557644.a n = A216195 (n + 1)

end A216195

/-! ## A216195.P7600046704864907701

`A085423(n+1)+1-A057526(n+1)`
-/

namespace A216195.P7600046704864907701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085423 (n + 1) + (1 - A057526 (n + 1))

end

end A216195.P7600046704864907701

namespace A216195

/-- `A085423(n+1)+1-A057526(n+1)` -/
def P7600046704864907701.Spec : Prop :=
  ∀ n, P7600046704864907701.a n = A216195 (n + 1)

end A216195

/-! ## A216195.P3714996611167751831

`log2(A380122(n+1))+1`
-/

namespace A216195.P3714996611167751831
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A380122 (n + 1) : ℝ) + 1

end

end A216195.P3714996611167751831

namespace A216195

/-- `log2(A380122(n+1))+1` -/
def P3714996611167751831.Spec : Prop :=
  ∀ n, P3714996611167751831.a n = (A216195 (n + 1) : ℝ)

end A216195

/-! ## A216195.P2284995111960943078

`A000005(A380122(n+1))`
-/

namespace A216195.P2284995111960943078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A380122 (n + 1)).toNat

end

end A216195.P2284995111960943078

namespace A216195

/-- `A000005(A380122(n+1))` -/
def P2284995111960943078.Spec : Prop :=
  ∀ n, P2284995111960943078.a n = A216195 (n + 1)

end A216195

/-! ## A216195.P9705396800096423199

`A000120(A184617(n+1))+1`
-/

namespace A216195.P9705396800096423199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A184617 (n + 1)).toNat + 1

end

end A216195.P9705396800096423199

namespace A216195

/-- `A000120(A184617(n+1))+1` -/
def P9705396800096423199.Spec : Prop :=
  ∀ n, P9705396800096423199.a n = A216195 (n + 1)

end A216195

/-! ## A216195.P8730794808442293077

`A329320(A005351(n+1))+1`
-/

namespace A216195.P8730794808442293077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329320 (A005351 (n + 1)).toNat + 1

end

end A216195.P8730794808442293077

namespace A216195

/-- `A329320(A005351(n+1))+1` -/
def P8730794808442293077.Spec : Prop :=
  ∀ n, P8730794808442293077.a n = A216195 (n + 1)

end A216195

/-! ## A216195.P8125043512054117221

`A070939(A301984(2*n+1)+1)`
-/

namespace A216195.P8125043512054117221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A301984 (2 * n + 1) + 1).toNat

end

end A216195.P8125043512054117221

namespace A216195

/-- `A070939(A301984(2*n+1)+1)` -/
def P8125043512054117221.Spec : Prop :=
  ∀ n, P8125043512054117221.a n = A216195 (n + 1)

end A216195

/-! ## A216195.P2671856868874672991

`A329320(A048724(n+1))+1`
-/

namespace A216195.P2671856868874672991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329320 (A048724 (n + 1)).toNat + 1

end

end A216195.P2671856868874672991

namespace A216195

/-- `A329320(A048724(n+1))+1` -/
def P2671856868874672991.Spec : Prop :=
  ∀ n, P2671856868874672991.a n = A216195 (n + 1)

end A216195

/-! ## A216195.P1271423204761915457

`A000120(xor(n, 3*(n+1))+2)`
-/

namespace A216195.P1271423204761915457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Nat.xor n (3 * (n + 1)) + 2)

end

end A216195.P1271423204761915457

namespace A216195

/-- `A000120(xor(n, 3*(n+1))+2)` -/
def P1271423204761915457.Spec : Prop :=
  ∀ n, P1271423204761915457.a n = A216195 (n + 1)

end A216195

/-! ## A216195.P1071399045739530647

`A081743(A178729(n+1))`
-/

namespace A216195.P1071399045739530647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081743 (A178729 (n + 1)).toNat

end

end A216195.P1071399045739530647

namespace A216195

/-- `A081743(A178729(n+1))` -/
def P1071399045739530647.Spec : Prop :=
  ∀ n, P1071399045739530647.a n = A216195 (n + 1)

end A216195

/-! ## A216195.P12967551064746210381

`A007302(A004767(n))`
-/

namespace A216195.P12967551064746210381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007302 (A004767 n).toNat

end

end A216195.P12967551064746210381

namespace A216195

/-- `A007302(A004767(n))` -/
def P12967551064746210381.Spec : Prop :=
  ∀ n, P12967551064746210381.a n = A216195 (n + 1)

end A216195

/-! ## A216195.P15167163453167525834

`A280737(A082285(n))`
-/

namespace A216195.P15167163453167525834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280737 (A082285 n).toNat

end

end A216195.P15167163453167525834

namespace A216195

/-- `A280737(A082285(n))` -/
def P15167163453167525834.Spec : Prop :=
  ∀ n, P15167163453167525834.a n = A216195 (n + 1)

end A216195

/-!
# A216197: Abelian complexity function of A064990.

The programs for A216197, there is no canonical definition to state claims against.
-/

/-! ## A216197.P8730632503841154481

`A119477(A343231(1+n)+1)`
-/

namespace A216197.P8730632503841154481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119477 (A343231 (1 + n) + 1).toNat

end

end A216197.P8730632503841154481

/-! ## A216197.P5626338760880656006

`A134023(n+1)+A064099(n)+1`
-/

namespace A216197.P5626338760880656006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134023 (n + 1) + (A064099 n + 1)

end

end A216197.P5626338760880656006

/-! ## A216197.P901544895484735511

`∑{digits}[A028373(2+n*3), A000188(#)]`
-/

namespace A216197.P901544895484735511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028373 (2 + n * 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000188 x).sum

end

end A216197.P901544895484735511

/-! ## A216197.P2379942472803667616

`∑{digits}[A107665(3*n+2), A006556(#)]`
-/

namespace A216197.P2379942472803667616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107665 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A006556 x).sum

end

end A216197.P2379942472803667616

/-! ## A216197.P631381620791408591

`∑{digits}[A107665(3*n+2), A025177(#)]`
-/

namespace A216197.P631381620791408591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107665 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A025177 x).sum

end

end A216197.P631381620791408591

/-! ## A216197.P5182264844468802204

`A134021(n+1)+A134023(n+1)+1`
-/

namespace A216197.P5182264844468802204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134021 (n + 1) + (A134023 (n + 1) + 1)

end

end A216197.P5182264844468802204

/-! ## A216197.P10614553338777679990

`A081604(2*(n+1))+A134023(n+1)+1`
-/

namespace A216197.P10614553338777679990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 (2 * (n + 1)) + (A134023 (n + 1) + 1)

end

end A216197.P10614553338777679990

/-! ## A216197.P3426995283422947958

`∑{digits}[A007932(A016789(n)), A007336(#)]`
-/

namespace A216197.P3426995283422947958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007932 (A016789 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A007336 x).sum

end

end A216197.P3426995283422947958

/-! ## A216197.P16503390614105063157

`A134023(n+1)+A064099(A016777(n))`
-/

namespace A216197.P16503390614105063157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134023 (n + 1) + A064099 (A016777 n).toNat

end

end A216197.P16503390614105063157

/-! ## A216197.P5147998046794425443

`A064099(n)+A062756(A132141(n+1))`
-/

namespace A216197.P5147998046794425443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064099 n + A062756 (A132141 (n + 1)).toNat

end

end A216197.P5147998046794425443

/-!
# A216198: Rounded area of squares and pentagons which arrange as successively circumscribing.

The programs for A216198, there is no canonical definition to state claims against.
-/

/-! ## A216198.P2581760962328976143

`A002024(A181532(n)+A067687(n))`
-/

namespace A216198.P2581760962328976143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A181532 n + A067687 n).toNat

end

end A216198.P2581760962328976143

/-! ## A216198.P13756165198115810024

`A003056(A339585(n+4)+A014540(n+1))`
-/

namespace A216198.P13756165198115810024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A339585 (n + 4) + A014540 (n + 1)).toNat

end

end A216198.P13756165198115810024

/-! ## A216198.P14169042290677045932

`A000194(A190667(n))`
-/

namespace A216198.P14169042290677045932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A190667 n).toNat

end

end A216198.P14169042290677045932

/-! ## A216198.P4646798896117448672

`A111651(A097550(n)+1)`
-/

namespace A216198.P4646798896117448672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111651 (A097550 n + 1).toNat

end

end A216198.P4646798896117448672

/-! ## A216198.P9704148373336866945

`A353866(Δ[A112088(n+1)])`
-/

namespace A216198.P9704148373336866945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112088 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353866 (f1 (n + 1) - f1 n).toNat

end

end A216198.P9704148373336866945

/-!
# A216199: Abelian complexity function of the ternary Thue-Morse word (A036577).

The programs for A216199, there is no canonical definition to state claims against.
-/

/-! ## A216199.P15024623349430908370

`A245186(2*n+3)/2`
-/

namespace A216199.P15024623349430908370
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A245186 (2 * n + 3) : ℚ) / 2

end

end A216199.P15024623349430908370

/-! ## A216199.P12996611844807479310

`A004525(A245186(2*n+3))`
-/

namespace A216199.P12996611844807479310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A245186 (2 * n + 3)).toNat

end

end A216199.P12996611844807479310

/-! ## A216199.P17840695173365080839

`A014682(A245186(2*(n+1)+1))`
-/

namespace A216199.P17840695173365080839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A245186 (2 * (n + 1) + 1)).toNat

end

end A216199.P17840695173365080839

/-! ## A216199.P16505246610725015489

`A008619(A245186(2*n+3)-1)`
-/

namespace A216199.P16505246610725015489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A245186 (2 * n + 3) - 1).toNat

end

end A216199.P16505246610725015489

