import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C023
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B004.C001
import Seq.B005.C000
import Seq.B006.C001
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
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
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A224600: Number of (n+2)X4 0..2 matrices with each 3X3 subblock idempotent.

The programs for A224600, the canonical program `A224600.P4897102698836144548` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224600 has offset 1).

The definition of A224600 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 591 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224600.P4897102698836144548

`ogf((178-262x-89x^2+58x^3+119x^4+179x^5-207x^6+18x^7+4x^8)/(1-3x+2x^2+x^3-x^4+x^5-2x^6+x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224600

/-- `ogf((178-262x-89x^2+58x^3+119x^4+179x^5-207x^6+18x^7+4x^8)/(1-3x+2x^2+x^3-x^4+x^5-2x^6+x^7))` -/
def P4897102698836144548.Spec : Prop :=
  ∀ n, P4897102698836144548.a n = A224600 (n + 1)

theorem P4897102698836144548.correct : P4897102698836144548.Spec := by
  intro n
  simp only [A224600, Nat.add_sub_cancel]

end A224600

/-! ## A224600.P4932351466048764644

`A224606(∑[1+n]+2)`
-/

namespace A224600.P4932351466048764644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224606 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A224600.P4932351466048764644

namespace A224600

/-- `A224606(∑[1+n]+2)` -/
def P4932351466048764644.Spec : Prop :=
  ∀ n, P4932351466048764644.a n = A224600 (n + 1)

end A224600

/-!
# A224601: Number of (n+2)X5 0..2 matrices with each 3X3 subblock idempotent.

The programs for A224601, the canonical program `A224601.P3578650077961311486` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224601 has offset 1).

The definition of A224601 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 589 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224601.P3578650077961311486

`ogf((297-817x+780x^2-616x^3+723x^4-433x^5+60x^6+5x^7)/(1-4x+6x^2-5x^3+4x^4-3x^5+x^6))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224601

/-- `ogf((297-817x+780x^2-616x^3+723x^4-433x^5+60x^6+5x^7)/(1-4x+6x^2-5x^3+4x^4-3x^5+x^6))` -/
def P3578650077961311486.Spec : Prop :=
  ∀ n, P3578650077961311486.a n = A224601 (n + 1)

theorem P3578650077961311486.correct : P3578650077961311486.Spec := by
  intro n
  simp only [A224601, Nat.add_sub_cancel]

end A224601

/-! ## A224601.P17926878837411385091

`A224606(∑[2+n]+4)`
-/

namespace A224601.P17926878837411385091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224606 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A224601.P17926878837411385091

namespace A224601

/-- `A224606(∑[2+n]+4)` -/
def P17926878837411385091.Spec : Prop :=
  ∀ n, P17926878837411385091.a n = A224601 (n + 1)

end A224601

/-!
# A224602: Number of (n+2) X 6 0..2 matrices with each 3 X 3 subblock idempotent.

The programs for A224602, there is no canonical definition to state claims against.
-/

/-! ## A224602.P12099217293095042114

`A224606(∑[n+3]+7)`
-/

namespace A224602.P12099217293095042114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224606 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A224602.P12099217293095042114

/-! ## A224602.P16773246625953959317

`record[A224606(A000217(abs(1-n)+1)+4)]`
-/

namespace A224602.P16773246625953959317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224606 (A000217 (|1 - (n : ℤ)| + 1).toNat + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224602.P16773246625953959317

/-!
# A224603: Number of (n+2) X 7 0..2 matrices with each 3 X 3 subblock idempotent.

The programs for A224603, there is no canonical definition to state claims against.
-/

/-! ## A224603.P10872699988505032906

`A224606(A374005(n+1))`
-/

namespace A224603.P10872699988505032906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224606 (A374005 (n + 1)).toNat

end

end A224603.P10872699988505032906

/-!
# A224604: Number of (n+2) X 8 0..2 matrices with each 3 X 3 subblock idempotent.

The programs for A224604, there is no canonical definition to state claims against.
-/

/-! ## A224604.P4380634442278980942

`A224606(C(n+7, 2)-n)`
-/

namespace A224604.P4380634442278980942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224606 (Nat.choose (n + 7) 2 - n)

end

end A224604.P4380634442278980942

/-!
# A224605: Number of (n+2) X 9 0..2 matrices with each 3 X 3 subblock idempotent.

The programs for A224605, there is no canonical definition to state claims against.
-/

/-! ## A224605.P10797257476119265918

`A224606(A374008(n+1))`
-/

namespace A224605.P10797257476119265918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224606 (A374008 (n + 1)).toNat

end

end A224605.P10797257476119265918

/-!
# A224607: a(n) = A219331(n^2).

The programs for A224607, there is no canonical definition to state claims against.
-/

/-! ## A224607.P501901409584140469

`A219331((n+1)²)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A224607.P501901409584140469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219331 ((n + 1) ^ 2)

end

end A224607.P501901409584140469

/-! ## A224607.P15157144370622537772

`record[A219331(A000174(n)²)]`
-/

namespace A224607.P15157144370622537772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219331 (A000174 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224607.P15157144370622537772

/-! ## A224607.P14773046435736479394

`record[A219331(A067595(n)²)]`
-/

namespace A224607.P14773046435736479394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219331 (A067595 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224607.P14773046435736479394

/-! ## A224607.P4340736147490537723

`record[A219331(A133310(n)²)]`
-/

namespace A224607.P4340736147490537723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219331 (A133310 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224607.P4340736147490537723

/-! ## A224607.P13260645362660877906

`record[A219331(A157128(n)²)]`
-/

namespace A224607.P13260645362660877906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219331 (A157128 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224607.P13260645362660877906

/-!
# A224608: G.f.: exp( Sum_{n>=1} A219331(n^2)*x^n/n ).

The programs for A224608, there is no canonical definition to state claims against.
-/

/-! ## A224608.P16273542432685116917

`A218965(A001465(n))+A218919(n)`
-/

namespace A224608.P16273542432685116917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218965 (A001465 n).toNat + A218919 n

end

end A224608.P16273542432685116917

/-! ## A224608.P16846796045181976380

`A393095(n)+A382065(A393074(n))`
-/

namespace A224608.P16846796045181976380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393095 n + A382065 (A393074 n).toNat

end

end A224608.P16846796045181976380

/-!
# A224609: Smallest j such that 2*j*prime(n)^3-1 is prime.

The programs for A224609, there is no canonical definition to state claims against.
-/

/-! ## A224609.P14857952976564428513

`A001281(A238848(p?[A072229(n)]))`
-/

namespace A224609.P14857952976564428513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072229 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A238848 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat).toNat

end

end A224609.P14857952976564428513

/-!
# A224610: Smallest j such that j*2*prime(n)^3-1 and j*2*prime(n)*q^2-1 are prime.

The programs for A224610, there is no canonical definition to state claims against.
-/

/-! ## A224610.P4093426340320078801

`A285514(A087299(n))`
-/

namespace A224610.P4093426340320078801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285514 (A087299 n).toNat

end

end A224610.P4093426340320078801

/-! ## A224610.P11990049560173397425

`A141256(A222050(n)+8)`
-/

namespace A224610.P11990049560173397425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141256 (A222050 n + 8).toNat

end

end A224610.P11990049560173397425

/-!
# A224613: a(n) = sigma(6*n).

The programs for A224613, the canonical program `A224613.P5083964264052453916` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224613 has offset 1).

The definition of A224613 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(6*(n+1))` (program `A224613.P5083964264052453916`, by `A224613.P5083964264052453916.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A224613.P5083964264052453916

`A000203(6*(n+1))`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A224613

/-- `A000203(6*(n+1))` -/
def P5083964264052453916.Spec : Prop :=
  ∀ n, P5083964264052453916.a n = A224613 (n + 1)

theorem P5083964264052453916.correct : P5083964264052453916.Spec := by
  intro n
  simp only [A224613, Nat.add_sub_cancel]

end A224613

/-! ## A224613.P6370864367853952566

`∑{d}[6*(1+n), #]`
-/

namespace A224613.P6370864367853952566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A224613.P6370864367853952566

namespace A224613

/-- `∑{d}[6*(1+n), #]` -/
def P6370864367853952566.Spec : Prop :=
  ∀ n, (P6370864367853952566.a n : ℤ) = A224613 (n + 1)

end A224613

/-! ## A224613.P14105749763262347525

`A062731(3*(1+n))`
-/

namespace A224613.P14105749763262347525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062731 (3 * (1 + n))

end

end A224613.P14105749763262347525

namespace A224613

/-- `A062731(3*(1+n))` -/
def P14105749763262347525.Spec : Prop :=
  ∀ n, P14105749763262347525.a n = A224613 (n + 1)

end A224613

/-! ## A224613.P11578018911240442211

`A144613(2*(1+n))`
-/

namespace A224613.P11578018911240442211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144613 (2 * (1 + n))

end

end A224613.P11578018911240442211

namespace A224613

/-- `A144613(2*(1+n))` -/
def P11578018911240442211.Spec : Prop :=
  ∀ n, P11578018911240442211.a n = A224613 (n + 1)

end A224613

/-! ## A224613.P15059625702666745970

`A046913(2*(n+1))*A088838(n+1)`
-/

namespace A224613.P15059625702666745970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046913 (2 * (n + 1)) * A088838 (n + 1)

end

end A224613.P15059625702666745970

namespace A224613

/-- `A046913(2*(n+1))*A088838(n+1)` -/
def P15059625702666745970.Spec : Prop :=
  ∀ n, P15059625702666745970.a n = A224613 (n + 1)

end A224613

/-! ## A224613.P4075472264513694065

`A272027(2*(n+1))+A046913(2*(n+1))`
-/

namespace A224613.P4075472264513694065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272027 (2 * (n + 1)) + A046913 (2 * (n + 1))

end

end A224613.P4075472264513694065

namespace A224613

/-- `A272027(2*(n+1))+A046913(2*(n+1))` -/
def P4075472264513694065.Spec : Prop :=
  ∀ n, P4075472264513694065.a n = A224613 (n + 1)

end A224613

/-! ## A224613.P12722213268788557820

`A074400(A008588(n+1))/2`
-/

namespace A224613.P12722213268788557820
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074400 (A008588 (n + 1)).toNat : ℚ) / 2

end

end A224613.P12722213268788557820

namespace A224613

/-- `A074400(A008588(n+1))/2` -/
def P12722213268788557820.Spec : Prop :=
  ∀ n, P12722213268788557820.a n = (A224613 (n + 1) : ℚ)

end A224613

/-! ## A224613.P1264771000614176160

`A073255(A065896(2*n+n+3))`
-/

namespace A224613.P1264771000614176160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073255 (A065896 (2 * n + (n + 3))).toNat

end

end A224613.P1264771000614176160

namespace A224613

/-- `A073255(A065896(2*n+n+3))` -/
def P1264771000614176160.Spec : Prop :=
  ∀ n, P1264771000614176160.a n = A224613 (n + 1)

end A224613

/-! ## A224613.P7215287881945737399

`A245092(12*n+11)`
-/

namespace A224613.P7215287881945737399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (12 * n + 11)

end

end A224613.P7215287881945737399

namespace A224613

/-- `A245092(12*n+11)` -/
def P7215287881945737399.Spec : Prop :=
  ∀ n, P7215287881945737399.a n = A224613 (n + 1)

end A224613

/-! ## A224613.P16704331252286477223

`A326065(12*(n+1))`
-/

namespace A224613.P16704331252286477223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326065 (12 * (n + 1))

end

end A224613.P16704331252286477223

namespace A224613

/-- `A326065(12*(n+1))` -/
def P16704331252286477223.Spec : Prop :=
  ∀ n, P16704331252286477223.a n = A224613 (n + 1)

end A224613

/-! ## A224613.P13946066370903644243

`A319526(A374007(n+1))`
-/

namespace A224613.P13946066370903644243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319526 (A374007 (n + 1)).toNat

end

end A224613.P13946066370903644243

namespace A224613

/-- `A319526(A374007(n+1))` -/
def P13946066370903644243.Spec : Prop :=
  ∀ n, P13946066370903644243.a n = A224613 (n + 1)

end A224613

/-!
# A224617: Number of (n+4)X(n+4) 0..2 matrices with each 5X5 subblock idempotent.

The programs for A224617, there is no canonical definition to state claims against.
-/

/-! ## A224617.P2848863927244017346

`A224625(∑[4*n]+1)`
-/

namespace A224617.P2848863927244017346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224625 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224617.P2848863927244017346

/-!
# A224618: Number of (n+4)X5 0..2 matrices with each 5X5 subblock idempotent.

The programs for A224618, there is no canonical definition to state claims against.
-/

/-! ## A224618.P3387715140996581144

`A224625(∑[n]+1)`
-/

namespace A224618.P3387715140996581144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224625 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224618.P3387715140996581144

/-!
# A224619: Number of (n+4)X6 0..2 matrices with each 5X5 subblock idempotent.

The programs for A224619, there is no canonical definition to state claims against.
-/

/-! ## A224619.P10132381266947163427

`A224625(∑[n+1]+2)`
-/

namespace A224619.P10132381266947163427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224625 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A224619.P10132381266947163427

/-!
# A224620: Number of (n+4)X7 0..2 matrices with each 5X5 subblock idempotent.

The programs for A224620, there is no canonical definition to state claims against.
-/

/-! ## A224620.P3907037855547860430

`A224625(∑[n+2]+4)`
-/

namespace A224620.P3907037855547860430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224625 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A224620.P3907037855547860430

/-!
# A224621: Number of (n+4) X 8 0..2 matrices with each 5 X 5 subblock idempotent.

The programs for A224621, there is no canonical definition to state claims against.
-/

/-! ## A224621.P9284200180255636077

`A224625(∑[n+3]+7)`
-/

namespace A224621.P9284200180255636077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224625 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A224621.P9284200180255636077

/-!
# A224622: Number of (n+4) X 9 0..2 matrices with each 5 X 5 subblock idempotent.

The programs for A224622, there is no canonical definition to state claims against.
-/

/-! ## A224622.P867276545704766558

`A224625(C(n+5, 2)+5)`
-/

namespace A224622.P867276545704766558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224625 (Nat.choose (n + 5) 2 + 5)

end

end A224622.P867276545704766558

/-!
# A224623: Number of (n+4) X 10 0..2 matrices with each 5 X 5 subblock idempotent.

The programs for A224623, there is no canonical definition to state claims against.
-/

/-! ## A224623.P4030719654610008304

`A224625(A374007(n+1))`
-/

namespace A224623.P4030719654610008304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224625 (A374007 (n + 1)).toNat

end

end A224623.P4030719654610008304

/-!
# A224624: Number of (n+4) X 11 0..2 matrices with each 5 X 5 subblock idempotent.

The programs for A224624, there is no canonical definition to state claims against.
-/

/-! ## A224624.P2370754360927028949

`A224625(A374008(n+1))`
-/

namespace A224624.P2370754360927028949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224625 (A374008 (n + 1)).toNat

end

end A224624.P2370754360927028949

/-!
# A224628: Number of (n+5)X(n+5) 0..2 matrices with each 6X6 subblock idempotent.

The programs for A224628, there is no canonical definition to state claims against.
-/

/-! ## A224628.P13482750674159746151

`A224636(∑[4*n]+1)`
-/

namespace A224628.P13482750674159746151
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224636 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224628.P13482750674159746151

/-!
# A224629: Number of (n+5)X6 0..2 matrices with each 6X6 subblock idempotent.

The programs for A224629, there is no canonical definition to state claims against.
-/

/-! ## A224629.P6709948190898965006

`A224636(∑[n]+1)`
-/

namespace A224629.P6709948190898965006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224636 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224629.P6709948190898965006

/-!
# A224630: Number of (n+5)X7 0..2 matrices with each 6X6 subblock idempotent.

The programs for A224630, there is no canonical definition to state claims against.
-/

/-! ## A224630.P13369670545454851184

`A224636(∑[n+1]+2)`
-/

namespace A224630.P13369670545454851184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224636 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A224630.P13369670545454851184

/-!
# A224631: Number of (n+5)X8 0..2 matrices with each 6X6 subblock idempotent.

The programs for A224631, there is no canonical definition to state claims against.
-/

/-! ## A224631.P10995484313587113619

`A224636(∑[n+2]+4)`
-/

namespace A224631.P10995484313587113619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224636 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A224631.P10995484313587113619

/-!
# A224632: Number of (n+5)X9 0..2 matrices with each 6X6 subblock idempotent.

The programs for A224632, there is no canonical definition to state claims against.
-/

/-! ## A224632.P4472305628203484525

`A224636(∑[n+3]+7)`
-/

namespace A224632.P4472305628203484525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224636 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A224632.P4472305628203484525

/-!
# A224633: Number of (n+5) X 10 0..2 matrices with each 6 X 6 subblock idempotent.

The programs for A224633, there is no canonical definition to state claims against.
-/

/-! ## A224633.P11824396989253766238

`A224636(Δ[A264443(n)])`
-/

namespace A224633.P11824396989253766238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224636 (f1 (n + 1) - f1 n).toNat

end

end A224633.P11824396989253766238

/-!
# A224634: Number of (n+5)X11 0..2 matrices with each 6X6 subblock idempotent.

The programs for A224634, there is no canonical definition to state claims against.
-/

/-! ## A224634.P5117487680061013112

`A224636(∑[n+5]+16)`
-/

namespace A224634.P5117487680061013112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224636 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A224634.P5117487680061013112

/-!
# A224635: Number of (n+5)X12 0..2 matrices with each 6X6 subblock idempotent.

The programs for A224635, there is no canonical definition to state claims against.
-/

/-! ## A224635.P17081318417851801139

`A224636(A374008(n+1))`
-/

namespace A224635.P17081318417851801139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224636 (A374008 (n + 1)).toNat

end

end A224635.P17081318417851801139

/-!
# A224637: Number of (n+6)X(n+6) 0..2 matrices with each 7X7 subblock idempotent.

The programs for A224637, there is no canonical definition to state claims against.
-/

/-! ## A224637.P1269332911024623300

`A224642(∑[4*n]+1)`
-/

namespace A224637.P1269332911024623300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224642 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224637.P1269332911024623300

/-!
# A224638: Number of (n+6)X7 0..2 matrices with each 7X7 subblock idempotent.

The programs for A224638, there is no canonical definition to state claims against.
-/

/-! ## A224638.P11796345954840785463

`A224642(∑[n]+1)`
-/

namespace A224638.P11796345954840785463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224642 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224638.P11796345954840785463

/-!
# A224639: Number of (n+6)X8 0..2 matrices with each 7X7 subblock idempotent.

The programs for A224639, there is no canonical definition to state claims against.
-/

/-! ## A224639.P7656491336500606022

`A224642(∑[n+1]+2)`
-/

namespace A224639.P7656491336500606022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224642 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A224639.P7656491336500606022

/-!
# A224640: Number of (n+6)X9 0..2 matrices with each 7X7 subblock idempotent.

The programs for A224640, there is no canonical definition to state claims against.
-/

/-! ## A224640.P2857325519059259359

`A224642(∑[n+2]+4)`
-/

namespace A224640.P2857325519059259359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224642 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A224640.P2857325519059259359

/-!
# A224641: Number of (n+6)X10 0..2 matrices with each 7X7 subblock idempotent.

The programs for A224641, there is no canonical definition to state claims against.
-/

/-! ## A224641.P3937043675002260946

`A224642(A141214(n)+7)`
-/

namespace A224641.P3937043675002260946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224642 (A141214 n + 7).toNat

end

end A224641.P3937043675002260946

/-! ## A224641.P3176642812409984263

`A224642(A141214(n+1))`
-/

namespace A224641.P3176642812409984263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224642 (A141214 (n + 1)).toNat

end

end A224641.P3176642812409984263

/-!
# A224643: Number of (n+2)X(n+2) 0..1 matrices with each 3X3 subblock having the same population.

The programs for A224643, there is no canonical definition to state claims against.
-/

/-! ## A224643.P3035432037718954260

`A224651(∑[4*n]+1)`
-/

namespace A224643.P3035432037718954260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224651 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224643.P3035432037718954260

/-! ## A224643.P12101497673796776210

`record[A003982(n)*A224651(n+1)]`
-/

namespace A224643.P12101497673796776210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A224651 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224643.P12101497673796776210

/-! ## A224643.P10129960467455426942

`record[A214505(n)*A224651(n+1)]`
-/

namespace A224643.P10129960467455426942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214505 n * A224651 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224643.P10129960467455426942

/-! ## A224643.P4405865651503859049

`record[gcd(A003987(n), A224651(n+1))]`
-/

namespace A224643.P4405865651503859049
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A224651 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224643.P4405865651503859049

/-!
# A224644: Number of (n+2) X 3 0..1 matrices with each 3 X 3 subblock having the same population.

The programs for A224644, there is no canonical definition to state claims against.
-/

/-! ## A224644.P10452066431082149229

`A224651(1+∑[n])`
-/

namespace A224644.P10452066431082149229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224651 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A224644.P10452066431082149229

/-! ## A224644.P7763986099928683756

`record[A224651(1+n)]`
-/

namespace A224644.P7763986099928683756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224651 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224644.P7763986099928683756

/-!
# A224645: Number of (n+2)X4 0..1 matrices with each 3X3 subblock having the same population.

The programs for A224645, there is no canonical definition to state claims against.
-/

/-! ## A224645.P11944749838274931405

`A224651(∑[n+1]+2)`
-/

namespace A224645.P11944749838274931405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224651 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A224645.P11944749838274931405

/-! ## A224645.P8916005549194720991

`record[A010054(n)*A224651(n+2)]`
-/

namespace A224645.P8916005549194720991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A224651 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224645.P8916005549194720991

/-! ## A224645.P9794017914366445570

`record[A224651(n+2)/A027555(n)]`
-/

namespace A224645.P9794017914366445570
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224651 (n + 2) : ℚ) / (A027555 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224645.P9794017914366445570

/-! ## A224645.P15262429319852500141

`record[A224651(n+2)/A055450(n)]`
-/

namespace A224645.P15262429319852500141
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224651 (n + 2) : ℚ) / (A055450 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224645.P15262429319852500141

/-!
# A224646: Number of (n+2)X5 0..1 matrices with each 3X3 subblock having the same population.

The programs for A224646, there is no canonical definition to state claims against.
-/

/-! ## A224646.P4815041810992352112

`A224651(∑[n+2]+4)`
-/

namespace A224646.P4815041810992352112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224651 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A224646.P4815041810992352112

/-! ## A224646.P8550642111945568527

`record[A224651(n+4)/A130305(n+1)]`
-/

namespace A224646.P8550642111945568527
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224651 (n + 4) : ℚ) / (A130305 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224646.P8550642111945568527

/-!
# A224647: Number of (n+2)X6 0..1 matrices with each 3X3 subblock having the same population.

The programs for A224647, there is no canonical definition to state claims against.
-/

/-! ## A224647.P10678495851056185951

`A224651(∑[n+3]+7)`
-/

namespace A224647.P10678495851056185951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224651 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A224647.P10678495851056185951

/-!
# A224648: Number of (n+2)X7 0..1 matrices with each 3X3 subblock having the same population.

The programs for A224648, there is no canonical definition to state claims against.
-/

/-! ## A224648.P9829776154763516306

`A224651(A167499(n+3))`
-/

namespace A224648.P9829776154763516306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224651 (A167499 (n + 3)).toNat

end

end A224648.P9829776154763516306

/-! ## A224648.P12574005402246006107

`A224651(A374005(n+1))`
-/

namespace A224648.P12574005402246006107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224651 (A374005 (n + 1)).toNat

end

end A224648.P12574005402246006107

/-!
# A224649: Number of (n+2)X8 0..1 matrices with each 3X3 subblock having the same population.

The programs for A224649, there is no canonical definition to state claims against.
-/

/-! ## A224649.P6389516862440756253

`A224651(A166136(n+4))`
-/

namespace A224649.P6389516862440756253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224651 (A166136 (n + 4)).toNat

end

end A224649.P6389516862440756253

/-! ## A224649.P3495597967298783950

`A224651(A374007(n+1))`
-/

namespace A224649.P3495597967298783950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224651 (A374007 (n + 1)).toNat

end

end A224649.P3495597967298783950

/-!
# A224650: Number of (n+2) X 9 0..1 matrices with each 3 X 3 subblock having the same population.

The programs for A224650, there is no canonical definition to state claims against.
-/

/-! ## A224650.P6835181281042705754

`A224651(eq[11, A066657(n)])`
-/

namespace A224650.P6835181281042705754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224651 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A224650.P6835181281042705754

/-! ## A224650.P8597184248117715744

`A224651(A374008(n+1))`
-/

namespace A224650.P8597184248117715744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224651 (A374008 (n + 1)).toNat

end

end A224650.P8597184248117715744

/-!
# A224651: T(n,k)=Number of (n+2)X(k+2) 0..1 matrices with each 3X3 subblock having the same population.

The programs for A224651, there is no canonical definition to state claims against.
-/

/-! ## A224651.P8578554077467153680

`A046312(A241496(n)^A181836(n))`
-/

namespace A224651.P8578554077467153680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046312 (SequenceMachineLib.roundAway ((A241496 n : ℚ) ^ (A181836 n : ℤ))).toNat

end

end A224651.P8578554077467153680

/-!
# A224653: Irregular table which shows in row n the dimensions of the irreducible representations of the permutation group of order n!.

The programs for A224653, there is no canonical definition to state claims against.
-/

/-! ## A224653.P617632855644610297

`A060240(lt[A162011(n+1), A007913(n+1)])`
-/

namespace A224653.P617632855644610297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162011 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060240 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A224653.P617632855644610297

/-! ## A224653.P1388573519745155472

`A060240(record[A133232(n+1)+1])`
-/

namespace A224653.P1388573519745155472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133232 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060240 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A224653.P1388573519745155472

/-!
# A224654: Number of (n+2)X3 0..2 matrices with each 3X3 subblock having the same population.

The programs for A224654, there is no canonical definition to state claims against.
-/

/-! ## A224654.P15900639727158448353

`A224658(∑[n]+1)`
-/

namespace A224654.P15900639727158448353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224658 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224654.P15900639727158448353

/-! ## A224654.P16911699395261674673

`record[A224658(n+1)]`
-/

namespace A224654.P16911699395261674673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224658 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224654.P16911699395261674673

/-!
# A224655: Number of (n+2)X4 0..2 matrices with each 3X3 subblock having the same population.

The programs for A224655, there is no canonical definition to state claims against.
-/

/-! ## A224655.P10819850167197880873

`A224658(∑[n+1]+2)`
-/

namespace A224655.P10819850167197880873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224658 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A224655.P10819850167197880873

/-! ## A224655.P6940186834191310502

`record[A224658(A198455(n+1))]`
-/

namespace A224655.P6940186834191310502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224658 (A198455 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224655.P6940186834191310502

/-! ## A224655.P3342416619448790609

`record[gcd(A224658(n+2), A324660(n))]`
-/

namespace A224655.P3342416619448790609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A224658 (n + 2)) (A324660 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224655.P3342416619448790609

/-!
# A224656: Number of (n+2)X5 0..2 matrices with each 3X3 subblock having the same population.

The programs for A224656, there is no canonical definition to state claims against.
-/

/-! ## A224656.P16477945066162834113

`A224658(∑[n+2]+4)`
-/

namespace A224656.P16477945066162834113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224658 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A224656.P16477945066162834113

/-!
# A224657: Number of (n+2)X6 0..2 matrices with each 3X3 subblock having the same population.

The programs for A224657, there is no canonical definition to state claims against.
-/

/-! ## A224657.P9424835384317790595

`A224658(A141214(n)+7)`
-/

namespace A224657.P9424835384317790595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224658 (A141214 n + 7).toNat

end

end A224657.P9424835384317790595

/-! ## A224657.P13570322234255304687

`A224658(A141214(n+1))`
-/

namespace A224657.P13570322234255304687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224658 (A141214 (n + 1)).toNat

end

end A224657.P13570322234255304687

/-!
# A224659: Number of n X n 0..2 matrices with each 2 X 2 subblock idempotent.

The programs for A224659, the canonical program `A224659.P161193227772843101` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224659 has offset 1).

The definition of A224659 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 452 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224659.P161193227772843101

`ogf((3-6x+14x^2-63x^3+116x^4-80x^5+7x^6+12x^8+3x^9)/(1-6x+12x^2-5x^3-12x^4+12x^5+3x^6-6x^7+x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224659

/-- `ogf((3-6x+14x^2-63x^3+116x^4-80x^5+7x^6+12x^8+3x^9)/(1-6x+12x^2-5x^3-12x^4+12x^5+3x^6-6x^7+x^9))` -/
def P161193227772843101.Spec : Prop :=
  ∀ n, P161193227772843101.a n = A224659 (n + 1)

theorem P161193227772843101.correct : P161193227772843101.Spec := by
  intro n
  simp only [A224659, Nat.add_sub_cancel]

end A224659

/-! ## A224659.P11881857355347700771

`A224665(∑[2+n])`
-/

namespace A224659.P11881857355347700771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224665 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A224659.P11881857355347700771

namespace A224659

/-- `A224665(∑[2+n])` -/
def P11881857355347700771.Spec : Prop :=
  ∀ n, P11881857355347700771.a n = A224659 (n + 1)

end A224659

/-! ## A224659.P2697112701850663623

`record[A224665(A061579(n+1))]`
-/

namespace A224659.P2697112701850663623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224665 (A061579 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224659.P2697112701850663623

namespace A224659

/-- `record[A224665(A061579(n+1))]` -/
def P2697112701850663623.Spec : Prop :=
  ∀ n, P2697112701850663623.a n = A224659 (n + 1)

end A224659

/-! ## A224659.P5701020342648190913

`record[A224665(n+2)/A092392(n+2)]`
-/

namespace A224659.P5701020342648190913
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224665 (n + 2) : ℚ) / (A092392 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224659.P5701020342648190913

namespace A224659

/-- `record[A224665(n+2)/A092392(n+2)]` -/
def P5701020342648190913.Spec : Prop :=
  ∀ n, P5701020342648190913.a n = (A224659 (n + 1) : ℚ)

end A224659

/-!
# A224660: Number of n X n 0..3 matrices with each 2 X 2 subblock idempotent.

The programs for A224660, there is no canonical definition to state claims against.
-/

/-! ## A224660.P15093162965029491976

`A224665(∑[n+3]+1)`
-/

namespace A224660.P15093162965029491976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224665 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224660.P15093162965029491976

/-! ## A224660.P4407894771084898367

`record[A224665(A198464(n+1))]`
-/

namespace A224660.P4407894771084898367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224665 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224660.P4407894771084898367

/-!
# A224661: Number of n X n 0..4 matrices with each 2X2 subblock idempotent.

The programs for A224661, there is no canonical definition to state claims against.
-/

/-! ## A224661.P1804812202073626044

`A224665(A141214(n+1))`
-/

namespace A224661.P1804812202073626044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224665 (A141214 (n + 1)).toNat

end

end A224661.P1804812202073626044

/-!
# A224662: Number of n X n 0..5 matrices with each 2X2 subblock idempotent.

The programs for A224662, there is no canonical definition to state claims against.
-/

/-! ## A224662.P6710268987850442598

`A224665(∑[n+5]+6)`
-/

namespace A224662.P6710268987850442598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224665 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A224662.P6710268987850442598

/-!
# A224663: Number of n X n 0..6 matrices with each 2X2 subblock idempotent.

The programs for A224663, there is no canonical definition to state claims against.
-/

/-! ## A224663.P17700059468645986227

`A224665(A052905(n+3))`
-/

namespace A224663.P17700059468645986227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224665 (A052905 (n + 3)).toNat

end

end A224663.P17700059468645986227

/-!
# A224664: Number of n X n 0..7 matrices with each 2X2 subblock idempotent.

The programs for A224664, the canonical program `A224664.P13744652192832314195` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224664 has offset 1).

The definition of A224664 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 452 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224664.P13744652192832314195

`ogf((8-16x+104x^2-538x^3+936x^4-380x^5-458x^6+350x^7+62x^8-62x^9)/(1-6x+12x^2-5x^3-12x^4+12x^5+3x^6-6x^7+x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224664

/-- `ogf((8-16x+104x^2-538x^3+936x^4-380x^5-458x^6+350x^7+62x^8-62x^9)/(1-6x+12x^2-5x^3-12x^4+12x^5+3x^6-6x^7+x^9))` -/
def P13744652192832314195.Spec : Prop :=
  ∀ n, P13744652192832314195.a n = A224664 (n + 1)

theorem P13744652192832314195.correct : P13744652192832314195.Spec := by
  intro n
  simp only [A224664, Nat.add_sub_cancel]

end A224664

/-! ## A224664.P1558667579603622664

`A224665(A055999(n+4))`
-/

namespace A224664.P1558667579603622664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224665 (A055999 (n + 4)).toNat

end

end A224664.P1558667579603622664

namespace A224664

/-- `A224665(A055999(n+4))` -/
def P1558667579603622664.Spec : Prop :=
  ∀ n, P1558667579603622664.a n = A224664 (n + 1)

end A224664

/-!
# A224666: Number of 4 X 4 0..n matrices with each 2 X 2 subblock idempotent.

The programs for A224666, the canonical program `A224666.P15853536616983085520` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224666 has offset 1).

The definition of A224666 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224666.P2841403495684918851

`ogf((78-126x+52x^2)/(1-3x+3x^2-x^3))`
-/

namespace A224666.P2841403495684918851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [78, -126, 52] [1, -3, 3, -1] n

end

end A224666.P2841403495684918851

namespace A224666

/-- `ogf((78-126x+52x^2)/(1-3x+3x^2-x^3))` -/
def P2841403495684918851.Spec : Prop :=
  ∀ n, P2841403495684918851.a n = A224666 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2841403495684918851.correct : P2841403495684918851.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224666, Nat.add_sub_cancel, A224666.P2841403495684918851.a, A224666.P15853536616983085520.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A224666

/-! ## A224666.P11960449859233009843

`2*(n+1)²+24*(n+1)+52`
-/

namespace A224666.P11960449859233009843
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1) ^ 2 + 24 * (n + 1) + 52

end

end A224666.P11960449859233009843

namespace A224666

/-- `2*(n+1)²+24*(n+1)+52` -/
def P11960449859233009843.Spec : Prop :=
  ∀ n, (P11960449859233009843.a n : ℤ) = A224666 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P11960449859233009843.correct : P11960449859233009843.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A224666, Nat.add_sub_cancel, A224666.P11960449859233009843.a, A224666.P15853536616983085520.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A224666, Nat.add_sub_cancel, A224666.P11960449859233009843.a, A224666.P15853536616983085520.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A224666

/-! ## A224666.P15853536616983085520

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=78, a(1)=108, a(2)=142`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224666

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P15853536616983085520.Spec : Prop :=
  ∀ n, P15853536616983085520.a n = A224666 (n + 1)

theorem P15853536616983085520.correct : P15853536616983085520.Spec := by
  intro n
  simp only [A224666, Nat.add_sub_cancel]

end A224666

/-! ## A224666.P3278809110166768873

`record[2*((7-n)²-10)]`
-/

namespace A224666.P3278809110166768873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((7 - (n : ℤ)) ^ 2 - 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224666.P3278809110166768873

namespace A224666

/-- `record[2*((7-n)²-10)]` -/
def P3278809110166768873.Spec : Prop :=
  ∀ n, P3278809110166768873.a n = A224666 (n + 1)

end A224666

/-! ## A224666.P12569534164139432867

`C(2*(n+5)+3, 2)+3*n`
-/

namespace A224666.P12569534164139432867
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * (n + 5) + 3) 2 + 3 * n

end

end A224666.P12569534164139432867

namespace A224666

/-- `C(2*(n+5)+3, 2)+3*n` -/
def P12569534164139432867.Spec : Prop :=
  ∀ n, (P12569534164139432867.a n : ℤ) = A224666 (n + 1)

end A224666

/-!
# A224667: Number of 5 X 5 0..n matrices with each 2 X 2 subblock idempotent.

The programs for A224667, the canonical program `A224667.P13580660575626138636` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224667 has offset 1).

The definition of A224667 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224667.P13580660575626138636

`ogf((196-328x+140x^2)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224667

/-- `ogf((196-328x+140x^2)/(1-3x+3x^2-x^3))` -/
def P13580660575626138636.Spec : Prop :=
  ∀ n, P13580660575626138636.a n = A224667 (n + 1)

theorem P13580660575626138636.correct : P13580660575626138636.Spec := by
  intro n
  simp only [A224667, Nat.add_sub_cancel]

end A224667

/-! ## A224667.P6344363415927430429

`4*(n+1)²+52*(n+1)+140`
-/

namespace A224667.P6344363415927430429
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1) ^ 2 + 52 * (n + 1) + 140

end

end A224667.P6344363415927430429

namespace A224667

/-- `4*(n+1)²+52*(n+1)+140` -/
def P6344363415927430429.Spec : Prop :=
  ∀ n, (P6344363415927430429.a n : ℤ) = A224667 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6344363415927430429.correct : P6344363415927430429.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224667, Nat.add_sub_cancel, A224667.P6344363415927430429.a, A224667.P13580660575626138636.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A224667

/-! ## A224667.P315810660514061526

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=196, a(1)=260, a(2)=332`
-/

namespace A224667.P315810660514061526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [196, 260, 332] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A224667.P315810660514061526

namespace A224667

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P315810660514061526.Spec : Prop :=
  ∀ n, P315810660514061526.a n = A224667 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P315810660514061526.correct : P315810660514061526.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224667, Nat.add_sub_cancel, A224667.P315810660514061526.a, A224667.P13580660575626138636.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A224667

/-! ## A224667.P7320668381703222373

`lcm(4, (n+7)²+n)`
-/

namespace A224667.P7320668381703222373
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 ((n + 7) ^ 2 + n)

end

end A224667.P7320668381703222373

namespace A224667

/-- `lcm(4, (n+7)²+n)` -/
def P7320668381703222373.Spec : Prop :=
  ∀ n, (P7320668381703222373.a n : ℤ) = A224667 (n + 1)

end A224667

/-! ## A224667.P14976024440872687600

`record[4*((7-n)²-n)]`
-/

namespace A224667.P14976024440872687600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((7 - (n : ℤ)) ^ 2 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224667.P14976024440872687600

namespace A224667

/-- `record[4*((7-n)²-n)]` -/
def P14976024440872687600.Spec : Prop :=
  ∀ n, P14976024440872687600.a n = A224667 (n + 1)

end A224667

/-! ## A224667.P16844803404226217778

`4*A108195(n+5)`
-/

namespace A224667.P16844803404226217778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A108195 (n + 5)

end

end A224667.P16844803404226217778

namespace A224667

/-- `4*A108195(n+5)` -/
def P16844803404226217778.Spec : Prop :=
  ∀ n, P16844803404226217778.a n = A224667 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16844803404226217778.correct : P16844803404226217778.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224667, Nat.add_sub_cancel, A224667.P16844803404226217778.a, A224667.P13580660575626138636.a, A108195, A108195.P3363218522452163106.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [196, -328, 140] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A224667

/-! ## A224667.P9373988191673887649

`4*(A000290(n+7)+n)`
-/

namespace A224667.P9373988191673887649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A000290 (n + 7) + (n : ℤ))

end

end A224667.P9373988191673887649

namespace A224667

/-- `4*(A000290(n+7)+n)` -/
def P9373988191673887649.Spec : Prop :=
  ∀ n, P9373988191673887649.a n = A224667 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9373988191673887649.correct : P9373988191673887649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224667] [A224667.P9373988191673887649.a, A224667.P13580660575626138636.a] [A000290, A000290.P12206242496348924484.a]

end A224667

/-! ## A224667.P18112087327472336212

`4*(A002378(n+7)-7)`
-/

namespace A224667.P18112087327472336212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A002378 (n + 7) - 7)

end

end A224667.P18112087327472336212

namespace A224667

/-- `4*(A002378(n+7)-7)` -/
def P18112087327472336212.Spec : Prop :=
  ∀ n, P18112087327472336212.a n = A224667 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18112087327472336212.correct : P18112087327472336212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224667] [A224667.P18112087327472336212.a, A224667.P13580660575626138636.a] [A002378, A002378.P6342434596694243671.a]

end A224667

/-! ## A224667.P3016383723208955755

`4*(A002061(n+8)-8)`
-/

namespace A224667.P3016383723208955755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A002061 (n + 8) - 8)

end

end A224667.P3016383723208955755

namespace A224667

/-- `4*(A002061(n+8)-8)` -/
def P3016383723208955755.Spec : Prop :=
  ∀ n, P3016383723208955755.a n = A224667 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P3016383723208955755.correct : P3016383723208955755.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224667, Nat.add_sub_cancel, A224667.P3016383723208955755.a, A224667.P13580660575626138636.a, A002061, A002061.P13016590216674735232.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [196, -328, 140] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A224667

/-! ## A224667.P4022879354000709573

`A109161(A187989(n+2))`
-/

namespace A224667.P4022879354000709573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109161 (A187989 (n + 2)).toNat

end

end A224667.P4022879354000709573

namespace A224667

/-- `A109161(A187989(n+2))` -/
def P4022879354000709573.Spec : Prop :=
  ∀ n, P4022879354000709573.a n = A224667 (n + 1)

end A224667

/-!
# A224668: Number of 6 X 6 0..n matrices with each 2 X 2 subblock idempotent.

The programs for A224668, the canonical program `A224668.P5808746510086250185` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224668 has offset 1).

The definition of A224668 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224668.P6103375288908615085

`ogf((428-742x+326x^2)/(1-3x+3x^2-x^3))`
-/

namespace A224668.P6103375288908615085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [428, -742, 326] [1, -3, 3, -1] n

end

end A224668.P6103375288908615085

namespace A224668

/-- `ogf((428-742x+326x^2)/(1-3x+3x^2-x^3))` -/
def P6103375288908615085.Spec : Prop :=
  ∀ n, P6103375288908615085.a n = A224668 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6103375288908615085.correct : P6103375288908615085.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224668, Nat.add_sub_cancel, A224668.P6103375288908615085.a, A224668.P5808746510086250185.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A224668

/-! ## A224668.P5808746510086250185

`6*(n+1)²+96*(n+1)+326`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224668

/-- `6*(n+1)²+96*(n+1)+326` -/
def P5808746510086250185.Spec : Prop :=
  ∀ n, (P5808746510086250185.a n : ℤ) = A224668 (n + 1)

theorem P5808746510086250185.correct : P5808746510086250185.Spec := by
  intro n
  simp only [A224668, Nat.add_sub_cancel]

end A224668

/-! ## A224668.P11358100090648438610

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=428, a(1)=542, a(2)=668`
-/

namespace A224668.P11358100090648438610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [428, 542, 668] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A224668.P11358100090648438610

namespace A224668

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P11358100090648438610.Spec : Prop :=
  ∀ n, P11358100090648438610.a n = A224668 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P11358100090648438610.correct : P11358100090648438610.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A224668, Nat.add_sub_cancel, A224668.P11358100090648438610.a, A224668.P5808746510086250185.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A224668, Nat.add_sub_cancel, A224668.P11358100090648438610.a, A224668.P5808746510086250185.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A224668

/-! ## A224668.P4068333171165555386

`Δ[A000096(n+10)*A016825(n+2)]`
-/

namespace A224668.P4068333171165555386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 (n + 10) * A016825 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A224668.P4068333171165555386

namespace A224668

/-- `Δ[A000096(n+10)*A016825(n+2)]` -/
def P4068333171165555386.Spec : Prop :=
  ∀ n, P4068333171165555386.a n = A224668 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4068333171165555386.correct : P4068333171165555386.Spec := by
  intro n
  simp only [A224668, Nat.add_sub_cancel, A224668.P4068333171165555386.f1, A224668.P4068333171165555386.a, A224668.P5808746510086250185.a, A000096, A000096.P6925830517264718723.a, A016825, A016825.P4712696052905976233.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A224668

/-! ## A224668.P4213067796657823661

`Δ[A005408(n+2)*A028552(n+10)]`
-/

namespace A224668.P4213067796657823661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (n + 2) * A028552 (n + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A224668.P4213067796657823661

namespace A224668

/-- `Δ[A005408(n+2)*A028552(n+10)]` -/
def P4213067796657823661.Spec : Prop :=
  ∀ n, P4213067796657823661.a n = A224668 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4213067796657823661.correct : P4213067796657823661.Spec := by
  intro n
  simp only [A224668, Nat.add_sub_cancel, A224668.P4213067796657823661.f1, A224668.P4213067796657823661.a, A224668.P5808746510086250185.a, A005408, A005408.P17437947328870227736.a, A028552, A028552.P13982725828206412774.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A224668

/-!
# A224669: Number of (n+1) X 2 0..2 matrices with each 2 X 2 subblock idempotent.

The programs for A224669, the canonical program `A224669.P10216079767707608740` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224669 has offset 1).

The definition of A224669 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 473 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224669.P17246893152650783612

`ogf((12+x-9x^2)/(1-2x+x^3))`
-/

namespace A224669.P17246893152650783612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, 1, -9] [1, -2, 0, 1] n

end

end A224669.P17246893152650783612

namespace A224669

/-- `ogf((12+x-9x^2)/(1-2x+x^3))` -/
def P17246893152650783612.Spec : Prop :=
  ∀ n, P17246893152650783612.a n = A224669 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17246893152650783612.correct : P17246893152650783612.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224669, Nat.add_sub_cancel, A224669.P17246893152650783612.a, A224669.P10216079767707608740.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A224669

/-! ## A224669.P4757995224947643454

`2*a(n-1)-a(n-3)` with `a(0)=12, a(1)=25, a(2)=41`
-/

namespace A224669.P4757995224947643454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [12, 25, 41] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A224669.P4757995224947643454

namespace A224669

/-- `2*a(n-1)-a(n-3)` -/
def P4757995224947643454.Spec : Prop :=
  ∀ n, P4757995224947643454.a n = A224669 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4757995224947643454.correct : P4757995224947643454.Spec := by
  sequence_tactic Tactics.keepers_merged [A224669] [A224669.P4757995224947643454.a, A224669.P10216079767707608740.a] []

end A224669

/-! ## A224669.P10216079767707608740

`a(n-1)+a(n-2)+4` with `a(0)=12, a(1)=25`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224669

/-- `a(n-1)+a(n-2)+4` -/
def P10216079767707608740.Spec : Prop :=
  ∀ n, (P10216079767707608740.a n : ℤ) = A224669 (n + 1)

theorem P10216079767707608740.correct : P10216079767707608740.Spec := by
  intro n
  simp only [A224669, Nat.add_sub_cancel]

end A224669

/-! ## A224669.P17244735486197286104

`∑[A022124(n)]+9`
-/

namespace A224669.P17244735486197286104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 9

end

end A224669.P17244735486197286104

namespace A224669

/-- `∑[A022124(n)]+9` -/
def P17244735486197286104.Spec : Prop :=
  ∀ n, P17244735486197286104.a n = A224669 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17244735486197286104.correct : P17244735486197286104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224669] [A224669.P17244735486197286104.f1, A224669.P17244735486197286104.a, A224669.P10216079767707608740.a] [A022124, A022124.P8741293578488218331.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A224669

/-! ## A224669.P15318368647151350523

`A022124(n+2)-4`
-/

namespace A224669.P15318368647151350523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022124 (n + 2) - 4

end

end A224669.P15318368647151350523

namespace A224669

/-- `A022124(n+2)-4` -/
def P15318368647151350523.Spec : Prop :=
  ∀ n, P15318368647151350523.a n = A224669 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15318368647151350523.correct : P15318368647151350523.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224669] [A224669.P15318368647151350523.a, A224669.P10216079767707608740.a] [A022124, A022124.P8741293578488218331.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A224669

/-! ## A224669.P10462508995189581780

`A182415(n)+A097657(n)`
-/

namespace A224669.P10462508995189581780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n + A097657 n

end

end A224669.P10462508995189581780

namespace A224669

/-- `A182415(n)+A097657(n)` -/
def P10462508995189581780.Spec : Prop :=
  ∀ n, P10462508995189581780.a n = A224669 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10462508995189581780.correct : P10462508995189581780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224669] [A224669.P10462508995189581780.a, A224669.P10216079767707608740.a] [A097657, A097657.P2126889802834623100.a, A182415, A182415.P17969464901256259987.a]

end A224669

/-! ## A224669.P12009383940779180678

`A204644(n+1)+A022130(n)`
-/

namespace A224669.P12009383940779180678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204644 (n + 1) + A022130 n

end

end A224669.P12009383940779180678

namespace A224669

/-- `A204644(n+1)+A022130(n)` -/
def P12009383940779180678.Spec : Prop :=
  ∀ n, P12009383940779180678.a n = A224669 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12009383940779180678.correct : P12009383940779180678.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224669] [A224669.P12009383940779180678.a, A224669.P10216079767707608740.a] [A022130, A022130.P15987238540814688710.a, A204644, A204644.P8830105383865475096.a, A000045, A000045.P11838749114346432762.a]

end A224669

/-! ## A224669.P3129057718049590080

`∑[A022125(n)-A000045(n)]+9`
-/

namespace A224669.P3129057718049590080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022125 n - A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 9

end

end A224669.P3129057718049590080

namespace A224669

/-- `∑[A022125(n)-A000045(n)]+9` -/
def P3129057718049590080.Spec : Prop :=
  ∀ n, P3129057718049590080.a n = A224669 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3129057718049590080.correct : P3129057718049590080.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224669] [A224669.P3129057718049590080.f1, A224669.P3129057718049590080.a, A224669.P10216079767707608740.a] [A000045, A000045.P11838749114346432762.a, A022125, A022125.P18225723885497896601.a]

end A224669

/-! ## A224669.P631021758389696449

`A026390(n+1)+A022090(n+2)`
-/

namespace A224669.P631021758389696449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026390 (n + 1) + A022090 (n + 2)

end

end A224669.P631021758389696449

namespace A224669

/-- `A026390(n+1)+A022090(n+2)` -/
def P631021758389696449.Spec : Prop :=
  ∀ n, P631021758389696449.a n = A224669 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P631021758389696449.correct : P631021758389696449.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224669] [A224669.P631021758389696449.a, A224669.P10216079767707608740.a] [A022090, A022090.P11598192138682998904.a, A026390, A026390.P818970751127582823.a, A000045, A000045.P11838749114346432762.a]

end A224669

/-! ## A224669.P2038894644355920707

`A206417(n+2)+A022092(n+2)`
-/

namespace A224669.P2038894644355920707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206417 (n + 2) + A022092 (n + 2)

end

end A224669.P2038894644355920707

namespace A224669

/-- `A206417(n+2)+A022092(n+2)` -/
def P2038894644355920707.Spec : Prop :=
  ∀ n, P2038894644355920707.a n = A224669 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2038894644355920707.correct : P2038894644355920707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224669] [A224669.P2038894644355920707.a, A224669.P10216079767707608740.a] [A022092, A022092.P12154545116690058814.a, A206417, A206417.P2195007074502506346.a, A000045, A000045.P11838749114346432762.a]

end A224669

/-! ## A224669.P17034289047288464784

`∑[A000032(n+2)+9*A000045(n)]+9`
-/

namespace A224669.P17034289047288464784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 2) + 9 * A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 9

end

end A224669.P17034289047288464784

namespace A224669

/-- `∑[A000032(n+2)+9*A000045(n)]+9` -/
def P17034289047288464784.Spec : Prop :=
  ∀ n, P17034289047288464784.a n = A224669 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17034289047288464784.correct : P17034289047288464784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224669] [A224669.P17034289047288464784.f1, A224669.P17034289047288464784.a, A224669.P10216079767707608740.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A224669

/-! ## A224669.P15945118351051732109

`A206417(n+1)+A185691(n)+A000032(n)`
-/

namespace A224669.P15945118351051732109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206417 (n + 1) + (A185691 n + A000032 n)

end

end A224669.P15945118351051732109

namespace A224669

/-- `A206417(n+1)+A185691(n)+A000032(n)` -/
def P15945118351051732109.Spec : Prop :=
  ∀ n, P15945118351051732109.a n = A224669 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15945118351051732109.correct : P15945118351051732109.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224669] [A224669.P15945118351051732109.a, A224669.P10216079767707608740.a] [A000032, A000032.P8352177345629330861.a, A185691, A185691.P5650969394531008940.a, A206417, A206417.P2195007074502506346.a, A000045, A000045.P11838749114346432762.a]

end A224669

/-! ## A224669.P2293730053338396193

`A184959(n+1)+A206417(n+2)-A000045(n)`
-/

namespace A224669.P2293730053338396193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184959 (n + 1) + (A206417 (n + 2) - A000045 n)

end

end A224669.P2293730053338396193

namespace A224669

/-- `A184959(n+1)+A206417(n+2)-A000045(n)` -/
def P2293730053338396193.Spec : Prop :=
  ∀ n, P2293730053338396193.a n = A224669 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2293730053338396193.correct : P2293730053338396193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224669] [A224669.P2293730053338396193.a, A224669.P10216079767707608740.a] [A000045, A000045.P11838749114346432762.a, A184959, A184959.P7984108584746166401.a, A206417, A206417.P2195007074502506346.a]

end A224669

/-!
# A224670: Number of (n+1) X 3 0..2 matrices with each 2 X 2 subblock idempotent.

The programs for A224670, the canonical program `A224670.P2195628655161788300` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224670 has offset 1).

The definition of A224670 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 471 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224670.P5563228069278099320

`ogf((25-50x+x^2+44x^3-21x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A224670.P5563228069278099320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [25, -50, 1, 44, -21] [1, -4, 5, -1, -2, 1] n

end

end A224670.P5563228069278099320

namespace A224670

/-- `ogf((25-50x+x^2+44x^3-21x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P5563228069278099320.Spec : Prop :=
  ∀ n, P5563228069278099320.a n = A224670 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5563228069278099320.correct : P5563228069278099320.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224670, Nat.add_sub_cancel, A224670.P5563228069278099320.a, A224670.P2195628655161788300.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A224670

/-! ## A224670.P2195628655161788300

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=25, a(1)=50, a(2)=76, a(3)=123, a(4)=191`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224670

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P2195628655161788300.Spec : Prop :=
  ∀ n, P2195628655161788300.a n = A224670 (n + 1)

theorem P2195628655161788300.correct : P2195628655161788300.Spec := by
  intro n
  simp only [A224670, Nat.add_sub_cancel]

end A224670

/-! ## A224670.P8999023482087526456

`A224545(1+n)-A020639(A160713(n))`
-/

namespace A224670.P8999023482087526456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224545 (1 + n) - A020639 (A160713 n).toNat

end

end A224670.P8999023482087526456

namespace A224670

/-- `A224545(1+n)-A020639(A160713(n))` -/
def P8999023482087526456.Spec : Prop :=
  ∀ n, P8999023482087526456.a n = A224670 (n + 1)

end A224670

/-! ## A224670.P6776899247439377118

`A224545(n+1)-A020639(A008864(n+1))`
-/

namespace A224670.P6776899247439377118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224545 (n + 1) - A020639 (A008864 (n + 1)).toNat

end

end A224670.P6776899247439377118

namespace A224670

/-- `A224545(n+1)-A020639(A008864(n+1))` -/
def P6776899247439377118.Spec : Prop :=
  ∀ n, P6776899247439377118.a n = A224670 (n + 1)

end A224670

/-! ## A224670.P6898582718568902070

`A224545(n+1)-A020639(A031131(n+1))`
-/

namespace A224670.P6898582718568902070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224545 (n + 1) - A020639 (A031131 (n + 1)).toNat

end

end A224670.P6898582718568902070

namespace A224670

/-- `A224545(n+1)-A020639(A031131(n+1))` -/
def P6898582718568902070.Spec : Prop :=
  ∀ n, P6898582718568902070.a n = A224670 (n + 1)

end A224670

/-! ## A224670.P392531970097047280

`A224545(n+1)-A053669(A003627(n+1))`
-/

namespace A224670.P392531970097047280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224545 (n + 1) - A053669 (A003627 (n + 1)).toNat

end

end A224670.P392531970097047280

namespace A224670

/-- `A224545(n+1)-A053669(A003627(n+1))` -/
def P392531970097047280.Spec : Prop :=
  ∀ n, P392531970097047280.a n = A224670 (n + 1)

end A224670

/-! ## A224670.P15234509219430177638

`A224545(n+1)-A085058(A061142(n+1))`
-/

namespace A224670.P15234509219430177638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224545 (n + 1) - A085058 (A061142 (n + 1)).toNat

end

end A224670.P15234509219430177638

namespace A224670

/-- `A224545(n+1)-A085058(A061142(n+1))` -/
def P15234509219430177638.Spec : Prop :=
  ∀ n, P15234509219430177638.a n = A224670 (n + 1)

end A224670

/-! ## A224670.P12854002393798516362

`A224545(n+1)-A020639(A050475(A114896(n)))`
-/

namespace A224670.P12854002393798516362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224545 (n + 1) - A020639 (A050475 (A114896 n).toNat).toNat

end

end A224670.P12854002393798516362

namespace A224670

/-- `A224545(n+1)-A020639(A050475(A114896(n)))` -/
def P12854002393798516362.Spec : Prop :=
  ∀ n, P12854002393798516362.a n = A224670 (n + 1)

end A224670

/-! ## A224670.P9013592142243425003

`A224545(n+1)-A178815(n+1)`
-/

namespace A224670.P9013592142243425003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224545 (n + 1) - A178815 (n + 1)

end

end A224670.P9013592142243425003

namespace A224670

/-- `A224545(n+1)-A178815(n+1)` -/
def P9013592142243425003.Spec : Prop :=
  ∀ n, P9013592142243425003.a n = A224670 (n + 1)

end A224670

/-! ## A224670.P11593814251578277621

`A224545(n+1)-A085058(A025487(n+1))`
-/

namespace A224670.P11593814251578277621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224545 (n + 1) - A085058 (A025487 (n + 1)).toNat

end

end A224670.P11593814251578277621

namespace A224670

/-- `A224545(n+1)-A085058(A025487(n+1))` -/
def P11593814251578277621.Spec : Prop :=
  ∀ n, P11593814251578277621.a n = A224670 (n + 1)

end A224670

/-!
# A224671: Number of (n+1) X 4 0..2 matrices with each 2 X 2 subblock idempotent.

The programs for A224671, the canonical program `A224671.P8130401765974751726` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224671 has offset 1).

The definition of A224671 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 470 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224671.P3138515332954610274

`ogf((41-88x+9x^2+77x^3-41x^4+x^5)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A224671.P3138515332954610274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [41, -88, 9, 77, -41, 1] [1, -4, 5, -1, -2, 1] n

end

end A224671.P3138515332954610274

namespace A224671

/-- `ogf((41-88x+9x^2+77x^3-41x^4+x^5)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P3138515332954610274.Spec : Prop :=
  ∀ n, P3138515332954610274.a n = A224671 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3138515332954610274.correct : P3138515332954610274.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224671, Nat.add_sub_cancel, A224671.P3138515332954610274.a, A224671.P8130401765974751726.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A224671

/-! ## A224671.P8130401765974751726

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=41, a(1)=76, a(2)=108, a(3)=170, a(4)=257, a(5)=398`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224671

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P8130401765974751726.Spec : Prop :=
  ∀ n, P8130401765974751726.a n = A224671 (n + 1)

theorem P8130401765974751726.correct : P8130401765974751726.Spec := by
  intro n
  simp only [A224671, Nat.add_sub_cancel]

end A224671

/-! ## A224671.P17263569653668357128

`A224676(∑[n+2]+4)`
-/

namespace A224671.P17263569653668357128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224676 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A224671.P17263569653668357128

namespace A224671

/-- `A224676(∑[n+2]+4)` -/
def P17263569653668357128.Spec : Prop :=
  ∀ n, P17263569653668357128.a n = A224671 (n + 1)

end A224671

/-!
# A224672: Number of (n+1) X 5 0..2 matrices with each 2 X 2 subblock idempotent.

The programs for A224672, the canonical program `A224672.P3430437127889238306` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224672 has offset 1).

The definition of A224672 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 470 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224672.P1106531529518154622

`ogf((70-157x+28x^2+125x^3-72x^4+3x^5)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A224672.P1106531529518154622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [70, -157, 28, 125, -72, 3] [1, -4, 5, -1, -2, 1] n

end

end A224672.P1106531529518154622

namespace A224672

/-- `ogf((70-157x+28x^2+125x^3-72x^4+3x^5)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P1106531529518154622.Spec : Prop :=
  ∀ n, P1106531529518154622.a n = A224672 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1106531529518154622.correct : P1106531529518154622.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224672, Nat.add_sub_cancel, A224672.P1106531529518154622.a, A224672.P3430437127889238306.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A224672

/-! ## A224672.P3430437127889238306

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=70, a(1)=123, a(2)=170, a(3)=260, a(4)=381, a(5)=573`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224672

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P3430437127889238306.Spec : Prop :=
  ∀ n, P3430437127889238306.a n = A224672 (n + 1)

theorem P3430437127889238306.correct : P3430437127889238306.Spec := by
  intro n
  simp only [A224672, Nat.add_sub_cancel]

end A224672

/-! ## A224672.P3868823001837243422

`A224676(∑[n+3]+7)`
-/

namespace A224672.P3868823001837243422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224676 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A224672.P3868823001837243422

namespace A224672

/-- `A224676(∑[n+3]+7)` -/
def P3868823001837243422.Spec : Prop :=
  ∀ n, P3868823001837243422.a n = A224672 (n + 1)

end A224672

/-!
# A224673: Number of (n+1) X 6 0..2 matrices with each 2 X 2 subblock idempotent.

The programs for A224673, the canonical program `A224673.P5885818256906925069` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224673 has offset 1).

The definition of A224673 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 469 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224673.P12234786155072952623

`ogf((115-269x+68x^2+193x^3-118x^4+6x^5)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A224673.P12234786155072952623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [115, -269, 68, 193, -118, 6] [1, -4, 5, -1, -2, 1] n

end

end A224673.P12234786155072952623

namespace A224673

/-- `ogf((115-269x+68x^2+193x^3-118x^4+6x^5)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P12234786155072952623.Spec : Prop :=
  ∀ n, P12234786155072952623.a n = A224673 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12234786155072952623.correct : P12234786155072952623.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224673, Nat.add_sub_cancel, A224673.P12234786155072952623.a, A224673.P5885818256906925069.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A224673

/-! ## A224673.P5885818256906925069

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=115, a(1)=191, a(2)=257, a(3)=381, a(4)=542, a(5)=793`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224673

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P5885818256906925069.Spec : Prop :=
  ∀ n, P5885818256906925069.a n = A224673 (n + 1)

theorem P5885818256906925069.correct : P5885818256906925069.Spec := by
  intro n
  simp only [A224673, Nat.add_sub_cancel]

end A224673

/-! ## A224673.P18377748147237189484

`A224676(∑[n+4]+11)`
-/

namespace A224673.P18377748147237189484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224676 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A224673.P18377748147237189484

namespace A224673

/-- `A224676(∑[n+4]+11)` -/
def P18377748147237189484.Spec : Prop :=
  ∀ n, P18377748147237189484.a n = A224673 (n + 1)

end A224673

/-!
# A224674: Number of (n+1) X 7 0..2 matrices with each 2 X 2 subblock idempotent.

The programs for A224674, the canonical program `A224674.P9697979681187530661` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224674 has offset 1).

The definition of A224674 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 470 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224674.P9697979681187530661

`ogf((189-456x+143x^2+292x^3-187x^4+10x^5)/(1-4x+5x^2-x^3-2x^4+x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224674

/-- `ogf((189-456x+143x^2+292x^3-187x^4+10x^5)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P9697979681187530661.Spec : Prop :=
  ∀ n, P9697979681187530661.a n = A224674 (n + 1)

theorem P9697979681187530661.correct : P9697979681187530661.Spec := by
  intro n
  simp only [A224674, Nat.add_sub_cancel]

end A224674

/-! ## A224674.P15579843570297209476

`A224676(A166136(n+4))`
-/

namespace A224674.P15579843570297209476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224676 (A166136 (n + 4)).toNat

end

end A224674.P15579843570297209476

namespace A224674

/-- `A224676(A166136(n+4))` -/
def P15579843570297209476.Spec : Prop :=
  ∀ n, P15579843570297209476.a n = A224674 (n + 1)

end A224674

/-! ## A224674.P13271189990596047674

`A224676(A374007(n+1))`
-/

namespace A224674.P13271189990596047674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224676 (A374007 (n + 1)).toNat

end

end A224674.P13271189990596047674

namespace A224674

/-- `A224676(A374007(n+1))` -/
def P13271189990596047674.Spec : Prop :=
  ∀ n, P13271189990596047674.a n = A224674 (n + 1)

end A224674

/-!
# A224675: Number of (n+1) X 8 0..2 matrices with each 2 X 2 subblock idempotent.

The programs for A224675, the canonical program `A224675.P6669941202598013641` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224675 has offset 1).

The definition of A224675 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 469 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224675.P6669941202598013641

`ogf((308-762x+277x^2+438x^3-291x^4+15x^5)/(1-4x+5x^2-x^3-2x^4+x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224675

/-- `ogf((308-762x+277x^2+438x^3-291x^4+15x^5)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P6669941202598013641.Spec : Prop :=
  ∀ n, P6669941202598013641.a n = A224675 (n + 1)

theorem P6669941202598013641.correct : P6669941202598013641.Spec := by
  intro n
  simp only [A224675, Nat.add_sub_cancel]

end A224675

/-! ## A224675.P6809547202064289914

`A224676(A056119(n)+28)`
-/

namespace A224675.P6809547202064289914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224676 (A056119 n + 28).toNat

end

end A224675.P6809547202064289914

namespace A224675

/-- `A224676(A056119(n)+28)` -/
def P6809547202064289914.Spec : Prop :=
  ∀ n, P6809547202064289914.a n = A224675 (n + 1)

end A224675

/-! ## A224675.P755643729821994833

`A224676(A374008(n+1))`
-/

namespace A224675.P755643729821994833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224676 (A374008 (n + 1)).toNat

end

end A224675.P755643729821994833

namespace A224675

/-- `A224676(A374008(n+1))` -/
def P755643729821994833.Spec : Prop :=
  ∀ n, P755643729821994833.a n = A224675 (n + 1)

end A224675

/-!
# A224677: Number of compositions of n*(n+1)/2 into sums of positive triangular numbers.

The programs for A224677, there is no canonical definition to state claims against.
-/

/-! ## A224677.P9637094235405618319

`A023361(n*(n+1)/2)`
-/

namespace A224677.P9637094235405618319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023361 (SequenceMachineLib.roundAway ((n * (n + 1) : ℚ) / 2)).toNat

end

end A224677.P9637094235405618319

/-! ## A224677.P594884363872120051

`A348529(∑[n])+1`
-/

namespace A224677.P594884363872120051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348529 (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A224677.P594884363872120051

/-! ## A224677.P7715412941700251781

`A023361(lt[col(n), 1])`
-/

namespace A224677.P7715412941700251781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023361 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A224677.P7715412941700251781

/-!
# A224679: Number of compositions of n^2 into sums of positive triangular numbers.

The programs for A224679, there is no canonical definition to state claims against.
-/

/-! ## A224679.P6501696390051866000

`A023361(n²)`
-/

namespace A224679.P6501696390051866000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023361 (n ^ 2)

end

end A224679.P6501696390051866000

/-!
# A224680: a(n) = A224678(n^2).

The programs for A224680, there is no canonical definition to state claims against.
-/

/-! ## A224680.P3655551091141961869

`A224678((n+1)²)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A224680.P3655551091141961869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224678 ((n + 1) ^ 2)

end

end A224680.P3655551091141961869

/-! ## A224680.P14812056829088136552

`record[A224678(A000174(n)²)]`
-/

namespace A224680.P14812056829088136552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224678 (A000174 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224680.P14812056829088136552

/-! ## A224680.P1859217258072478999

`record[A224678(A328399(n)²)]`
-/

namespace A224680.P1859217258072478999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224678 (A328399 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224680.P1859217258072478999

/-!
# A224681: G.f.: exp( Sum_{n>=1} A224678(n^2) * x^n/n ).

The programs for A224681, there is no canonical definition to state claims against.
-/

/-! ## A224681.P15191335149510772132

`A096072(or(1, n!))`
-/

namespace A224681.P15191335149510772132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096072 (Nat.lor 1 (Nat.factorial n))

end

end A224681.P15191335149510772132

/-!
# A224682: Number of (n+4)X(n+4) 0..1 matrices with each 5X5 subblock idempotent.

The programs for A224682, there is no canonical definition to state claims against.
-/

/-! ## A224682.P3652757301953205377

`A224690(∑[4*n]+1)`
-/

namespace A224682.P3652757301953205377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224690 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224682.P3652757301953205377

/-!
# A224683: Number of (n+4)X5 0..1 matrices with each 5X5 subblock idempotent.

The programs for A224683, there is no canonical definition to state claims against.
-/

/-! ## A224683.P14748030916730915780

`A224690(1+∑[n])`
-/

namespace A224683.P14748030916730915780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224690 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A224683.P14748030916730915780

/-!
# A224684: Number of (n+4)X6 0..1 matrices with each 5X5 subblock idempotent.

The programs for A224684, there is no canonical definition to state claims against.
-/

/-! ## A224684.P401160577536245836

`A224690(2+∑[1+n])`
-/

namespace A224684.P401160577536245836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224690 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A224684.P401160577536245836

/-!
# A224685: Number of (n+4) X 7 0..1 matrices with each 5 X 5 subblock idempotent.

The programs for A224685, there is no canonical definition to state claims against.
-/

/-! ## A224685.P17747404828933519138

`A224690(∑[2+n]+4)`
-/

namespace A224685.P17747404828933519138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224690 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A224685.P17747404828933519138

/-!
# A224686: Number of (n+4) X 8 0..1 matrices with each 5 X 5 subblock idempotent.

The programs for A224686, there is no canonical definition to state claims against.
-/

/-! ## A224686.P11419691293453226113

`A224690(∑[n+3]+7)`
-/

namespace A224686.P11419691293453226113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224690 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A224686.P11419691293453226113

/-!
# A224687: Number of (n+4) X 9 0..1 matrices with each 5 X 5 subblock idempotent.

The programs for A224687, there is no canonical definition to state claims against.
-/

/-! ## A224687.P3368032947436579985

`A224690(∑[n+4]+11)`
-/

namespace A224687.P3368032947436579985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224690 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A224687.P3368032947436579985

/-!
# A224688: Number of (n+4) X 10 0..1 matrices with each 5 X 5 subblock idempotent.

The programs for A224688, there is no canonical definition to state claims against.
-/

/-! ## A224688.P3326707403633070645

`A224690(A166136(n+4))`
-/

namespace A224688.P3326707403633070645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224690 (A166136 (n + 4)).toNat

end

end A224688.P3326707403633070645

/-! ## A224688.P8093535385674403581

`A224690(A374007(n+1))`
-/

namespace A224688.P8093535385674403581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224690 (A374007 (n + 1)).toNat

end

end A224688.P8093535385674403581

/-!
# A224689: Number of (n+4) X 11 0..1 matrices with each 5 X 5 subblock idempotent.

The programs for A224689, there is no canonical definition to state claims against.
-/

/-! ## A224689.P3406028202095205970

`A224690(A167487(5+n))`
-/

namespace A224689.P3406028202095205970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224690 (A167487 (5 + n)).toNat

end

end A224689.P3406028202095205970

/-! ## A224689.P8845170390369972967

`A224690(A374008(n+1))`
-/

namespace A224689.P8845170390369972967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224690 (A374008 (n + 1)).toNat

end

end A224689.P8845170390369972967

/-!
# A224691: Numbers n such that (13^n - 4^n)/9 is prime.

The programs for A224691, there is no canonical definition to state claims against.
-/

/-! ## A224691.P9646713213465175638

`A006530(5*(10^n-a(n-1)))` with `a(0)=2`
-/

namespace A224691.P9646713213465175638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A006530 (5 * ((10 ^ n : ℤ) - a (n - 1))).toNat

end

end A224691.P9646713213465175638

/-!
# A224692: Expansion of (1+5*x+7*x^2-x^3)/((1-2*x^2)*(1-x)*(1+x)).

The programs for A224692, the canonical program `A224692.P10613662654404712952` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224692 has offset 0).

The definition of A224692 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+5x+7x^2-x^3)/(1-3x^2+2x^4))` (program `A224692.P10613662654404712952`, by `A224692.P10613662654404712952.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A224692.P10613662654404712952

`ogf((1+5x+7x^2-x^3)/(1-3x^2+2x^4))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224692

/-- `ogf((1+5x+7x^2-x^3)/(1-3x^2+2x^4))` -/
def P10613662654404712952.Spec : Prop :=
  ∀ n, P10613662654404712952.a n = A224692 n

theorem P10613662654404712952.correct : P10613662654404712952.Spec := by
  intro n
  simp only [A224692]

end A224692

/-! ## A224692.P17850448130073660375

`9*2^floor(n/2)-2*(-1)^n-6`
-/

namespace A224692.P17850448130073660375
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  9 * (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ) - (2 * (-1) ^ n : ℚ) - 6

end

end A224692.P17850448130073660375

namespace A224692

/-- `9*2^floor(n/2)-2*(-1)^n-6` -/
def P17850448130073660375.Spec : Prop :=
  ∀ n, P17850448130073660375.a n = (A224692 n : ℚ)

end A224692

/-! ## A224692.P13595497677368430280

`3*a(n-2)-2*a(n-4)` with `a(0)=1, a(1)=5, a(2)=10, a(3)=14`
-/

namespace A224692.P13595497677368430280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 10, 14] fun n a =>
  3 * a (n - 2) - 2 * a (n - 4)

end

end A224692.P13595497677368430280

namespace A224692

/-- `3*a(n-2)-2*a(n-4)` -/
def P13595497677368430280.Spec : Prop :=
  ∀ n, P13595497677368430280.a n = A224692 n

/-- Found by the tactic `generating_function`. -/
theorem P13595497677368430280.correct : P13595497677368430280.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224692, Nat.add_sub_cancel, A224692.P13595497677368430280.a, A224692.P10613662654404712952.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A224692

/-! ## A224692.P17813760064119107704

`2*(a(n-2)+(-1)^n+3)` with `a(0)=1, a(1)=5`
-/

namespace A224692.P17813760064119107704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  2 * (a (n - 2) + ((-1) ^ n + 3))

end

end A224692.P17813760064119107704

namespace A224692

/-- `2*(a(n-2)+(-1)^n+3)` -/
def P17813760064119107704.Spec : Prop :=
  ∀ n, P17813760064119107704.a n = A224692 n

/-- Found by the tactic `generating_function`. -/
theorem P17813760064119107704.correct : P17813760064119107704.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224692, Nat.add_sub_cancel, A224692.P17813760064119107704.a, A224692.P10613662654404712952.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A224692

/-! ## A224692.P9127066646018410117

`A040001(n)*A053209(A110654(n))`
-/

namespace A224692.P9127066646018410117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 n * A053209 (A110654 n).toNat

end

end A224692.P9127066646018410117

namespace A224692

/-- `A040001(n)*A053209(A110654(n))` -/
def P9127066646018410117.Spec : Prop :=
  ∀ n, P9127066646018410117.a n = A224692 n

end A224692

/-! ## A224692.P17691562549114315964

`∪[A048491(n), A053209(n)]`
-/

namespace A224692.P17691562549114315964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048491 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053209 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A224692.P17691562549114315964

namespace A224692

/-- `∪[A048491(n), A053209(n)]` -/
def P17691562549114315964.Spec : Prop :=
  ∀ n, (P17691562549114315964.a n : ℤ) = A224692 n

end A224692

/-! ## A224692.P15193875680681050579

`abs(A016116(n)-(A220753(n)+A083416(n+1)))`
-/

namespace A224692.P15193875680681050579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A016116 n - (A220753 n + A083416 (n + 1))|

end

end A224692.P15193875680681050579

namespace A224692

/-- `abs(A016116(n)-(A220753(n)+A083416(n+1)))` -/
def P15193875680681050579.Spec : Prop :=
  ∀ n, P15193875680681050579.a n = A224692 n

end A224692

/-!
# A224693: Smallest prime p such that p > gpf(p+1) > gpf(p+2) > ... > gpf(p+n) where gpf(m) is the greatest prime factor of m.

The programs for A224693, there is no canonical definition to state claims against.
-/

/-! ## A224693.P12187159425344211006

`A194603(A222568(n+1)+A074286(n+1)+1)`
-/

namespace A224693.P12187159425344211006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194603 (A222568 (n + 1) + A074286 (n + 1) + 1).toNat

end

end A224693.P12187159425344211006

/-!
# A224694: Numbers n such that n^2 AND n = 0, where AND is the bitwise logical AND operator.

The programs for A224694, the canonical program `A224694.P17491899543447405551` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224694 has offset 1).

The definition of A224694 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2811 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224694.P12020790059812358985

`filter[2*n, and(#, #²)+1]`
-/

namespace A224694.P12020790059812358985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Nat.land (f1 j) (f1 j ^ 2) + 1 = 1) n)

end

end A224694.P12020790059812358985

namespace A224694

/-- `filter[2*n, and(#, #²)+1]` -/
def P12020790059812358985.Spec : Prop :=
  ∀ n, (P12020790059812358985.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P10457777027487326864

`filter[2*n, 1-and(#, #²)]`
-/

namespace A224694.P10457777027487326864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => 1 - (Nat.land (f1 j) (f1 j ^ 2) : ℤ) = 1) n)

end

end A224694.P10457777027487326864

namespace A224694

/-- `filter[2*n, 1-and(#, #²)]` -/
def P10457777027487326864.Spec : Prop :=
  ∀ n, (P10457777027487326864.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P6486373581435772734

`record[gcd(2*n, xor(n, n²))]`
-/

namespace A224694.P6486373581435772734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 * n) (Nat.xor n (n ^ 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224694.P6486373581435772734

namespace A224694

/-- `record[gcd(2*n, xor(n, n²))]` -/
def P6486373581435772734.Spec : Prop :=
  ∀ n, (P6486373581435772734.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P17491899543447405551

`2*eq[0, and(n, 2*n²)]`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224694

/-- `2*eq[0, and(n, 2*n²)]` -/
def P17491899543447405551.Spec : Prop :=
  ∀ n, (P17491899543447405551.a n : ℤ) = A224694 (n + 1)

theorem P17491899543447405551.correct : P17491899543447405551.Spec := by
  intro n
  simp only [A224694, Nat.add_sub_cancel]

end A224694

/-! ## A224694.P17438161502499752442

`2*lt[and(2*n, (2*n)²), 1]`
-/

namespace A224694.P17438161502499752442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (2 * n) ((2 * n) ^ 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A224694.P17438161502499752442

namespace A224694

/-- `2*lt[and(2*n, (2*n)²), 1]` -/
def P17438161502499752442.Spec : Prop :=
  ∀ n, (P17438161502499752442.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P15871692578498744651

`2*eq[A069932(2*n+1), A253719(2*n)]`
-/

namespace A224694.P15871692578498744651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069932 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253719 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A224694.P15871692578498744651

namespace A224694

/-- `2*eq[A069932(2*n+1), A253719(2*n)]` -/
def P15871692578498744651.Spec : Prop :=
  ∀ n, (P15871692578498744651.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P15721893469785317430

`eq[0, and(n, n²)]`
-/

namespace A224694.P15721893469785317430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A224694.P15721893469785317430

namespace A224694

/-- `eq[0, and(n, n²)]` -/
def P15721893469785317430.Spec : Prop :=
  ∀ n, (P15721893469785317430.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P9798790466543248821

`lt[and(n, n²), 1]`
-/

namespace A224694.P9798790466543248821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (n ^ 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A224694.P9798790466543248821

namespace A224694

/-- `lt[and(n, n²), 1]` -/
def P9798790466543248821.Spec : Prop :=
  ∀ n, (P9798790466543248821.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P12100322885622265576

`eq[n, xor(n²+n, n²)]`
-/

namespace A224694.P12100322885622265576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n ^ 2 + n) (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A224694.P12100322885622265576

namespace A224694

/-- `eq[n, xor(n²+n, n²)]` -/
def P12100322885622265576.Spec : Prop :=
  ∀ n, (P12100322885622265576.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P6200483413737166345

`lt[or(-(n+1), n²), -n]`
-/

namespace A224694.P6200483413737166345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (-(n + 1 : ℤ)) (n ^ 2 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A224694.P6200483413737166345

namespace A224694

/-- `lt[or(-(n+1), n²), -n]` -/
def P6200483413737166345.Spec : Prop :=
  ∀ n, (P6200483413737166345.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P9994849009631024131

`eq[0, and(n, n*(n+1))-n]`
-/

namespace A224694.P9994849009631024131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land n (n * (n + 1)) : ℤ) - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A224694.P9994849009631024131

namespace A224694

/-- `eq[0, and(n, n*(n+1))-n]` -/
def P9994849009631024131.Spec : Prop :=
  ∀ n, (P9994849009631024131.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P17147932847471849489

`lt[n-1, and(n, n*(n+1))]`
-/

namespace A224694.P17147932847471849489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (n * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A224694.P17147932847471849489

namespace A224694

/-- `lt[n-1, and(n, n*(n+1))]` -/
def P17147932847471849489.Spec : Prop :=
  ∀ n, (P17147932847471849489.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P4823836038878171972

`lcm(2, eq[n, and(n, n*(n+1))])`
-/

namespace A224694.P4823836038878171972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (n * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A224694.P4823836038878171972

namespace A224694

/-- `lcm(2, eq[n, and(n, n*(n+1))])` -/
def P4823836038878171972.Spec : Prop :=
  ∀ n, (P4823836038878171972.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P10949767413917112346

`eq[1, C(and(n, n*(n+1)), n)]`
-/

namespace A224694.P10949767413917112346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.land n (n * (n + 1))) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A224694.P10949767413917112346

namespace A224694

/-- `eq[1, C(and(n, n*(n+1)), n)]` -/
def P10949767413917112346.Spec : Prop :=
  ∀ n, (P10949767413917112346.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P11873446790053686325

`lt[xor(n²+n, n²), n+1]`
-/

namespace A224694.P11873446790053686325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n ^ 2 + n) (n ^ 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A224694.P11873446790053686325

namespace A224694

/-- `lt[xor(n²+n, n²), n+1]` -/
def P11873446790053686325.Spec : Prop :=
  ∀ n, (P11873446790053686325.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P6438939968861667016

`eq[0, -and(2*n, n*2*n)]`
-/

namespace A224694.P6438939968861667016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Nat.land (2 * n) (n * (2 * n)) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A224694.P6438939968861667016

namespace A224694

/-- `eq[0, -and(2*n, n*2*n)]` -/
def P6438939968861667016.Spec : Prop :=
  ∀ n, (P6438939968861667016.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P8530872494243141084

`lt[and(n, sqrt(n*n^3))+1, 2]`
-/

namespace A224694.P8530872494243141084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (SequenceMachineLib.roundAway (Real.sqrt (n * n ^ 3 : ℝ))) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A224694.P8530872494243141084

namespace A224694

/-- `lt[and(n, sqrt(n*n^3))+1, 2]` -/
def P8530872494243141084.Spec : Prop :=
  ∀ n, (P8530872494243141084.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P8180829423943890362

`eq[n+1, -or(-(n+1), n²)]`
-/

namespace A224694.P8180829423943890362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor (-(n + 1 : ℤ)) (n ^ 2 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A224694.P8180829423943890362

namespace A224694

/-- `eq[n+1, -or(-(n+1), n²)]` -/
def P8180829423943890362.Spec : Prop :=
  ∀ n, (P8180829423943890362.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P6856469543051104082

`eq[1, 1-and(2*n, n*2*n)]`
-/

namespace A224694.P6856469543051104082
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.land (2 * n) (n * (2 * n)) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A224694.P6856469543051104082

namespace A224694

/-- `eq[1, 1-and(2*n, n*2*n)]` -/
def P6856469543051104082.Spec : Prop :=
  ∀ n, (P6856469543051104082.a n : ℤ) = A224694 (n + 1)

end A224694

/-! ## A224694.P11386811657991158436

`eq[0, 2*and(2*n, n*2*n)]`
-/

namespace A224694.P11386811657991158436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.land (2 * n) (n * (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A224694.P11386811657991158436

namespace A224694

/-- `eq[0, 2*and(2*n, n*2*n)]` -/
def P11386811657991158436.Spec : Prop :=
  ∀ n, (P11386811657991158436.a n : ℤ) = A224694 (n + 1)

end A224694

/-!
# A224695: Pseudoprimes to a twin prime criterion of Aebi and Cairns.

The programs for A224695, there is no canonical definition to state claims against.
-/

/-! ## A224695.P10594205961004506419

`∩[A020136(n+1), A192297(n+1)]`
-/

namespace A224695.P10594205961004506419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192297 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A224695.P10594205961004506419

/-! ## A224695.P3266708303750899490

`∩[A020144(n+1), A192297(n+1)]`
-/

namespace A224695.P3266708303750899490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192297 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A224695.P3266708303750899490

/-! ## A224695.P12392051633112155109

`∩[A020137(n+1), A192297(n+1)]`
-/

namespace A224695.P12392051633112155109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020137 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192297 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A224695.P12392051633112155109

/-! ## A224695.P3575425618717207317

`∩[A020160(n+1), A192297(n+1)]`
-/

namespace A224695.P3575425618717207317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020160 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192297 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A224695.P3575425618717207317

/-! ## A224695.P9521151468419212197

`∩[A020192(n+1), A192297(n+1)]`
-/

namespace A224695.P9521151468419212197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020192 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192297 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A224695.P9521151468419212197

/-! ## A224695.P11649274951070603232

`∩[A122781(n+1), A192297(n+1)]`
-/

namespace A224695.P11649274951070603232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122781 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192297 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A224695.P11649274951070603232

/-! ## A224695.P18167148054819191548

`∩[A122785(n+1), A192297(n+1)]`
-/

namespace A224695.P18167148054819191548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122785 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192297 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A224695.P18167148054819191548

/-! ## A224695.P15328510380867062541

`∩[A192297(n+1), A306259(n+1)]`
-/

namespace A224695.P15328510380867062541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192297 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306259 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A224695.P15328510380867062541

/-!
# A224697: Number A(n,k) of different ways to divide an n X k rectangle into subsquares, considering only the list of parts; square array A(n,k), n >= 0, k >= 0, read by antidiagonals.

The programs for A224697, there is no canonical definition to state claims against.
-/

/-! ## A224697.P3009308407424155030

`row(row(A268239(A067059(n))))`
-/

namespace A224697.P3009308407424155030
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.triRow (A268239 (A067059 n).toNat).toNat)

end

end A224697.P3009308407424155030

/-!
# A224698: Tribonacci triangle by rows, generated from (1, 1, 1, 0, 0, 0, ...).

The programs for A224698, there is no canonical definition to state claims against.
-/

/-! ## A224698.P11752824730831801319

`A179749(n+1)-A178798(A118350(n))`
-/

namespace A224698.P11752824730831801319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179749 (n + 1) - A178798 (A118350 n).toNat

end

end A224698.P11752824730831801319

/-! ## A224698.P3533760031313240545

`A179749(n+1)-A340988(A333901(n))`
-/

namespace A224698.P3533760031313240545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179749 (n + 1) - A340988 ((A333901 n).toNat + 91)

end

end A224698.P3533760031313240545

/-! ## A224698.P7705463016559949735

`A179749(n+1)+A178798(A118350(n)+1)`
-/

namespace A224698.P7705463016559949735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179749 (n + 1) + A178798 (A118350 n + 1).toNat

end

end A224698.P7705463016559949735

/-! ## A224698.P11294511637209771343

`A179749(n+1)-A048158(A179748(A175105(n+1)))`
-/

namespace A224698.P11294511637209771343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179749 (n + 1) - A048158 (A179748 (A175105 (n + 1)).toNat).toNat

end

end A224698.P11294511637209771343

/-! ## A224698.P16371857187877224244

`A275987(A179749(n+1)%A062241(n))`
-/

namespace A224698.P16371857187877224244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275987 (Int.tmod (A179749 (n + 1)) (A062241 n)).toNat

end

end A224698.P16371857187877224244

/-!
# A224699: a(n) = smallest k such that there is no square between prime(k) and prime(k+n).

The programs for A224699, there is no canonical definition to state claims against.
-/

/-! ## A224699.P553544661274111724

`fp[A213649(n+1)-1]+1`
-/

namespace A224699.P553544661274111724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213649 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A224699.P553544661274111724

/-! ## A224699.P3379565287568479858

`A000720(p?[A330167(3*n+1)+(n+1)²])`
-/

namespace A224699.P3379565287568479858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330167 (3 * n + 1) + ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A224699.P3379565287568479858

