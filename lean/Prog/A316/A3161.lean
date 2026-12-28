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
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C001
import Seq.B007.C001
import Seq.B008.C001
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A316100: Numbers k such that k is deficient but k+1 is abundant, that is, a deficient number followed by an abundant number.

The programs for A316100, the canonical program `A316100.P8393922168383599559` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A316100 has offset 1).

The definition of A316100 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4058 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A316100.P8393922168383599559

`comp[A294937(n+1)+n]`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A316100

/-- `comp[A294937(n+1)+n]` -/
def P8393922168383599559.Spec : Prop :=
  ∀ n, (P8393922168383599559.a n : ℤ) = A316100 (n + 1)

theorem P8393922168383599559.correct : P8393922168383599559.Spec := by
  intro n
  simp only [A316100, Nat.add_sub_cancel]

end A316100

/-! ## A316100.P11824902121114687027

`comp[n-A187795(n+1)]`
-/

namespace A316100.P11824902121114687027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A187795 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A316100.P11824902121114687027

namespace A316100

/-- `comp[n-A187795(n+1)]` -/
def P11824902121114687027.Spec : Prop :=
  ∀ n, (P11824902121114687027.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P12528329880331534672

`A046667(A224907(n+1))`
-/

namespace A316100.P12528329880331534672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046667 (A224907 (n + 1)).toNat

end

end A316100.P12528329880331534672

namespace A316100

/-- `A046667(A224907(n+1))` -/
def P12528329880331534672.Spec : Prop :=
  ∀ n, P12528329880331534672.a n = A316100 (n + 1)

end A316100

/-! ## A316100.P18151573994034256

`lt[n+1, A004526(A000203(n+1))]`
-/

namespace A316100.P18151573994034256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A000203 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A316100.P18151573994034256

namespace A316100

/-- `lt[n+1, A004526(A000203(n+1))]` -/
def P18151573994034256.Spec : Prop :=
  ∀ n, (P18151573994034256.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P10297157165107293723

`lt[A000040(2*(n+1)), A000040(A000203(n+1))]`
-/

namespace A316100.P10297157165107293723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A000203 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A316100.P10297157165107293723

namespace A316100

/-- `lt[A000040(2*(n+1)), A000040(A000203(n+1))]` -/
def P10297157165107293723.Spec : Prop :=
  ∀ n, (P10297157165107293723.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P13656072687631472782

`lt[A000384(2*(n+1)), A000384(A000203(n+1))]`
-/

namespace A316100.P13656072687631472782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000384 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000384 (A000203 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A316100.P13656072687631472782

namespace A316100

/-- `lt[A000384(2*(n+1)), A000384(A000203(n+1))]` -/
def P13656072687631472782.Spec : Prop :=
  ∀ n, (P13656072687631472782.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P14513366296103713551

`lt[A074384(2*n+3), A074384(A000203(n+1))]`
-/

namespace A316100.P14513366296103713551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074384 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074384 (A000203 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A316100.P14513366296103713551

namespace A316100

/-- `lt[A074384(2*n+3), A074384(A000203(n+1))]` -/
def P14513366296103713551.Spec : Prop :=
  ∀ n, (P14513366296103713551.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P14398130651134817627

`lt[A142433(2*n+3), A142433(A000203(n+1))]`
-/

namespace A316100.P14398130651134817627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142433 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142433 (A000203 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A316100.P14398130651134817627

namespace A316100

/-- `lt[A142433(2*n+3), A142433(A000203(n+1))]` -/
def P14398130651134817627.Spec : Prop :=
  ∀ n, (P14398130651134817627.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P17297750546487793086

`A091194(A217740(n+1)-1)`
-/

namespace A316100.P17297750546487793086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091194 (A217740 (n + 1) - 1).toNat

end

end A316100.P17297750546487793086

namespace A316100

/-- `A091194(A217740(n+1)-1)` -/
def P17297750546487793086.Spec : Prop :=
  ∀ n, P17297750546487793086.a n = A316100 (n + 1)

end A316100

/-! ## A316100.P12647540364080392360

`eq[A060862(n+1)*A136125(n+1), A136125(n+1)]`
-/

namespace A316100.P12647540364080392360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060862 (n + 1) * A136125 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136125 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A316100.P12647540364080392360

namespace A316100

/-- `eq[A060862(n+1)*A136125(n+1), A136125(n+1)]` -/
def P12647540364080392360.Spec : Prop :=
  ∀ n, (P12647540364080392360.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P15345199792132872462

`eq[A317448(n), A341621(n+1)]`
-/

namespace A316100.P15345199792132872462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317448 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341621 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A316100.P15345199792132872462

namespace A316100

/-- `eq[A317448(n), A341621(n+1)]` -/
def P15345199792132872462.Spec : Prop :=
  ∀ n, (P15345199792132872462.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P3842971059728774790

`eq[A079981(n), A341621(n+1)]`
-/

namespace A316100.P3842971059728774790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079981 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341621 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A316100.P3842971059728774790

namespace A316100

/-- `eq[A079981(n), A341621(n+1)]` -/
def P3842971059728774790.Spec : Prop :=
  ∀ n, (P3842971059728774790.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P6880881596737860838

`eq[A287285(n), A341621(n+1)]`
-/

namespace A316100.P6880881596737860838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287285 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341621 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A316100.P6880881596737860838

namespace A316100

/-- `eq[A287285(n), A341621(n+1)]` -/
def P6880881596737860838.Spec : Prop :=
  ∀ n, (P6880881596737860838.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P9128176310703680262

`eq[A016724(n), A064162(n+1)]`
-/

namespace A316100.P9128176310703680262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016724 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064162 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A316100.P9128176310703680262

namespace A316100

/-- `eq[A016724(n), A064162(n+1)]` -/
def P9128176310703680262.Spec : Prop :=
  ∀ n, (P9128176310703680262.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P5589383188889818924

`eq[A052552(n), A060862(n+1)]`
-/

namespace A316100.P5589383188889818924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052552 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060862 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A316100.P5589383188889818924

namespace A316100

/-- `eq[A052552(n), A060862(n+1)]` -/
def P5589383188889818924.Spec : Prop :=
  ∀ n, (P5589383188889818924.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P5838152246937203396

`eq[A052552(n), A082551(n+1)]`
-/

namespace A316100.P5838152246937203396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052552 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082551 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A316100.P5838152246937203396

namespace A316100

/-- `eq[A052552(n), A082551(n+1)]` -/
def P5838152246937203396.Spec : Prop :=
  ∀ n, (P5838152246937203396.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P7657471745727822282

`eq[A052552(n), A294937(n+1)]`
-/

namespace A316100.P7657471745727822282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052552 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294937 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A316100.P7657471745727822282

namespace A316100

/-- `eq[A052552(n), A294937(n+1)]` -/
def P7657471745727822282.Spec : Prop :=
  ∀ n, (P7657471745727822282.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P3825227677597082645

`eq[A077966(n), A341621(n+1)]`
-/

namespace A316100.P3825227677597082645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077966 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341621 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A316100.P3825227677597082645

namespace A316100

/-- `eq[A077966(n), A341621(n+1)]` -/
def P3825227677597082645.Spec : Prop :=
  ∀ n, (P3825227677597082645.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P1282415782707086310

`eq[A052552(n), A384665(n+1)]`
-/

namespace A316100.P1282415782707086310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052552 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384665 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A316100.P1282415782707086310

namespace A316100

/-- `eq[A052552(n), A384665(n+1)]` -/
def P1282415782707086310.Spec : Prop :=
  ∀ n, (P1282415782707086310.a n : ℤ) = A316100 (n + 1)

end A316100

/-! ## A316100.P17259626577289692700

`eq[A077896(n), A341621(n+1)]`
-/

namespace A316100.P17259626577289692700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077896 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341621 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A316100.P17259626577289692700

namespace A316100

/-- `eq[A077896(n), A341621(n+1)]` -/
def P17259626577289692700.Spec : Prop :=
  ∀ n, (P17259626577289692700.a n : ℤ) = A316100 (n + 1)

end A316100

/-!
# A316101: Sequence a_k of column k shifts left when Weigh transform is applied k times with a_k(n) = n for n<2; square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A316101, there is no canonical definition to state claims against.
-/

/-! ## A316101.P10299857314849293434

`A195174(A069160(A263744(n+1)²))`
-/

namespace A316101.P10299857314849293434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195174 (A069160 (A263744 (n + 1) ^ 2).toNat).toNat

end

end A316101.P10299857314849293434

/-! ## A316101.P8380624635707714831

`A193518(A296512(2*n+3))%A199847(n+1)`
-/

namespace A316101.P8380624635707714831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A193518 (A296512 (2 * n + 3)).toNat) (A199847 (n + 1))

end

end A316101.P8380624635707714831

/-! ## A316101.P10208489715462235088

`A122402(xor(1, A102752(n)))`
-/

namespace A316101.P10208489715462235088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122402 (Int.xor 1 (A102752 n)).toNat

end

end A316101.P10208489715462235088

/-! ## A316101.P6973457900856716417

`A005136(A002262(n)*A303694(n))`
-/

namespace A316101.P6973457900856716417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005136 (A002262 n * A303694 n).toNat

end

end A316101.P6973457900856716417

/-! ## A316101.P2026615193836744929

`A178692(A144209(n))`
-/

namespace A316101.P2026615193836744929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178692 (A144209 n).toNat

end

end A316101.P2026615193836744929

/-!
# A316102: a(n) is the n-th term of the sequence that shifts left by one position when Weigh transform is applied n times; a(0) = 0.

The programs for A316102, there is no canonical definition to state claims against.
-/

/-! ## A316102.P5319415432347374585

`A316101(C(n+n+1, 2)+n)`
-/

namespace A316102.P5319415432347374585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316101 (Nat.choose (n + n + 1) 2 + n)

end

end A316102.P5319415432347374585

/-! ## A316102.P8405366412516755105

`A316101(∑[4*n])`
-/

namespace A316102.P8405366412516755105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316101 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A316102.P8405366412516755105

/-! ## A316102.P6491189198609318805

`A286096(A288578(n))`
-/

namespace A316102.P6491189198609318805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286096 (A288578 n).toNat

end

end A316102.P6491189198609318805

/-!
# A316103: Sequence shifts left when Weigh transform is applied three times with a(n) = n for n<2.

The programs for A316103, there is no canonical definition to state claims against.
-/

/-! ## A316103.P1858692128684262048

`A316101(∑[n+3]+n+3)`
-/

namespace A316103.P1858692128684262048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316101 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A316103.P1858692128684262048

/-! ## A316103.P2985038882897603922

`A008616(A135339(n+1))`
-/

namespace A316103.P2985038882897603922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A135339 (n + 1)).toNat

end

end A316103.P2985038882897603922

/-! ## A316103.P10516379769676551893

`A008676(A360273(n+1))`
-/

namespace A316103.P10516379769676551893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008676 (A360273 (n + 1)).toNat

end

end A316103.P10516379769676551893

/-! ## A316103.P7190049195159149694

`A035942(A289177(n+1))`
-/

namespace A316103.P7190049195159149694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035942 (A289177 (n + 1)).toNat

end

end A316103.P7190049195159149694

/-!
# A316104: Sequence shifts left when Weigh transform is applied four times with a(n) = n for n<2.

The programs for A316104, there is no canonical definition to state claims against.
-/

/-! ## A316104.P4594100321144187585

`A316101(∑[n+5]+5)`
-/

namespace A316104.P4594100321144187585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316101 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A316104.P4594100321144187585

/-!
# A316105: Sequence shifts left when Weigh transform is applied five times with a(n) = n for n<2.

The programs for A316105, there is no canonical definition to state claims against.
-/

/-! ## A316105.P4269286985319268468

`A316101((n+4)²-∑[n+1])`
-/

namespace A316105.P4269286985319268468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316101 ((n + 4) ^ 2 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A316105.P4269286985319268468

/-! ## A316105.P13301255825990489218

`A316101(eq[11, A099375(n)])%(7^n)`
-/

namespace A316105.P13301255825990489218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A316101 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)) (7 ^ n : ℤ)

end

end A316105.P13301255825990489218

/-!
# A316106: Sequence shifts left when Weigh transform is applied six times with a(n) = n for n<2.

The programs for A316106, there is no canonical definition to state claims against.
-/

/-! ## A316106.P3322447282698849601

`A316101(A052905(n+4)-2)`
-/

namespace A316106.P3322447282698849601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316101 (A052905 (n + 4) - 2).toNat

end

end A316106.P3322447282698849601

/-!
# A316107: Sequence shifts left when Weigh transform is applied seven times with a(n) = n for n<2.

The programs for A316107, there is no canonical definition to state claims against.
-/

/-! ## A316107.P6355801530590093415

`A316101(C(8+n, 2)+n)`
-/

namespace A316107.P6355801530590093415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316101 (Nat.choose (8 + n) 2 + n)

end

end A316107.P6355801530590093415

/-!
# A316108: Sequence shifts left when Weigh transform is applied eight times with a(n) = n for n<2.

The programs for A316108, there is no canonical definition to state claims against.
-/

/-! ## A316108.P13606351871352715356

`A316101(A034856(n+8)-7)`
-/

namespace A316108.P13606351871352715356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316101 (A034856 (n + 8) - 7).toNat

end

end A316108.P13606351871352715356

/-!
# A316109: Sequence shifts left when Weigh transform is applied nine times with a(n) = n for n<2.

The programs for A316109, there is no canonical definition to state claims against.
-/

/-! ## A316109.P5768944318417831631

`A316101(A034856(n+9)-8)`
-/

namespace A316109.P5768944318417831631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316101 (A034856 (n + 9) - 8).toNat

end

end A316109.P5768944318417831631

/-!
# A316110: Sequence shifts left when Weigh transform is applied ten times with a(n) = n for n<2.

The programs for A316110, there is no canonical definition to state claims against.
-/

/-! ## A316110.P2002844984118230118

`A316101(A034856(n+10)-9)`
-/

namespace A316110.P2002844984118230118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316101 (A034856 (n + 10) - 9).toNat

end

end A316110.P2002844984118230118

/-!
# A316111: a(n) is the smallest k > 1 such that gcd(k, n^k - n) = 1, for n > 1.

The programs for A316111, there is no canonical definition to state claims against.
-/

/-! ## A316111.P12842978872163380029

`A381805((n+3)!)`
-/

namespace A316111.P12842978872163380029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381805 (Nat.factorial (n + 3))

end

end A316111.P12842978872163380029

/-!
# A316112: Number of leaves in the free pure symmetric multifunction (with empty expressions allowed) with e-number n.

The programs for A316112, there is no canonical definition to state claims against.
-/

/-! ## A316112.P7550956002889879767

`ceil(γ*A317994(n+1))`
-/

namespace A316112.P7550956002889879767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.eulerMascheroniConstant * (A317994 (n + 1) : ℝ)⌉

end

end A316112.P7550956002889879767

/-! ## A316112.P6296838573942183193

`A008619(lcm((-1)^n, A317994(n+1)))`
-/

namespace A316112.P6296838573942183193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (Int.lcm ((-1) ^ n) (A317994 (n + 1)))

end

end A316112.P6296838573942183193

/-! ## A316112.P16259286264235332433

`A318037(abs(abs(A317994(n+1)-n)-n))`
-/

namespace A316112.P16259286264235332433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318037 |(|A317994 (n + 1) - (n : ℤ)| - (n : ℤ))|.toNat

end

end A316112.P16259286264235332433

/-! ## A316112.P7445553541060742380

`A055086(A317994(n+1)+A025444(n))`
-/

namespace A316112.P7445553541060742380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A317994 (n + 1) + A025444 n).toNat

end

end A316112.P7445553541060742380

/-! ## A316112.P11548130815452154644

`A103128(A317994(n+1)+A178334(n))`
-/

namespace A316112.P11548130815452154644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103128 (A317994 (n + 1) + A178334 n).toNat

end

end A316112.P11548130815452154644

/-! ## A316112.P14561496016132824201

`A226762(A000032(C(2, n+2))*A317994(n+1)+1)`
-/

namespace A316112.P14561496016132824201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226762 (A000032 (Nat.choose 2 (n + 2)) * A317994 (n + 1) + 1).toNat

end

end A316112.P14561496016132824201

/-!
# A316114: Distinct terms in A274016.

The programs for A316114, there is no canonical definition to state claims against.
-/

/-! ## A316114.P11518975034385777711

`eq[1, char[A274016(n+2)]]`
-/

namespace A316114.P11518975034385777711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274016 (n + 2)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A316114.P11518975034385777711

/-! ## A316114.P9427759878285329916

`lt[1, char[A274016(floor(n/3)+2)]+1]`
-/

namespace A316114.P9427759878285329916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274016 (⌊(n : ℚ) / 3⌋ + 2).toNat

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f3 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A316114.P9427759878285329916

/-! ## A316114.P13630507443724318127

`lt[1, char[A274016(n+2)]*A065091(n+1)]`
-/

namespace A316114.P13630507443724318127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274016 (n + 2)

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A065091 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A316114.P13630507443724318127

/-! ## A316114.P8541585111879226690

`record[A274016(n+2)%A159000(n+1)]`
-/

namespace A316114.P8541585111879226690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A274016 (n + 2)) (A159000 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316114.P8541585111879226690

/-!
# A316115: Numbers k such that A274016(k) = k - 1.

The programs for A316115, there is no canonical definition to state claims against.
-/

/-! ## A316115.P5604702923969769973

`lt[n, A274016(n+2)]+1`
-/

namespace A316115.P5604702923969769973
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274016 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A316115.P5604702923969769973

/-! ## A316115.P10119834514018787170

`eq[n, A274016(abs(1-n)+2)]`
-/

namespace A316115.P10119834514018787170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274016 (|1 - (n : ℤ)| + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A316115.P10119834514018787170

/-! ## A316115.P18219969682638481087

`A274016(record[n*(A274016(n+2)-n)]+2)`
-/

namespace A316115.P18219969682638481087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A274016 (n + 2) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274016 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 2).toNat

end

end A316115.P18219969682638481087

/-! ## A316115.P12443119713584182153

`record[A000124(A274016(n+2))-A000124(n)]`
-/

namespace A316115.P12443119713584182153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A274016 (n + 2)).toNat - A000124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316115.P12443119713584182153

/-! ## A316115.P17407552417006289267

`record[A000217(A274016(n+2))-A000217(n)]`
-/

namespace A316115.P17407552417006289267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A274016 (n + 2)).toNat - A000217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316115.P17407552417006289267

/-!
# A316116: Least odd primitive abundant number having its prime signature.

The programs for A316116, there is no canonical definition to state claims against.
-/

/-! ## A316116.P5843396135472180244

`∩[A005231(n+1), A357921(n+1)]`
-/

namespace A316116.P5843396135472180244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357921 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316116.P5843396135472180244

/-! ## A316116.P7615628259013973853

`∩[A006038(n+1), A357921(n+1)]`
-/

namespace A316116.P7615628259013973853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006038 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357921 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316116.P7615628259013973853

/-! ## A316116.P18445587871444764428

`∩[A036798(n+1), A357921(n+1)]`
-/

namespace A316116.P18445587871444764428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036798 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357921 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316116.P18445587871444764428

/-! ## A316116.P6044704104633977851

`∩[A119434(n+1), A357921(n+1)]`
-/

namespace A316116.P6044704104633977851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119434 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357921 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316116.P6044704104633977851

/-! ## A316116.P12013257236896832731

`∩[A174830(n+1), A357921(n+1)]`
-/

namespace A316116.P12013257236896832731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174830 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357921 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316116.P12013257236896832731

/-!
# A316117: Number of nXn 0..1 arrays with every element unequal to 0, 2, 3, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316117, there is no canonical definition to state claims against.
-/

/-! ## A316117.P11049688083234231722

`A316123(∑[4*n]+1)`
-/

namespace A316117.P11049688083234231722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316123 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A316117.P11049688083234231722

/-! ## A316117.P13394606019082881449

`record[A316123(A330613(n+1))]`
-/

namespace A316117.P13394606019082881449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316123 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316117.P13394606019082881449

/-! ## A316117.P15712010083343779018

`record[A003982(n)*A316123(n+1)]`
-/

namespace A316117.P15712010083343779018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A316123 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316117.P15712010083343779018

/-! ## A316117.P6101712342330452753

`record[A214505(n)*A316123(n+1)]`
-/

namespace A316117.P6101712342330452753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214505 n * A316123 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316117.P6101712342330452753

/-!
# A316118: Number of nX3 0..1 arrays with every element unequal to 0, 2, 3, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316118, there is no canonical definition to state claims against.
-/

/-! ## A316118.P3026638611670961760

`A316123(∑[2+n]+4)`
-/

namespace A316118.P3026638611670961760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316123 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A316118.P3026638611670961760

/-! ## A316118.P6573456824691633549

`record[A010054(n)*A316123(n+3)]`
-/

namespace A316118.P6573456824691633549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A316123 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316118.P6573456824691633549

/-! ## A316118.P11018634453032548671

`record[gcd(A303913(n), A316123(n+1))]`
-/

namespace A316118.P11018634453032548671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A303913 n) (A316123 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316118.P11018634453032548671

/-!
# A316119: Number of nX4 0..1 arrays with every element unequal to 0, 2, 3, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316119, there is no canonical definition to state claims against.
-/

/-! ## A316119.P2317005151776964989

`A316123(∑[n+3]+7)`
-/

namespace A316119.P2317005151776964989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316123 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A316119.P2317005151776964989

/-! ## A316119.P3766741522829392252

`record[gcd(A300453(n), A316123(n+1))]`
-/

namespace A316119.P3766741522829392252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A300453 n) (A316123 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316119.P3766741522829392252

/-! ## A316119.P13332360808126339257

`record[gcd(A303913(n), A316123(n+2))]`
-/

namespace A316119.P13332360808126339257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A303913 n) (A316123 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316119.P13332360808126339257

/-!
# A316120: Number of nX5 0..1 arrays with every element unequal to 0, 2, 3, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316120, there is no canonical definition to state claims against.
-/

/-! ## A316120.P15453712205412309417

`A316123(∑[n+4]+11)`
-/

namespace A316120.P15453712205412309417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316123 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A316120.P15453712205412309417

/-!
# A316121: Number of nX6 0..1 arrays with every element unequal to 0, 2, 3, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316121, there is no canonical definition to state claims against.
-/

/-! ## A316121.P14055470011194655232

`A316123(A374007(n+1))`
-/

namespace A316121.P14055470011194655232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316123 (A374007 (n + 1)).toNat

end

end A316121.P14055470011194655232

/-!
# A316122: Number of n X 7 0..1 arrays with every element unequal to 0, 2, 3, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316122, there is no canonical definition to state claims against.
-/

/-! ## A316122.P13933395569502389968

`A316123(A374008(n+1))`
-/

namespace A316122.P13933395569502389968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316123 (A374008 (n + 1)).toNat

end

end A316122.P13933395569502389968

/-!
# A316123: T(n,k)=Number of nXk 0..1 arrays with every element unequal to 0, 2, 3, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316123, there is no canonical definition to state claims against.
-/

/-! ## A316123.P14169696155281827870

`A304676(n+1)+A285007(A035607(n))`
-/

namespace A316123.P14169696155281827870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304676 (n + 1) + A285007 (A035607 n).toNat

end

end A316123.P14169696155281827870

/-!
# A316124: Number of nXn 0..1 arrays with every element unequal to 1, 2, 3, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316124, there is no canonical definition to state claims against.
-/

/-! ## A316124.P4130406723487527063

`A316130(∑[4*n]+1)`
-/

namespace A316124.P4130406723487527063
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316130 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A316124.P4130406723487527063

/-! ## A316124.P13041053389976269825

`record[A316130(Δ[A235355(n)])]`
-/

namespace A316124.P13041053389976269825
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316130 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316124.P13041053389976269825

/-! ## A316124.P16795558398012542867

`record[A316130(A330613(n+1))]`
-/

namespace A316124.P16795558398012542867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316130 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316124.P16795558398012542867

/-! ## A316124.P18352971967954725796

`record[A316130(Δ[A079824(n+1)])]`
-/

namespace A316124.P18352971967954725796
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079824 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316130 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316124.P18352971967954725796

/-!
# A316125: Number of nX3 0..1 arrays with every element unequal to 1, 2, 3, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316125, there is no canonical definition to state claims against.
-/

/-! ## A316125.P2015597092012283072

`A316130(∑[n+2]+4)`
-/

namespace A316125.P2015597092012283072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316130 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A316125.P2015597092012283072

/-!
# A316126: Number of nX4 0..1 arrays with every element unequal to 1, 2, 3, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316126, there is no canonical definition to state claims against.
-/

/-! ## A316126.P12936452926626008772

`A316130(A374004(n+1))`
-/

namespace A316126.P12936452926626008772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316130 (A374004 (n + 1)).toNat

end

end A316126.P12936452926626008772

/-! ## A316126.P7111932993052702401

`A316130(A141214(n+1))`
-/

namespace A316126.P7111932993052702401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316130 (A141214 (n + 1)).toNat

end

end A316126.P7111932993052702401

/-!
# A316127: Number of nX5 0..1 arrays with every element unequal to 1, 2, 3, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316127, there is no canonical definition to state claims against.
-/

/-! ## A316127.P5448790714647211233

`A316130(A374005(n+1))`
-/

namespace A316127.P5448790714647211233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316130 (A374005 (n + 1)).toNat

end

end A316127.P5448790714647211233

/-!
# A316128: Number of nX6 0..1 arrays with every element unequal to 1, 2, 3, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316128, there is no canonical definition to state claims against.
-/

/-! ## A316128.P1496592406308551652

`A316130(A374007(n+1))`
-/

namespace A316128.P1496592406308551652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316130 (A374007 (n + 1)).toNat

end

end A316128.P1496592406308551652

/-!
# A316129: Number of nX7 0..1 arrays with every element unequal to 1, 2, 3, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316129, there is no canonical definition to state claims against.
-/

/-! ## A316129.P16404707799995680422

`A316130(A374008(n+1))`
-/

namespace A316129.P16404707799995680422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316130 (A374008 (n + 1)).toNat

end

end A316129.P16404707799995680422

/-!
# A316130: T(n,k)=Number of nXk 0..1 arrays with every element unequal to 1, 2, 3, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316130, there is no canonical definition to state claims against.
-/

/-! ## A316130.P2519512047329870118

`A317436(n+1)-A173636(A174545(n))`
-/

namespace A316130.P2519512047329870118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317436 (n + 1) - A173636 (A174545 n).toNat

end

end A316130.P2519512047329870118

/-! ## A316130.P13778857317975608631

`A317436(n+1)+A305633(A334709(n+1))`
-/

namespace A316130.P13778857317975608631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317436 (n + 1) + A305633 (A334709 (n + 1)).toNat

end

end A316130.P13778857317975608631

/-! ## A316130.P15104269255487590536

`A317436(n+1)-A065040(A282230(n+1))`
-/

namespace A316130.P15104269255487590536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317436 (n + 1) - A065040 (A282230 (n + 1)).toNat

end

end A316130.P15104269255487590536

/-! ## A316130.P2860636474321489548

`A317436(n+1)-A316717(A316576(n+1))²`
-/

namespace A316130.P2860636474321489548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317436 (n + 1) - A316717 (A316576 (n + 1)).toNat ^ 2

end

end A316130.P2860636474321489548

/-! ## A316130.P13795668708665312138

`A317436(n+1)+A016389(A022166(n))`
-/

namespace A316130.P13795668708665312138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317436 (n + 1) + A016389 (A022166 n).toNat

end

end A316130.P13795668708665312138

/-!
# A316140: Denominator of the autosequence 2/((n+2)*(n+3)) difference table written by antidiagonals.

The programs for A316140, there is no canonical definition to state claims against.
-/

/-! ## A316140.P12120028989738015959

`lcm(2, A061928(n+1))/2`
-/

namespace A316140.P12120028989738015959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A061928 (n + 1)) : ℚ) / 2

end

end A316140.P12120028989738015959

/-! ## A316140.P2137482765773288872

`A026741(A061928(n+1))`
-/

namespace A316140.P2137482765773288872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A061928 (n + 1)).toNat

end

end A316140.P2137482765773288872

/-! ## A316140.P3572236051342371816

`A145051(A061928(n+1)-1)`
-/

namespace A316140.P3572236051342371816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145051 (A061928 (n + 1) - 1).toNat

end

end A316140.P3572236051342371816

/-! ## A316140.P4108932773212433282

`A060819(2*A061928(n+1))`
-/

namespace A316140.P4108932773212433282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060819 (2 * A061928 (n + 1)).toNat

end

end A316140.P4108932773212433282

/-! ## A316140.P15426507334811052555

`A001281(lcm(2, A061928(n+1)))`
-/

namespace A316140.P15426507334811052555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (Int.lcm 2 (A061928 (n + 1)))

end

end A316140.P15426507334811052555

/-!
# A316142: Expansion of e.g.f. Product_{k>=1} (1 + (exp(x)-1)^k)^2.

The programs for A316142, there is no canonical definition to state claims against.
-/

/-! ## A316142.P15290570950397755544

`∑{#}[n, C(n, #)*A305550(#)*A305550(n-#)]`
-/

namespace A316142.P15290570950397755544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A305550 k * A305550 (n - k)

end

end A316142.P15290570950397755544

/-! ## A316142.P3807937389641329400

`A053438(A320352(n))+A052876(n)`
-/

namespace A316142.P3807937389641329400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053438 (A320352 n).toNat + A052876 n

end

end A316142.P3807937389641329400

/-!
# A316143: Expansion of e.g.f. Product_{k>=1} 1 / (1 - (exp(x)-1)^k)^2.

The programs for A316143, there is no canonical definition to state claims against.
-/

/-! ## A316143.P236497752603130676

`∑{#}[n, C(n, #)*A167137(#)*A167137(n-#)]`
-/

namespace A316143.P236497752603130676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A167137 k * A167137 (n - k)

end

end A316143.P236497752603130676

/-! ## A316143.P2012258706341552629

`A306046(n)+A004526(A306045(n))`
-/

namespace A316143.P2012258706341552629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306046 n + A004526 (A306045 n).toNat

end

end A316143.P2012258706341552629

/-!
# A316144: Expansion of e.g.f. Product_{k>=1} ((1 + (exp(x)-1)^k) / (1 - (exp(x)-1)^k))^2.

The programs for A316144, there is no canonical definition to state claims against.
-/

/-! ## A316144.P9322734917311589276

`∑{#}[n, C(n, #)*A306045(#)*A306045(n-#)]`
-/

namespace A316144.P9322734917311589276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A306045 k * A306045 (n - k)

end

end A316144.P9322734917311589276

/-!
# A316147: Numbers, with digits in nondecreasing order, whose product of digits equals the number of digits times the sum of digits.

The programs for A316147, there is no canonical definition to state claims against.
-/

/-! ## A316147.P17273504097631889182

`∩[A009994(n+1), A064154(n+1)]`
-/

namespace A316147.P17273504097631889182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064154 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316147.P17273504097631889182

/-! ## A316147.P16932528793390612084

`∩[A064154(n+1), A249443(n+1)]`
-/

namespace A316147.P16932528793390612084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064154 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249443 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316147.P16932528793390612084

/-! ## A316147.P7083248168155738525

`∩[A064154(n+1), A381509(n+1)]`
-/

namespace A316147.P7083248168155738525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064154 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381509 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316147.P7083248168155738525

/-! ## A316147.P14480221263809102689

`∩[A064154(n+1), A179239(n)]`
-/

namespace A316147.P14480221263809102689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064154 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179239 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316147.P14480221263809102689

/-!
# A316148: Number of non-congruent solutions of x^2+y^2 == z^2+w^2 (mod n).

The programs for A316148, there is no canonical definition to state claims against.
-/

/-! ## A316148.P12830863783702823378

`A140670(n+1)*A240547(n+1)`
-/

namespace A316148.P12830863783702823378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140670 (n + 1) * A240547 (n + 1)

end

end A316148.P12830863783702823378

/-! ## A316148.P9409908853877727087

`A028310(A135481(n))*A240547(n+1)`
-/

namespace A316148.P9409908853877727087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A135481 n).toNat * A240547 (n + 1)

end

end A316148.P9409908853877727087

/-! ## A316148.P12783146231888986008

`A038712(A004525(n+1))*A240547(n+1)`
-/

namespace A316148.P12783146231888986008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038712 (A004525 (n + 1)).toNat * A240547 (n + 1)

end

end A316148.P12783146231888986008

/-! ## A316148.P13588823636766188487

`A078896(A006519(n+1))*A240547(n+1)`
-/

namespace A316148.P13588823636766188487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078896 (A006519 (n + 1)).toNat * A240547 (n + 1)

end

end A316148.P13588823636766188487

/-! ## A316148.P9629994794381361141

`A000203(A160467(n+1))*A240547(n+1)`
-/

namespace A316148.P9629994794381361141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A160467 (n + 1)).toNat * A240547 (n + 1)

end

end A316148.P9629994794381361141

/-!
# A316150: Inverse Weigh transform of n^2.

The programs for A316150, there is no canonical definition to state claims against.
-/

/-! ## A316150.P8666480424174633048

`∑{d}[n+1, A036987(#-1)*A316152((n+1)/#)]`
-/

namespace A316150.P8666480424174633048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A036987 (d - 1) * A316152 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A316150.P8666480424174633048

/-!
# A316151: Heinz numbers of strict integer partitions of prime numbers into prime parts.

The programs for A316151, the canonical program `A316151.P13331701900378406281` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A316151 has offset 1).

The definition of A316151 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3922 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A316151.P13331701900378406281

`∩[A302590(n+1), A316092(n+1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A316151

/-- `∩[A302590(n+1), A316092(n+1)]` -/
def P13331701900378406281.Spec : Prop :=
  ∀ n, (P13331701900378406281.a n : ℤ) = A316151 (n + 1)

theorem P13331701900378406281.correct : P13331701900378406281.Spec := by
  intro n
  simp only [A316151, Nat.add_sub_cancel]

end A316151

/-! ## A316151.P17186179142436439336

`∩[A302539(n+1), A316092(n+1)]`
-/

namespace A316151.P17186179142436439336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302539 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316151.P17186179142436439336

namespace A316151

/-- `∩[A302539(n+1), A316092(n+1)]` -/
def P17186179142436439336.Spec : Prop :=
  ∀ n, (P17186179142436439336.a n : ℤ) = A316151 (n + 1)

end A316151

/-! ## A316151.P7789668230441615627

`∩[A316092(n+1), A356065(n+1)]`
-/

namespace A316151.P7789668230441615627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356065 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316151.P7789668230441615627

namespace A316151

/-- `∩[A316092(n+1), A356065(n+1)]` -/
def P7789668230441615627.Spec : Prop :=
  ∀ n, (P7789668230441615627.a n : ℤ) = A316151 (n + 1)

end A316151

/-! ## A316151.P15279603343006923506

`∩[A316092(n+1), A368101(n+1)]`
-/

namespace A316151.P15279603343006923506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368101 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316151.P15279603343006923506

namespace A316151

/-- `∩[A316092(n+1), A368101(n+1)]` -/
def P15279603343006923506.Spec : Prop :=
  ∀ n, (P15279603343006923506.a n : ℤ) = A316151 (n + 1)

end A316151

/-! ## A316151.P7529914747474330966

`∩[A291686(n+1), A316092(n+1)]`
-/

namespace A316151.P7529914747474330966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316151.P7529914747474330966

namespace A316151

/-- `∩[A291686(n+1), A316092(n+1)]` -/
def P7529914747474330966.Spec : Prop :=
  ∀ n, (P7529914747474330966.a n : ℤ) = A316151 (n + 1)

end A316151

/-! ## A316151.P9250225425773767369

`∩[A316092(n+1), A322531(n+1)]`
-/

namespace A316151.P9250225425773767369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322531 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316151.P9250225425773767369

namespace A316151

/-- `∩[A316092(n+1), A322531(n+1)]` -/
def P9250225425773767369.Spec : Prop :=
  ∀ n, (P9250225425773767369.a n : ℤ) = A316151 (n + 1)

end A316151

/-! ## A316151.P1748659952888105447

`∩[A316092(n+1), A382426(n+1)]`
-/

namespace A316151.P1748659952888105447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316151.P1748659952888105447

namespace A316151

/-- `∩[A316092(n+1), A382426(n+1)]` -/
def P1748659952888105447.Spec : Prop :=
  ∀ n, (P1748659952888105447.a n : ℤ) = A316151 (n + 1)

end A316151

/-! ## A316151.P5528280688165274674

`∩[A316092(n+1), A322833(n+1)]`
-/

namespace A316151.P5528280688165274674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322833 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316151.P5528280688165274674

namespace A316151

/-- `∩[A316092(n+1), A322833(n+1)]` -/
def P5528280688165274674.Spec : Prop :=
  ∀ n, (P5528280688165274674.a n : ℤ) = A316151 (n + 1)

end A316151

/-! ## A316151.P10608785995268962566

`∩[A316092(n+1), A321698(n+1)]`
-/

namespace A316151.P10608785995268962566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321698 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316151.P10608785995268962566

namespace A316151

/-- `∩[A316092(n+1), A321698(n+1)]` -/
def P10608785995268962566.Spec : Prop :=
  ∀ n, (P10608785995268962566.a n : ℤ) = A316151 (n + 1)

end A316151

/-! ## A316151.P17816899008006885095

`∩[A316092(n+1), A353395(n+1)]`
-/

namespace A316151.P17816899008006885095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353395 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316151.P17816899008006885095

namespace A316151

/-- `∩[A316092(n+1), A353395(n+1)]` -/
def P17816899008006885095.Spec : Prop :=
  ∀ n, (P17816899008006885095.a n : ℤ) = A316151 (n + 1)

end A316151

/-! ## A316151.P18331723150128909851

`filter[A316092(n+1), A008966(#)]`
-/

namespace A316151.P18331723150128909851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A316151.P18331723150128909851

namespace A316151

/-- `filter[A316092(n+1), A008966(#)]` -/
def P18331723150128909851.Spec : Prop :=
  ∀ n, P18331723150128909851.a n = A316151 (n + 1)

end A316151

/-! ## A316151.P2556150744543088433

`filter[A316092(n+1), A359590(#)]`
-/

namespace A316151.P2556150744543088433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359590 (f1 j).toNat = 1) n)

end

end A316151.P2556150744543088433

namespace A316151

/-- `filter[A316092(n+1), A359590(#)]` -/
def P2556150744543088433.Spec : Prop :=
  ∀ n, P2556150744543088433.a n = A316151 (n + 1)

end A316151

/-! ## A316151.P10940075737487296417

`filter[A316092(n+1), A359592(#)]`
-/

namespace A316151.P10940075737487296417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359592 (f1 j).toNat = 1) n)

end

end A316151.P10940075737487296417

namespace A316151

/-- `filter[A316092(n+1), A359592(#)]` -/
def P10940075737487296417.Spec : Prop :=
  ∀ n, P10940075737487296417.a n = A316151 (n + 1)

end A316151

/-! ## A316151.P6726773818974110575

`filter[A316092(n+1), A359834(#)]`
-/

namespace A316151.P6726773818974110575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359834 (f1 j).toNat = 1) n)

end

end A316151.P6726773818974110575

namespace A316151

/-- `filter[A316092(n+1), A359834(#)]` -/
def P6726773818974110575.Spec : Prop :=
  ∀ n, P6726773818974110575.a n = A316151 (n + 1)

end A316151

/-! ## A316151.P2698275502951483126

`∩[A005117(n+1), A316092(n+1)]`
-/

namespace A316151.P2698275502951483126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316151.P2698275502951483126

namespace A316151

/-- `∩[A005117(n+1), A316092(n+1)]` -/
def P2698275502951483126.Spec : Prop :=
  ∀ n, (P2698275502951483126.a n : ℤ) = A316151 (n + 1)

end A316151

/-! ## A316151.P10800656047494426941

`∩[A316092(n+1), A370647(n+1)]`
-/

namespace A316151.P10800656047494426941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370647 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316151.P10800656047494426941

namespace A316151

/-- `∩[A316092(n+1), A370647(n+1)]` -/
def P10800656047494426941.Spec : Prop :=
  ∀ n, (P10800656047494426941.a n : ℤ) = A316151 (n + 1)

end A316151

/-! ## A316151.P12378005070427398358

`∩[A316092(n+1), A340019(n+1)]`
-/

namespace A316151.P12378005070427398358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340019 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316151.P12378005070427398358

namespace A316151

/-- `∩[A316092(n+1), A340019(n+1)]` -/
def P12378005070427398358.Spec : Prop :=
  ∀ n, (P12378005070427398358.a n : ℤ) = A316151 (n + 1)

end A316151

/-! ## A316151.P2131338411745690709

`∩[A302521(n+1), A316092(n+1)]`
-/

namespace A316151.P2131338411745690709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302521 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316151.P2131338411745690709

namespace A316151

/-- `∩[A302521(n+1), A316092(n+1)]` -/
def P2131338411745690709.Spec : Prop :=
  ∀ n, (P2131338411745690709.a n : ℤ) = A316151 (n + 1)

end A316151

/-! ## A316151.P16618654351850719978

`filter[A316092(n+1), A323154(#)]`
-/

namespace A316151.P16618654351850719978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323154 (f1 j).toNat = 1) n)

end

end A316151.P16618654351850719978

namespace A316151

/-- `filter[A316092(n+1), A323154(#)]` -/
def P16618654351850719978.Spec : Prop :=
  ∀ n, P16618654351850719978.a n = A316151 (n + 1)

end A316151

/-! ## A316151.P4244194740482349545

`filter[A316092(n+1), A323239(#)]`
-/

namespace A316151.P4244194740482349545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323239 (f1 j).toNat = 1) n)

end

end A316151.P4244194740482349545

namespace A316151

/-- `filter[A316092(n+1), A323239(#)]` -/
def P4244194740482349545.Spec : Prop :=
  ∀ n, P4244194740482349545.a n = A316151 (n + 1)

end A316151

/-!
# A316152: Inverse Euler transform of n^2.

The programs for A316152, there is no canonical definition to state claims against.
-/

/-! ## A316152.P9999565686997149952

`∑{d}[n+1, A154955(#)*A316150((n+1)/#)]`
-/

namespace A316152.P9999565686997149952
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A154955 d * A316150 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A316152.P9999565686997149952

/-!
# A316153: Heinz numbers of integer partitions of prime numbers into a prime number of prime parts.

The programs for A316153, the canonical program `A316153.P3927541515075532873` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A316153 has offset 1).

The definition of A316153 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 107 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A316153.P3927541515075532873

`∩[A063989(n+1), A316092(n+1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A316153

/-- `∩[A063989(n+1), A316092(n+1)]` -/
def P3927541515075532873.Spec : Prop :=
  ∀ n, (P3927541515075532873.a n : ℤ) = A316153 (n + 1)

theorem P3927541515075532873.correct : P3927541515075532873.Spec := by
  intro n
  simp only [A316153, Nat.add_sub_cancel]

end A316153

/-! ## A316153.P894217391390400700

`∩[A096529(n+1), A316092(n+1)]`
-/

namespace A316153.P894217391390400700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096529 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316153.P894217391390400700

namespace A316153

/-- `∩[A096529(n+1), A316092(n+1)]` -/
def P894217391390400700.Spec : Prop :=
  ∀ n, (P894217391390400700.a n : ℤ) = A316153 (n + 1)

end A316153

/-!
# A316154: Number of integer partitions of prime(n) into a prime number of prime parts.

The programs for A316154, there is no canonical definition to state claims against.
-/

/-! ## A316154.P11946360877614260257

`xor(A039982(A149405(n)), A126042(n))`
-/

namespace A316154.P11946360877614260257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A039982 (A149405 n).toNat) (A126042 n)

end

end A316154.P11946360877614260257

/-! ## A316154.P9874899979554322064

`A065855(A325877(n)+A018261(n+1))`
-/

namespace A316154.P9874899979554322064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065855 (A325877 n + A018261 (n + 1)).toNat

end

end A316154.P9874899979554322064

/-! ## A316154.P638049698578985608

`A272269(A008637(n))-A015740(n+1)`
-/

namespace A316154.P638049698578985608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272269 (A008637 n).toNat - A015740 (n + 1)

end

end A316154.P638049698578985608

/-! ## A316154.P18335334452765602260

`A214526(A242450(n)-A305212(n+1))`
-/

namespace A316154.P18335334452765602260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214526 (A242450 n - A305212 (n + 1)).toNat

end

end A316154.P18335334452765602260

/-!
# A316156: The lexicographically earliest increasing sequence such that a(n) divides the sum of the first a(n)+1 terms.

The programs for A316156, there is no canonical definition to state claims against.
-/

/-! ## A316156.P10374352897408525994

`A318873(n)+a(n-1)` with `a(0)=1`
-/

namespace A316156.P10374352897408525994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A318873 n + a (n - 1)

end

end A316156.P10374352897408525994

/-! ## A316156.P546327428371497901

`∑[A318873(A028310(n))]`
-/

namespace A316156.P546327428371497901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318873 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A316156.P546327428371497901

/-! ## A316156.P8197770353477218861

`∑[A318873(A000038(n)+n)]`
-/

namespace A316156.P8197770353477218861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318873 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A316156.P8197770353477218861

/-! ## A316156.P11055012258966082011

`∑[A318873(A108069(or(1, n))+n)]`
-/

namespace A316156.P11055012258966082011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318873 (A108069 (Nat.lor 1 n) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A316156.P11055012258966082011

/-! ## A316156.P16665590502263373741

`∑[A318873(n-A019428(2*n)+1)]`
-/

namespace A316156.P16665590502263373741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318873 ((n : ℤ) - A019428 (2 * n) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A316156.P16665590502263373741

/-! ## A316156.P1808814349466593564

`∑[A318873(n+1)]+1-A318873(n+1)`
-/

namespace A316156.P1808814349466593564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318873 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A318873 (n + 1))

end

end A316156.P1808814349466593564

/-! ## A316156.P16152938196545441418

`A318872(n+2)-(A318873(n+1)+A318872(n+1))`
-/

namespace A316156.P16152938196545441418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318872 (n + 2) - (A318873 (n + 1) + A318872 (n + 1))

end

end A316156.P16152938196545441418

/-! ## A316156.P2519012287307752922

`∑[A318873(A108069(n+12)+n)]`
-/

namespace A316156.P2519012287307752922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318873 (A108069 (n + 12) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A316156.P2519012287307752922

/-! ## A316156.P14330462673195063780

`∑[A318873(A123108(2*n))]`
-/

namespace A316156.P14330462673195063780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318873 (A123108 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A316156.P14330462673195063780

/-! ## A316156.P15835461740631932260

`∑[A318873(A103128(∑[n]+1))]`
-/

namespace A316156.P15835461740631932260
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318873 (A103128 (∑ j ∈ Finset.range (n + 1), f2 j + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A316156.P15835461740631932260

/-!
# A316158: Expansion of e.g.f. exp(exp(exp(x*exp(x)) - 1) - 1).

The programs for A316158, there is no canonical definition to state claims against.
-/

/-! ## A316158.P14295995130574261898

`A209631(∑[n+4]+2)`
-/

namespace A316158.P14295995130574261898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209631 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A316158.P14295995130574261898

/-! ## A316158.P14580150271035903382

`A002264((A243156(n)+1)²)`
-/

namespace A316158.P14580150271035903382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 ((A243156 n + 1) ^ 2).toNat

end

end A316158.P14580150271035903382

/-!
# A316159: Expansion of e.g.f. exp(exp(x*exp(-x)) - 1).

The programs for A316159, the canonical program `A316159.P11024062874632001219` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A316159 has offset 0).

The definition of A316159 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A316159.P11024062874632001219

`∑{#}[n, (-#)^(n-#)*C(n, #)*A000110(#)]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A316159

/-- `∑{#}[n, (-#)^(n-#)*C(n, #)*A000110(#)]` -/
def P11024062874632001219.Spec : Prop :=
  ∀ n, P11024062874632001219.a n = (A316159 n : ℚ)

end A316159

/-!
# A316160: Number of pairs of compositions of n corresponding to a seaweed algebra of index n-3.

The programs for A316160, the canonical program `A316160.P3384596665128637693` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A316160 has offset 3).

The definition of A316160 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A316160.P3384596665128637693

`ogf((6-10x-4x^2+10x^3-4x^4)/(1-6x+12x^2-8x^3))`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A316160

/-- `ogf((6-10x-4x^2+10x^3-4x^4)/(1-6x+12x^2-8x^3))` -/
def P3384596665128637693.Spec : Prop :=
  ∀ n, P3384596665128637693.a n = A316160 (n + 3)

theorem P3384596665128637693.correct : P3384596665128637693.Spec := by
  intro n
  simp only [A316160, Nat.add_sub_cancel]

end A316160

/-! ## A316160.P13123242928267186193

`2*Δ[A060747(n)*A111297(n)]`
-/

namespace A316160.P13123242928267186193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060747 n * A111297 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A316160.P13123242928267186193

namespace A316160

/-- `2*Δ[A060747(n)*A111297(n)]` -/
def P13123242928267186193.Spec : Prop :=
  ∀ n, P13123242928267186193.a n = A316160 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13123242928267186193.correct : P13123242928267186193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A316160] [A316160.P13123242928267186193.f1, A316160.P13123242928267186193.a, A316160.P3384596665128637693.a] [A060747, A060747.P16920431360270313306.a, A111297, A111297.P3373144259820617431.a]

end A316160

/-!
# A316170: Number of nXn 0..1 arrays with every element unequal to 1, 2, 4, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316170, there is no canonical definition to state claims against.
-/

/-! ## A316170.P12062435805676405788

`A316176(∑[4*n]+1)`
-/

namespace A316170.P12062435805676405788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316176 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A316170.P12062435805676405788

/-! ## A316170.P17861791560245838635

`record[A316176(Δ[A235355(n)])]`
-/

namespace A316170.P17861791560245838635
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316176 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316170.P17861791560245838635

/-! ## A316170.P12991196000482778799

`record[A316176(A272267(n+1))]`
-/

namespace A316170.P12991196000482778799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316176 (A272267 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316170.P12991196000482778799

/-! ## A316170.P1711638305191702644

`record[A316176(A330613(n+1))]`
-/

namespace A316170.P1711638305191702644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316176 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316170.P1711638305191702644

/-!
# A316171: Number of nX3 0..1 arrays with every element unequal to 1, 2, 4, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316171, there is no canonical definition to state claims against.
-/

/-! ## A316171.P1733760956143624609

`A316176(∑[n+2]+4)`
-/

namespace A316171.P1733760956143624609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316176 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A316171.P1733760956143624609

/-! ## A316171.P14900599472878057628

`record[gcd(A303913(n), A316176(n+1))]`
-/

namespace A316171.P14900599472878057628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A303913 n) (A316176 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316171.P14900599472878057628

/-!
# A316172: Number of nX4 0..1 arrays with every element unequal to 1, 2, 4, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316172, there is no canonical definition to state claims against.
-/

/-! ## A316172.P2886083588325014684

`A316176(∑[n+3]+7)`
-/

namespace A316172.P2886083588325014684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316176 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A316172.P2886083588325014684

/-!
# A316173: Number of nX5 0..1 arrays with every element unequal to 1, 2, 4, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316173, there is no canonical definition to state claims against.
-/

/-! ## A316173.P16833409810385023260

`A316176(∑[n+4]+11)`
-/

namespace A316173.P16833409810385023260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316176 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A316173.P16833409810385023260

/-!
# A316174: Number of n X 6 0..1 arrays with every element unequal to 1, 2, 4, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316174, there is no canonical definition to state claims against.
-/

/-! ## A316174.P6906831358225980011

`A316176(A374007(n+1))`
-/

namespace A316174.P6906831358225980011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316176 (A374007 (n + 1)).toNat

end

end A316174.P6906831358225980011

/-!
# A316175: Number of nX7 0..1 arrays with every element unequal to 1, 2, 4, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316175, there is no canonical definition to state claims against.
-/

/-! ## A316175.P6928796199829285354

`A316176(A374008(n+1))`
-/

namespace A316175.P6928796199829285354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316176 (A374008 (n + 1)).toNat

end

end A316175.P6928796199829285354

/-!
# A316176: T(n,k)=Number of nXk 0..1 arrays with every element unequal to 1, 2, 4, 5, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A316176, there is no canonical definition to state claims against.
-/

/-! ## A316176.P15919982950918198047

`A316648(n+1)+A170980(A099594(n))`
-/

namespace A316176.P15919982950918198047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316648 (n + 1) + A170980 (A099594 n).toNat

end

end A316176.P15919982950918198047

/-! ## A316176.P17057646865006962605

`A316648(n+1)+A244415(A168549(n))`
-/

namespace A316176.P17057646865006962605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316648 (n + 1) + A244415 (A168549 n).toNat

end

end A316176.P17057646865006962605

/-! ## A316176.P14624609503559868979

`A316648(n+1)+A131809(A331277(n))`
-/

namespace A316176.P14624609503559868979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316648 (n + 1) + A131809 (A331277 n).toNat

end

end A316176.P14624609503559868979

/-! ## A316176.P5688882100863881047

`A317458(n+1)-A186034(A022167(n))`
-/

namespace A316176.P5688882100863881047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317458 (n + 1) - A186034 (A022167 n).toNat

end

end A316176.P5688882100863881047

/-!
# A316177: Number of n X n 0..1 arrays with every element unequal to 0, 1, 2, 3, 4 or 8 king-move adjacent elements, with upper left element zero.

The programs for A316177, there is no canonical definition to state claims against.
-/

/-! ## A316177.P4656117240841652883

`A316183(∑[4*n]+1)`
-/

namespace A316177.P4656117240841652883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316183 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A316177.P4656117240841652883

/-! ## A316177.P10763250358037827741

`record[A003982(n)*A316183(n+1)]`
-/

namespace A316177.P10763250358037827741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A316183 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316177.P10763250358037827741

/-! ## A316177.P7009779566226621377

`record[gcd(A037012(n), A316183(n+1))]`
-/

namespace A316177.P7009779566226621377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037012 n) (A316183 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A316177.P7009779566226621377

/-!
# A316178: Number of nX3 0..1 arrays with every element unequal to 0, 1, 2, 3, 4 or 8 king-move adjacent elements, with upper left element zero.

The programs for A316178, there is no canonical definition to state claims against.
-/

/-! ## A316178.P12400509411142288606

`A316183(∑[n+2]+4)`
-/

namespace A316178.P12400509411142288606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316183 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A316178.P12400509411142288606

/-!
# A316179: Number of nX4 0..1 arrays with every element unequal to 0, 1, 2, 3, 4 or 8 king-move adjacent elements, with upper left element zero.

The programs for A316179, there is no canonical definition to state claims against.
-/

/-! ## A316179.P3404562097883103814

`A316183(∑[n+3]+7)`
-/

namespace A316179.P3404562097883103814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316183 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A316179.P3404562097883103814

/-!
# A316180: Number of nX5 0..1 arrays with every element unequal to 0, 1, 2, 3, 4 or 8 king-move adjacent elements, with upper left element zero.

The programs for A316180, there is no canonical definition to state claims against.
-/

/-! ## A316180.P2753550606868652944

`A316183(A374005(n+1))`
-/

namespace A316180.P2753550606868652944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316183 (A374005 (n + 1)).toNat

end

end A316180.P2753550606868652944

/-!
# A316181: Number of n X 6 0..1 arrays with every element unequal to 0, 1, 2, 3, 4 or 8 king-move adjacent elements, with upper left element zero.

The programs for A316181, there is no canonical definition to state claims against.
-/

/-! ## A316181.P1487095625718809311

`A316183(A374007(n+1))`
-/

namespace A316181.P1487095625718809311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316183 (A374007 (n + 1)).toNat

end

end A316181.P1487095625718809311

/-!
# A316182: Number of nX7 0..1 arrays with every element unequal to 0, 1, 2, 3, 4 or 8 king-move adjacent elements, with upper left element zero.

The programs for A316182, there is no canonical definition to state claims against.
-/

/-! ## A316182.P11486539249662402445

`A316183(A374008(n+1))`
-/

namespace A316182.P11486539249662402445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316183 (A374008 (n + 1)).toNat

end

end A316182.P11486539249662402445

/-!
# A316183: T(n,k)=Number of nXk 0..1 arrays with every element unequal to 0, 1, 2, 3, 4 or 8 king-move adjacent elements, with upper left element zero.

The programs for A316183, there is no canonical definition to state claims against.
-/

/-! ## A316183.P12625006205611363686

`A281955(n+1)+A011731(A022171(n))`
-/

namespace A316183.P12625006205611363686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281955 (n + 1) + A011731 (A022171 n).toNat

end

end A316183.P12625006205611363686

/-! ## A316183.P11792752666671307069

`A281955(n+1)+A025465(A023105(n))`
-/

namespace A316183.P11792752666671307069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281955 (n + 1) + A025465 (A023105 n).toNat

end

end A316183.P11792752666671307069

/-! ## A316183.P5430378351388792864

`A281955(n+1)+A055641(A022112(n))`
-/

namespace A316183.P5430378351388792864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281955 (n + 1) + A055641 (A022112 n).toNat

end

end A316183.P5430378351388792864

/-! ## A316183.P6781806746740771926

`A281955(n+1)+A016389(A086645(n))`
-/

namespace A316183.P6781806746740771926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281955 (n + 1) + A016389 (A086645 n).toNat

end

end A316183.P6781806746740771926

/-! ## A316183.P12235434408468127207

`A281955(n+1)+A102683(A000579(n))`
-/

namespace A316183.P12235434408468127207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281955 (n + 1) + A102683 (A000579 n).toNat

end

end A316183.P12235434408468127207

/-!
# A316187: Positive integers k that k^2 is a palindrome not containing a 0 digit.

The programs for A316187, there is no canonical definition to state claims against.
-/

/-! ## A316187.P13762312219919957608

`∩[A002778(n+1), A052040(n+1)]`
-/

namespace A316187.P13762312219919957608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002778 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316187.P13762312219919957608

/-! ## A316187.P16435278239996479460

`A002778(lt[A121267(n+1), A000217(n)])`
-/

namespace A316187.P16435278239996479460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121267 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002778 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A316187.P16435278239996479460

/-! ## A316187.P6665220657507512855

`∩[A002778(n+1), A366188(n+1)]`
-/

namespace A316187.P6665220657507512855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002778 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366188 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316187.P6665220657507512855

/-! ## A316187.P17589880802545256204

`∩[A028816(n+1), A366188(n+1)]`
-/

namespace A316187.P17589880802545256204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028816 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366188 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316187.P17589880802545256204

/-!
# A316188: Primes p >= 7 such that p == 5 (mod 6) and for all r in the range 5 <= r < p - 2 we have p - 2 != r (mod r*(r + 1)/2).

The programs for A316188, there is no canonical definition to state claims against.
-/

/-! ## A316188.P2073268938844375770

`p?[A064429(A177029(n+1))]`
-/

namespace A316188.P2073268938844375770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 (A177029 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A316188.P2073268938844375770

/-! ## A316188.P8145934794661318534

`∩[7*n+5-n, A304690(n+1)]`
-/

namespace A316188.P8145934794661318534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * n + 5 : ℤ) - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304690 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A316188.P8145934794661318534

/-! ## A316188.P16297591534587073752

`p?[A143097(A304690(n+1))]`
-/

namespace A316188.P16297591534587073752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143097 (A304690 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A316188.P16297591534587073752

/-! ## A316188.P7515260737597957591

`filter[A304690(n+1), A080846(#)]`
-/

namespace A316188.P7515260737597957591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304690 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080846 (f1 j).toNat = 1) n)

end

end A316188.P7515260737597957591

/-! ## A316188.P7550417983737789656

`filter[A304690(n+1), A131532(#)]`
-/

namespace A316188.P7550417983737789656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304690 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A131532 (f1 j).toNat = 1) n)

end

end A316188.P7550417983737789656

/-!
# A316190: a(n) is the distance between n and the nearest prime power (in the sense of A246655) other than n.

The programs for A316190, there is no canonical definition to state claims against.
-/

/-! ## A316190.P2615144812121077321

`A284761((A324182(n)+1)²)`
-/

namespace A316190.P2615144812121077321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284761 ((A324182 n + 1) ^ 2).toNat

end

end A316190.P2615144812121077321

/-! ## A316190.P10601481875227524800

`gcd(A231813(n), A254783(n+1))`
-/

namespace A316190.P10601481875227524800
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A231813 n) (A254783 (n + 1))

end

end A316190.P10601481875227524800

/-! ## A316190.P6125830696764416326

`gcd(A040001(A331925(n)), A331925(n+2))`
-/

namespace A316190.P6125830696764416326
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A040001 (A331925 n).toNat) (A331925 (n + 2))

end

end A316190.P6125830696764416326

/-! ## A316190.P17305260251324145017

`gcd(A036662(n), A247462(n+1))`
-/

namespace A316190.P17305260251324145017
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A036662 n) (A247462 (n + 1))

end

end A316190.P17305260251324145017

/-! ## A316190.P7299672743028313045

`gcd(A007090(A002522(3*(n+1))), A335465(n+1))`
-/

namespace A316190.P7299672743028313045
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007090 (A002522 (3 * (n + 1))).toNat) (A335465 (n + 1))

end

end A316190.P7299672743028313045

/-!
# A316191: List of indices where the maximum of {A316190(j) | j<=n} increases.

The programs for A316191, there is no canonical definition to state claims against.
-/

/-! ## A316191.P8258899766620615007

`A089167(A272705(n))`
-/

namespace A316191.P8258899766620615007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089167 (A272705 n).toNat

end

end A316191.P8258899766620615007

/-!
# A316196: Number of symmetric self-avoiding polygons on hexagonal lattice with perimeter n, not counting rotations and reflections as distinct.

The programs for A316196, there is no canonical definition to state claims against.
-/

/-! ## A316196.P2863832331020001110

`A116537(A121304(n+2)+1)`
-/

namespace A316196.P2863832331020001110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116537 (A121304 (n + 2) + 1).toNat

end

end A316196.P2863832331020001110

/-!
# A316197: Number of self-avoiding polygons with perimeter 2*n and sides = 1 that have vertex angles from the set +-Pi/7, +-3*Pi/7, +-5*Pi/7, not counting rotations and reflections as distinct.

The programs for A316197, there is no canonical definition to state claims against.
-/

/-! ## A316197.P10074681433993086433

`A276335(A352839(n)+1)`
-/

namespace A316197.P10074681433993086433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276335 (A352839 n + 1).toNat

end

end A316197.P10074681433993086433

/-!
# A316198: Number of self-avoiding polygons with perimeter 2*n and sides = 1 that have vertex angles from the set 0, +-Pi/4, +-Pi/2, +-3*Pi/4, not counting rotations and reflections as distinct.

The programs for A316198, there is no canonical definition to state claims against.
-/

/-! ## A316198.P1250361444116912157

`A242062(A337555(n+1)+2)`
-/

namespace A316198.P1250361444116912157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242062 (A337555 (n + 1) + 2).toNat

end

end A316198.P1250361444116912157

/-!
# A316199: Number of self-avoiding polygons with perimeter 2*n and sides = 1 that have vertex angles from the set +-Pi/9, +-3*Pi/9, +-5*Pi/9, +-7*Pi/9, not counting rotations and reflections as distinct.

The programs for A316199, there is no canonical definition to state claims against.
-/

/-! ## A316199.P13390683514988455508

`A350811(9*n^n)`
-/

namespace A316199.P13390683514988455508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350811 (9 * n ^ n)

end

end A316199.P13390683514988455508

