import SequenceMachineLib.Basic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C021
import Seq.B000.C024
import Seq.B000.C028
import Seq.B000.C032
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C051
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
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
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C001
import Seq.B008.C000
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
import Seq.Opaque.C009
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024

/-!
# A402604: Number of distinct sums payable with exactly n Euro banknotes (5, 10, 20, 50, 100, 200, 500 Euros).

The programs for A402604, the canonical program `A402604.P8543458739852348000` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402604 has offset 0).

The definition of A402604 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402604.P8543458739852348000

`ogf((1+5x+15x^2+27x^3+31x^4+17x^5+3x^6)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A402604

/-- `ogf((1+5x+15x^2+27x^3+31x^4+17x^5+3x^6)/(1-2x+x^2))` -/
def P8543458739852348000.Spec : Prop :=
  ∀ n, P8543458739852348000.a n = A402604 n

theorem P8543458739852348000.correct : P8543458739852348000.Spec := by
  intro n
  simp only [A402604]

end A402604

/-!
# A402645: Number of bases in which the n-th hexagonal number is a two-digit repdigit.

The programs for A402645, there is no canonical definition to state claims against.
-/

/-! ## A402645.P4810332951372986982

`A033831((n+1)*Δ[n²])`
-/

namespace A402645.P4810332951372986982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033831 ((n + 1 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A402645.P4810332951372986982

/-!
# A402647: Numbers of the form (3*x - 1)*(3*y - 1) with x, y >= 1.

The programs for A402647, the canonical program `A402647.P2681540442674649705` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402647 has offset 1).

The definition of A402647 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402647.P684861671416785567

`3*A402649(n+1)+1`
-/

namespace A402647.P684861671416785567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A402649 (n + 1) + 1

end

end A402647.P684861671416785567

namespace A402647

/-- `3*A402649(n+1)+1` -/
def P684861671416785567.Spec : Prop :=
  ∀ n, P684861671416785567.a n = A402647 (n + 1)

end A402647

/-! ## A402647.P2681540442674649705

`∪[A016957(n), A395997(n+1)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A402647

/-- `∪[A016957(n), A395997(n+1)]` -/
def P2681540442674649705.Spec : Prop :=
  ∀ n, (P2681540442674649705.a n : ℤ) = A402647 (n + 1)

theorem P2681540442674649705.correct : P2681540442674649705.Spec := by
  intro n
  simp only [A402647, Nat.add_sub_cancel]

end A402647

/-! ## A402647.P8552391342306344556

`A016777(A402649(n+1))`
-/

namespace A402647.P8552391342306344556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A402649 (n + 1)).toNat

end

end A402647.P8552391342306344556

namespace A402647

/-- `A016777(A402649(n+1))` -/
def P8552391342306344556.Spec : Prop :=
  ∀ n, P8552391342306344556.a n = A402647 (n + 1)

end A402647

/-! ## A402647.P9048202354258764896

`filter[A226946(n+1), A373977(#)]`
-/

namespace A402647.P9048202354258764896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226946 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373977 (f1 j).toNat = 1) n)

end

end A402647.P9048202354258764896

namespace A402647

/-- `filter[A226946(n+1), A373977(#)]` -/
def P9048202354258764896.Spec : Prop :=
  ∀ n, P9048202354258764896.a n = A402647 (n + 1)

end A402647

/-! ## A402647.P13667208494845635734

`∩[A016777(n), A226946(n+1)]`
-/

namespace A402647.P13667208494845635734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402647.P13667208494845635734

namespace A402647

/-- `∩[A016777(n), A226946(n+1)]` -/
def P13667208494845635734.Spec : Prop :=
  ∀ n, (P13667208494845635734.a n : ℤ) = A402647 (n + 1)

end A402647

/-! ## A402647.P14860751995635500433

`∩[A226946(n+1), A291745(n+1)]`
-/

namespace A402647.P14860751995635500433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291745 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402647.P14860751995635500433

namespace A402647

/-- `∩[A226946(n+1), A291745(n+1)]` -/
def P14860751995635500433.Spec : Prop :=
  ∀ n, (P14860751995635500433.a n : ℤ) = A402647 (n + 1)

end A402647

/-! ## A402647.P16086983449948552568

`∩[A026488(n+1), A226946(n+1)]`
-/

namespace A402647.P16086983449948552568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026488 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402647.P16086983449948552568

namespace A402647

/-- `∩[A026488(n+1), A226946(n+1)]` -/
def P16086983449948552568.Spec : Prop :=
  ∀ n, (P16086983449948552568.a n : ℤ) = A402647 (n + 1)

end A402647

/-!
# A402649: Numbers of the form 3*x*y - x - y with x, y >= 1.

The programs for A402649, the canonical program `A402649.P15754708616911294857` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402649 has offset 1).

The definition of A402649 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402649.P15754708616911294857

`(A402647(n+1)-1)/3`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A402649

/-- `(A402647(n+1)-1)/3` -/
def P15754708616911294857.Spec : Prop :=
  ∀ n, P15754708616911294857.a n = (A402649 (n + 1) : ℚ)

end A402649

/-! ## A402649.P11288208853494617593

`A002264(A402647(n+1))`
-/

namespace A402649.P11288208853494617593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A402647 (n + 1)).toNat

end

end A402649.P11288208853494617593

namespace A402649

/-- `A002264(A402647(n+1))` -/
def P11288208853494617593.Spec : Prop :=
  ∀ n, P11288208853494617593.a n = A402649 (n + 1)

end A402649

/-! ## A402649.P6727290317641975031

`A401617(A051049(A099479(n+1)))+n`
-/

namespace A402649.P6727290317641975031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401617 (A051049 (A099479 (n + 1)).toNat).toNat + (n : ℤ)

end

end A402649.P6727290317641975031

namespace A402649

/-- `A401617(A051049(A099479(n+1)))+n` -/
def P6727290317641975031.Spec : Prop :=
  ∀ n, P6727290317641975031.a n = A402649 (n + 1)

end A402649

/-!
# A402651: a(n) = A289383(A046072(n)); for n >= 3, number of prime races modulo n.

The programs for A402651, the canonical program `A402651.P10268435161352999712` is in `Seq.B008.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402651 has offset 1).

The definition of A402651 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A046072, A289383, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A402651.P10268435161352999712

`A289383(A046072(n+1))`

The canonical program, it is in `Seq.B008.C001`.
-/

namespace A402651

/-- `A289383(A046072(n+1))` -/
def P10268435161352999712.Spec : Prop :=
  ∀ n, P10268435161352999712.a n = A402651 (n + 1)

theorem P10268435161352999712.correct : P10268435161352999712.Spec := by
  intro n
  simp only [A402651, Nat.add_sub_cancel]

end A402651

/-!
# A402653: Numbers that have two different factorizations into the same number of factors > 1 with the same sum.

The programs for A402653, there is no canonical definition to state claims against.
-/

/-! ## A402653.P2226427090671605615

`∩[A068350(n+1), A093859(n+1)]`
-/

namespace A402653.P2226427090671605615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068350 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093859 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402653.P2226427090671605615

/-!
# A402661: a(n) = Bernoulli(n, 1) * n# * (n + 1), where n# is the primorial A034386(n).

The programs for A402661, there is no canonical definition to state claims against.
-/

/-! ## A402661.P15573403744705947745

`A005451(n+1)*A292899(n)`
-/

namespace A402661.P15573403744705947745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005451 (n + 1) * A292899 n

end

end A402661.P15573403744705947745

/-! ## A402661.P12580755607998563732

`A171435(n+1)*A292899(n)`
-/

namespace A402661.P12580755607998563732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (n + 1) * A292899 n

end

end A402661.P12580755607998563732

/-!
# A402663: a(n) = (n + 2) * Sum_{k=0..n} binomial(n, 2*k) * CatalanNumber(k).

The programs for A402663, the canonical program `A402663.P9100002583772759081` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402663 has offset 0).

The definition of A402663 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+2)*∑{#}[n, C(n, 2*#)*A000108(#)]` (program `A402663.P9100002583772759081`, by `A402663.P9100002583772759081.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A402663.P3949664790765534979

`(A002426(n+1)+3*A002426(n))/2`
-/

namespace A402663.P3949664790765534979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002426 (n + 1) + 3 * A002426 n : ℚ) / 2

end

end A402663.P3949664790765534979

namespace A402663

/-- `(A002426(n+1)+3*A002426(n))/2` -/
def P3949664790765534979.Spec : Prop :=
  ∀ n, P3949664790765534979.a n = (A402663 n : ℚ)

end A402663

/-! ## A402663.P9423723716791538160

`(2*n+1)*a(n-1)/(n+1)+3*(n-1)*a(n-2)/n` with `a(0)=2, a(1)=3`
-/

namespace A402663.P9423723716791538160
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 3] fun n a =>
  (2 * n + 1 : ℚ) * a (n - 1) / (n + 1 : ℚ) + (3 * ((n : ℤ) - 1) : ℚ) * a (n - 2) / (n : ℚ)

end

end A402663.P9423723716791538160

namespace A402663

/-- `(2*n+1)*a(n-1)/(n+1)+3*(n-1)*a(n-2)/n` -/
def P9423723716791538160.Spec : Prop :=
  ∀ n, P9423723716791538160.a n = (A402663 n : ℚ)

end A402663

/-! ## A402663.P9100002583772759081

`(n+2)*∑{#}[n, C(n, 2*#)*A000108(#)]`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A402663

/-- `(n+2)*∑{#}[n, C(n, 2*#)*A000108(#)]` -/
def P9100002583772759081.Spec : Prop :=
  ∀ n, P9100002583772759081.a n = A402663 n

theorem P9100002583772759081.correct : P9100002583772759081.Spec := by
  intro n
  simp only [A402663]

end A402663

/-! ## A402663.P7165262210913778692

`(n+2)*A001006(n)`
-/

namespace A402663.P7165262210913778692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A001006 n

end

end A402663.P7165262210913778692

namespace A402663

/-- `(n+2)*A001006(n)` -/
def P7165262210913778692.Spec : Prop :=
  ∀ n, P7165262210913778692.a n = A402663 n

end A402663

/-! ## A402663.P4683430054689632291

`(n+2)*A086246(n+2)`
-/

namespace A402663.P4683430054689632291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A086246 (n + 2)

end

end A402663.P4683430054689632291

namespace A402663

/-- `(n+2)*A086246(n+2)` -/
def P4683430054689632291.Spec : Prop :=
  ∀ n, P4683430054689632291.a n = A402663 n

end A402663

/-! ## A402663.P10416164810849264808

`(n+2)*A168049(n+2)`
-/

namespace A402663.P10416164810849264808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A168049 (n + 2)

end

end A402663.P10416164810849264808

namespace A402663

/-- `(n+2)*A168049(n+2)` -/
def P10416164810849264808.Spec : Prop :=
  ∀ n, P10416164810849264808.a n = A402663 n

end A402663

/-! ## A402663.P4764118501250692551

`A005717(n+1)+A001006(n)`
-/

namespace A402663.P4764118501250692551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005717 (n + 1) + A001006 n

end

end A402663.P4764118501250692551

namespace A402663

/-- `A005717(n+1)+A001006(n)` -/
def P4764118501250692551.Spec : Prop :=
  ∀ n, P4764118501250692551.a n = A402663 n

end A402663

/-! ## A402663.P8264675309127213118

`A005043(n)+A002426(n+1)`
-/

namespace A402663.P8264675309127213118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005043 n + A002426 (n + 1)

end

end A402663.P8264675309127213118

namespace A402663

/-- `A005043(n)+A002426(n+1)` -/
def P8264675309127213118.Spec : Prop :=
  ∀ n, P8264675309127213118.a n = A402663 n

end A402663

/-! ## A402663.P10416016734715324616

`A005773(n+1)+A002426(n)`
-/

namespace A402663.P10416016734715324616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005773 (n + 1) + A002426 n

end

end A402663.P10416016734715324616

namespace A402663

/-- `A005773(n+1)+A002426(n)` -/
def P10416016734715324616.Spec : Prop :=
  ∀ n, P10416016734715324616.a n = A402663 n

end A402663

/-! ## A402663.P16048146343636145507

`A257520(n+1)+A097861(n)+A002426(n)`
-/

namespace A402663.P16048146343636145507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257520 (n + 1) + A097861 n + A002426 n

end

end A402663.P16048146343636145507

namespace A402663

/-- `A257520(n+1)+A097861(n)+A002426(n)` -/
def P16048146343636145507.Spec : Prop :=
  ∀ n, P16048146343636145507.a n = A402663 n

end A402663

/-! ## A402663.P2645184768155498820

`A246437(n+1)+A113682(n)+A005043(n)`
-/

namespace A402663.P2645184768155498820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246437 (n + 1) + A113682 n + A005043 n

end

end A402663.P2645184768155498820

namespace A402663

/-- `A246437(n+1)+A113682(n)+A005043(n)` -/
def P2645184768155498820.Spec : Prop :=
  ∀ n, P2645184768155498820.a n = A402663 n

end A402663

/-! ## A402663.P15803229136830279687

`A372033(n)+A005717(n+1)-A333498(n)`
-/

namespace A402663.P15803229136830279687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372033 n + A005717 (n + 1) - A333498 n

end

end A402663.P15803229136830279687

namespace A402663

/-- `A372033(n)+A005717(n+1)-A333498(n)` -/
def P15803229136830279687.Spec : Prop :=
  ∀ n, P15803229136830279687.a n = A402663 n

end A402663

/-! ## A402663.P12807631980165440866

`A383527(n+1)+A002426(n)-A383527(n)`
-/

namespace A402663.P12807631980165440866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383527 (n + 1) + A002426 n - A383527 n

end

end A402663.P12807631980165440866

namespace A402663

/-- `A383527(n+1)+A002426(n)-A383527(n)` -/
def P12807631980165440866.Spec : Prop :=
  ∀ n, P12807631980165440866.a n = A402663 n

end A402663

/-! ## A402663.P7686683860191004717

`A005717(n+1)+A005043(n+1)+A005043(n)`
-/

namespace A402663.P7686683860191004717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005717 (n + 1) + A005043 (n + 1) + A005043 n

end

end A402663.P7686683860191004717

namespace A402663

/-- `A005717(n+1)+A005043(n+1)+A005043(n)` -/
def P7686683860191004717.Spec : Prop :=
  ∀ n, P7686683860191004717.a n = A402663 n

end A402663

/-! ## A402663.P13796005453978919910

`A257520(n+1)+A097861(n+1)+A005043(n)`
-/

namespace A402663.P13796005453978919910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257520 (n + 1) + A097861 (n + 1) + A005043 n

end

end A402663.P13796005453978919910

namespace A402663

/-- `A257520(n+1)+A097861(n+1)+A005043(n)` -/
def P13796005453978919910.Spec : Prop :=
  ∀ n, P13796005453978919910.a n = A402663 n

end A402663

/-! ## A402663.P10664958417507920758

`A189912(n+1)+A001006(n)-A001006(n+1)`
-/

namespace A402663.P10664958417507920758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189912 (n + 1) + A001006 n - A001006 (n + 1)

end

end A402663.P10664958417507920758

namespace A402663

/-- `A189912(n+1)+A001006(n)-A001006(n+1)` -/
def P10664958417507920758.Spec : Prop :=
  ∀ n, P10664958417507920758.a n = A402663 n

end A402663

/-! ## A402663.P1334202539635914277

`A002426(n+2)-A298300(n+2)`
-/

namespace A402663.P1334202539635914277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002426 (n + 2) - A298300 (n + 2)

end

end A402663.P1334202539635914277

namespace A402663

/-- `A002426(n+2)-A298300(n+2)` -/
def P1334202539635914277.Spec : Prop :=
  ∀ n, P1334202539635914277.a n = A402663 n

end A402663

/-! ## A402663.P17913237395794858382

`A298300(n+3)-(A298300(n+2)+A290380(n+3))`
-/

namespace A402663.P17913237395794858382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298300 (n + 3) - (A298300 (n + 2) + A290380 (n + 3))

end

end A402663.P17913237395794858382

namespace A402663

/-- `A298300(n+3)-(A298300(n+2)+A290380(n+3))` -/
def P17913237395794858382.Spec : Prop :=
  ∀ n, P17913237395794858382.a n = A402663 n

end A402663

/-! ## A402663.P2280179420318083251

`2*A102839(n+1)/(n+1)`
-/

namespace A402663.P2280179420318083251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A102839 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A402663.P2280179420318083251

namespace A402663

/-- `2*A102839(n+1)/(n+1)` -/
def P2280179420318083251.Spec : Prop :=
  ∀ n, P2280179420318083251.a n = (A402663 n : ℚ)

end A402663

/-! ## A402663.P16943708293770326340

`∑{#}[n, (-1)^(n-#)*C(n, #)*A051960(#)]`
-/

namespace A402663.P16943708293770326340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A051960 k : ℚ)

end

end A402663.P16943708293770326340

namespace A402663

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A051960(#)]` -/
def P16943708293770326340.Spec : Prop :=
  ∀ n, P16943708293770326340.a n = (A402663 n : ℚ)

end A402663

/-!
# A402664: Number read at step n when, at each step, the top card of an endless deck of cards, all numbered 1 at the start, is read and put back below the next k cards, where k is the number read, and renumbered c+1 if the card now directly above it shows a number c <= k, or 1 otherwise.

The programs for A402664, there is no canonical definition to state claims against.
-/

/-! ## A402664.P11930564529180857753

`A228528(A060756(n))`
-/

namespace A402664.P11930564529180857753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228528 (A060756 n).toNat

end

end A402664.P11930564529180857753

/-! ## A402664.P41849611929390204

`A298735(A401289(n+1))`
-/

namespace A402664.P41849611929390204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298735 (A401289 (n + 1)).toNat

end

end A402664.P41849611929390204

/-! ## A402664.P1346751421243064036

`A402079(A388970(n+2))`
-/

namespace A402664.P1346751421243064036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402079 (A388970 (n + 2)).toNat

end

end A402664.P1346751421243064036

/-! ## A402664.P15048703067511168871

`A280509(A125975(A154809(A125975(n+2))))`
-/

namespace A402664.P15048703067511168871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280509 (A125975 (A154809 (A125975 (n + 2)).toNat).toNat).toNat

end

end A402664.P15048703067511168871

/-! ## A402664.P13259198227485999527

`A359944(A002625(n))`
-/

namespace A402664.P13259198227485999527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359944 (A002625 n).toNat

end

end A402664.P13259198227485999527

/-!
# A402668: Even numbers x such that A007947(x) and x/A007947(x) are both composite.

The programs for A402668, the canonical program `A402668.P8268810073789351113` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402668 has offset 1).

The definition of A402668 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8535 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402668.P8268810073789351113

`∩[2*n, A378878(n+1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A402668

/-- `∩[2*n, A378878(n+1)]` -/
def P8268810073789351113.Spec : Prop :=
  ∀ n, (P8268810073789351113.a n : ℤ) = A402668 (n + 1)

theorem P8268810073789351113.correct : P8268810073789351113.Spec := by
  intro n
  simp only [A402668, Nat.add_sub_cancel]

end A402668

/-! ## A402668.P13322127681949717946

`∩[A048108(n+1), A177712(n+1)]`
-/

namespace A402668.P13322127681949717946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048108 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177712 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402668.P13322127681949717946

namespace A402668

/-- `∩[A048108(n+1), A177712(n+1)]` -/
def P13322127681949717946.Spec : Prop :=
  ∀ n, (P13322127681949717946.a n : ℤ) = A402668 (n + 1)

end A402668

/-! ## A402668.P11069089802451855417

`∩[A048108(n+1), A363101(n+1)]`
-/

namespace A402668.P11069089802451855417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048108 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363101 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402668.P11069089802451855417

namespace A402668

/-- `∩[A048108(n+1), A363101(n+1)]` -/
def P11069089802451855417.Spec : Prop :=
  ∀ n, (P11069089802451855417.a n : ℤ) = A402668 (n + 1)

end A402668

/-! ## A402668.P112251606989439791

`∩[A048108(n+1), A076771(n+1)]`
-/

namespace A402668.P112251606989439791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048108 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402668.P112251606989439791

namespace A402668

/-- `∩[A048108(n+1), A076771(n+1)]` -/
def P112251606989439791.Spec : Prop :=
  ∀ n, (P112251606989439791.a n : ℤ) = A402668 (n + 1)

end A402668

/-! ## A402668.P871596981109420937

`filter[A378878(n+1), A135528(#)]`
-/

namespace A402668.P871596981109420937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A402668.P871596981109420937

namespace A402668

/-- `filter[A378878(n+1), A135528(#)]` -/
def P871596981109420937.Spec : Prop :=
  ∀ n, P871596981109420937.a n = A402668 (n + 1)

end A402668

/-! ## A402668.P10431620572805810496

`filter[A378878(n+1), A059841(#)]`
-/

namespace A402668.P10431620572805810496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A402668.P10431620572805810496

namespace A402668

/-- `filter[A378878(n+1), A059841(#)]` -/
def P10431620572805810496.Spec : Prop :=
  ∀ n, P10431620572805810496.a n = A402668 (n + 1)

end A402668

/-! ## A402668.P11739478444271331036

`filter[A378878(n+1), A266591(#)]`
-/

namespace A402668.P11739478444271331036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A402668.P11739478444271331036

namespace A402668

/-- `filter[A378878(n+1), A266591(#)]` -/
def P11739478444271331036.Spec : Prop :=
  ∀ n, P11739478444271331036.a n = A402668 (n + 1)

end A402668

/-! ## A402668.P4906451334911849591

`filter[A378878(n+1), A267043(#)]`
-/

namespace A402668.P4906451334911849591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A402668.P4906451334911849591

namespace A402668

/-- `filter[A378878(n+1), A267043(#)]` -/
def P4906451334911849591.Spec : Prop :=
  ∀ n, P4906451334911849591.a n = A402668 (n + 1)

end A402668

/-!
# A402669: Odd numbers x such that A007947(x) and x/A007947(x) are both composite.

The programs for A402669, the canonical program `A402669.P9044068920150910160` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402669 has offset 1).

The definition of A402669 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1465 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402669.P9044068920150910160

`∩[2*n+1, A378878(n+1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A402669

/-- `∩[2*n+1, A378878(n+1)]` -/
def P9044068920150910160.Spec : Prop :=
  ∀ n, (P9044068920150910160.a n : ℤ) = A402669 (n + 1)

theorem P9044068920150910160.correct : P9044068920150910160.Spec := by
  intro n
  simp only [A402669, Nat.add_sub_cancel]

end A402669

/-! ## A402669.P5781809996094067193

`filter[A378878(n+1), A353569(#)]`
-/

namespace A402669.P5781809996094067193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353569 (f1 j).toNat = 1) n)

end

end A402669.P5781809996094067193

namespace A402669

/-- `filter[A378878(n+1), A353569(#)]` -/
def P5781809996094067193.Spec : Prop :=
  ∀ n, P5781809996094067193.a n = A402669 (n + 1)

end A402669

/-! ## A402669.P10032485127356297992

`∩[A048108(n+1), A360769(n+1)]`
-/

namespace A402669.P10032485127356297992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048108 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360769 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402669.P10032485127356297992

namespace A402669

/-- `∩[A048108(n+1), A360769(n+1)]` -/
def P10032485127356297992.Spec : Prop :=
  ∀ n, (P10032485127356297992.a n : ℤ) = A402669 (n + 1)

end A402669

/-! ## A402669.P951485070257925919

`∩[A048108(n+1), A061346(n+1)]`
-/

namespace A402669.P951485070257925919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048108 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061346 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402669.P951485070257925919

namespace A402669

/-- `∩[A048108(n+1), A061346(n+1)]` -/
def P951485070257925919.Spec : Prop :=
  ∀ n, (P951485070257925919.a n : ℤ) = A402669 (n + 1)

end A402669

/-! ## A402669.P3097055510413064530

`filter[A378878(n+1), A000035(#)]`
-/

namespace A402669.P3097055510413064530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A402669.P3097055510413064530

namespace A402669

/-- `filter[A378878(n+1), A000035(#)]` -/
def P3097055510413064530.Spec : Prop :=
  ∀ n, P3097055510413064530.a n = A402669 (n + 1)

end A402669

/-! ## A402669.P18411211212203994153

`filter[A378878(n+1), A266070(#)]`
-/

namespace A402669.P18411211212203994153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A402669.P18411211212203994153

namespace A402669

/-- `filter[A378878(n+1), A266070(#)]` -/
def P18411211212203994153.Spec : Prop :=
  ∀ n, P18411211212203994153.a n = A402669 (n + 1)

end A402669

/-! ## A402669.P1050145475762874960

`filter[A378878(n+1), A266246(#)]`
-/

namespace A402669.P1050145475762874960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266246 (f1 j).toNat = 1) n)

end

end A402669.P1050145475762874960

namespace A402669

/-- `filter[A378878(n+1), A266246(#)]` -/
def P1050145475762874960.Spec : Prop :=
  ∀ n, P1050145475762874960.a n = A402669 (n + 1)

end A402669

/-! ## A402669.P7650709692920523989

`filter[A378878(n+1), A266444(#)]`
-/

namespace A402669.P7650709692920523989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266444 (f1 j).toNat = 1) n)

end

end A402669.P7650709692920523989

namespace A402669

/-- `filter[A378878(n+1), A266444(#)]` -/
def P7650709692920523989.Spec : Prop :=
  ∀ n, P7650709692920523989.a n = A402669 (n + 1)

end A402669

/-! ## A402669.P218554735648813288

`filter[A378878(n+1), A266611(#)]`
-/

namespace A402669.P218554735648813288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266611 (f1 j).toNat = 1) n)

end

end A402669.P218554735648813288

namespace A402669

/-- `filter[A378878(n+1), A266611(#)]` -/
def P218554735648813288.Spec : Prop :=
  ∀ n, P218554735648813288.a n = A402669 (n + 1)

end A402669

/-! ## A402669.P10287697420729101682

`filter[A378878(n+1), A266719(#)]`
-/

namespace A402669.P10287697420729101682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266719 (f1 j).toNat = 1) n)

end

end A402669.P10287697420729101682

namespace A402669

/-- `filter[A378878(n+1), A266719(#)]` -/
def P10287697420729101682.Spec : Prop :=
  ∀ n, P10287697420729101682.a n = A402669 (n + 1)

end A402669

/-! ## A402669.P2983344795038129188

`filter[A378878(n+1), A266789(#)]`
-/

namespace A402669.P2983344795038129188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266789 (f1 j).toNat = 1) n)

end

end A402669.P2983344795038129188

namespace A402669

/-- `filter[A378878(n+1), A266789(#)]` -/
def P2983344795038129188.Spec : Prop :=
  ∀ n, P2983344795038129188.a n = A402669 (n + 1)

end A402669

/-! ## A402669.P10736083091538862390

`filter[A378878(n+1), A267155(#)]`
-/

namespace A402669.P10736083091538862390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267155 (f1 j).toNat = 1) n)

end

end A402669.P10736083091538862390

namespace A402669

/-- `filter[A378878(n+1), A267155(#)]` -/
def P10736083091538862390.Spec : Prop :=
  ∀ n, P10736083091538862390.a n = A402669 (n + 1)

end A402669

/-! ## A402669.P5242749102435874719

`filter[A378878(n+1), A267256(#)]`
-/

namespace A402669.P5242749102435874719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267256 (f1 j).toNat = 1) n)

end

end A402669.P5242749102435874719

namespace A402669

/-- `filter[A378878(n+1), A267256(#)]` -/
def P5242749102435874719.Spec : Prop :=
  ∀ n, P5242749102435874719.a n = A402669 (n + 1)

end A402669

/-! ## A402669.P3999574763510876864

`filter[A378878(n+1), A272664(#)]`
-/

namespace A402669.P3999574763510876864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A272664 (f1 j).toNat = 1) n)

end

end A402669.P3999574763510876864

namespace A402669

/-- `filter[A378878(n+1), A272664(#)]` -/
def P3999574763510876864.Spec : Prop :=
  ∀ n, P3999574763510876864.a n = A402669 (n + 1)

end A402669

/-! ## A402669.P11780932865227788941

`filter[A378878(n+1), A296066(#)]`
-/

namespace A402669.P11780932865227788941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A296066 (f1 j).toNat = 1) n)

end

end A402669.P11780932865227788941

namespace A402669

/-- `filter[A378878(n+1), A296066(#)]` -/
def P11780932865227788941.Spec : Prop :=
  ∀ n, P11780932865227788941.a n = A402669 (n + 1)

end A402669

/-! ## A402669.P215995606144063441

`∩[A048108(n+1), A257591(n+1)]`
-/

namespace A402669.P215995606144063441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048108 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402669.P215995606144063441

namespace A402669

/-- `∩[A048108(n+1), A257591(n+1)]` -/
def P215995606144063441.Spec : Prop :=
  ∀ n, (P215995606144063441.a n : ℤ) = A402669 (n + 1)

end A402669

/-!
# A402670: Even cubefree nonsquares whose factorization into a product of primes contains exactly one square.

The programs for A402670, the canonical program `A402670.P15101903665497287934` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402670 has offset 1).

The definition of A402670 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8944 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402670.P15101903665497287934

`∩[2*n, A324519(n+2)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A402670

/-- `∩[2*n, A324519(n+2)]` -/
def P15101903665497287934.Spec : Prop :=
  ∀ n, (P15101903665497287934.a n : ℤ) = A402670 (n + 1)

theorem P15101903665497287934.correct : P15101903665497287934.Spec := by
  intro n
  simp only [A402670, Nat.add_sub_cancel]

end A402670

/-! ## A402670.P6217546895101198581

`∩[2*n, A072357(n+1)]`
-/

namespace A402670.P6217546895101198581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402670.P6217546895101198581

namespace A402670

/-- `∩[2*n, A072357(n+1)]` -/
def P6217546895101198581.Spec : Prop :=
  ∀ n, (P6217546895101198581.a n : ℤ) = A402670 (n + 1)

end A402670

/-! ## A402670.P3473297226191861882

`∩[A072357(n+1), A078514(n+1)]`
-/

namespace A402670.P3473297226191861882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402670.P3473297226191861882

namespace A402670

/-- `∩[A072357(n+1), A078514(n+1)]` -/
def P3473297226191861882.Spec : Prop :=
  ∀ n, (P3473297226191861882.a n : ℤ) = A402670 (n + 1)

end A402670

/-! ## A402670.P14854749183223735837

`∩[2*n, A060687(n+2)]`
-/

namespace A402670.P14854749183223735837
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060687 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402670.P14854749183223735837

namespace A402670

/-- `∩[2*n, A060687(n+2)]` -/
def P14854749183223735837.Spec : Prop :=
  ∀ n, (P14854749183223735837.a n : ℤ) = A402670 (n + 1)

end A402670

/-! ## A402670.P14299403579111754152

`filter[A020739(n), A359474(#)]`
-/

namespace A402670.P14299403579111754152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020739 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359474 (f1 j).toNat = 1) n)

end

end A402670.P14299403579111754152

namespace A402670

/-- `filter[A020739(n), A359474(#)]` -/
def P14299403579111754152.Spec : Prop :=
  ∀ n, P14299403579111754152.a n = A402670 (n + 1)

end A402670

/-! ## A402670.P4708769162560493818

`filter[A020739(n), A359475(#)]`
-/

namespace A402670.P4708769162560493818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020739 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A402670.P4708769162560493818

namespace A402670

/-- `filter[A020739(n), A359475(#)]` -/
def P4708769162560493818.Spec : Prop :=
  ∀ n, P4708769162560493818.a n = A402670 (n + 1)

end A402670

/-! ## A402670.P4653367349190384236

`filter[A020744(n), A359474(#)]`
-/

namespace A402670.P4653367349190384236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020744 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359474 (f1 j).toNat = 1) n)

end

end A402670.P4653367349190384236

namespace A402670

/-- `filter[A020744(n), A359474(#)]` -/
def P4653367349190384236.Spec : Prop :=
  ∀ n, P4653367349190384236.a n = A402670 (n + 1)

end A402670

/-! ## A402670.P5430664406027048244

`filter[A020744(n), A359475(#)]`
-/

namespace A402670.P5430664406027048244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020744 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A402670.P5430664406027048244

namespace A402670

/-- `filter[A020744(n), A359475(#)]` -/
def P5430664406027048244.Spec : Prop :=
  ∀ n, P5430664406027048244.a n = A402670 (n + 1)

end A402670

/-! ## A402670.P5722418943653966218

`filter[A004277(n), A359475(#)]`
-/

namespace A402670.P5722418943653966218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A402670.P5722418943653966218

namespace A402670

/-- `filter[A004277(n), A359475(#)]` -/
def P5722418943653966218.Spec : Prop :=
  ∀ n, P5722418943653966218.a n = A402670 (n + 1)

end A402670

/-! ## A402670.P14758245495856648709

`filter[A057543(n), A359474(#)]`
-/

namespace A402670.P14758245495856648709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057543 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359474 (f1 j).toNat = 1) n)

end

end A402670.P14758245495856648709

namespace A402670

/-- `filter[A057543(n), A359474(#)]` -/
def P14758245495856648709.Spec : Prop :=
  ∀ n, P14758245495856648709.a n = A402670 (n + 1)

end A402670

/-! ## A402670.P14176975060535342056

`filter[A057543(n), A359475(#)]`
-/

namespace A402670.P14176975060535342056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057543 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A402670.P14176975060535342056

namespace A402670

/-- `filter[A057543(n), A359475(#)]` -/
def P14176975060535342056.Spec : Prop :=
  ∀ n, P14176975060535342056.a n = A402670 (n + 1)

end A402670

/-! ## A402670.P15139423737428905900

`filter[A092535(n), A359475(#)]`
-/

namespace A402670.P15139423737428905900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092535 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A402670.P15139423737428905900

namespace A402670

/-- `filter[A092535(n), A359475(#)]` -/
def P15139423737428905900.Spec : Prop :=
  ∀ n, P15139423737428905900.a n = A402670 (n + 1)

end A402670

/-! ## A402670.P8254037323190998894

`filter[A103517(n), A359475(#)]`
-/

namespace A402670.P8254037323190998894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A402670.P8254037323190998894

namespace A402670

/-- `filter[A103517(n), A359475(#)]` -/
def P8254037323190998894.Spec : Prop :=
  ∀ n, P8254037323190998894.a n = A402670 (n + 1)

end A402670

/-! ## A402670.P8603986559613107794

`filter[A004275(n+1), A359475(#)]`
-/

namespace A402670.P8603986559613107794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A402670.P8603986559613107794

namespace A402670

/-- `filter[A004275(n+1), A359475(#)]` -/
def P8603986559613107794.Spec : Prop :=
  ∀ n, P8603986559613107794.a n = A402670 (n + 1)

end A402670

/-! ## A402670.P16949924402782959106

`filter[A005843(n+1), A359475(#)]`
-/

namespace A402670.P16949924402782959106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A402670.P16949924402782959106

namespace A402670

/-- `filter[A005843(n+1), A359475(#)]` -/
def P16949924402782959106.Spec : Prop :=
  ∀ n, P16949924402782959106.a n = A402670 (n + 1)

end A402670

/-! ## A402670.P4288795332918212842

`∩[A072357(n+1), A103517(n)]`
-/

namespace A402670.P4288795332918212842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402670.P4288795332918212842

namespace A402670

/-- `∩[A072357(n+1), A103517(n)]` -/
def P4288795332918212842.Spec : Prop :=
  ∀ n, (P4288795332918212842.a n : ℤ) = A402670 (n + 1)

end A402670

/-! ## A402670.P10116673171267001670

`filter[A004278(n+1), A359475(#)]`
-/

namespace A402670.P10116673171267001670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004278 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A402670.P10116673171267001670

namespace A402670

/-- `filter[A004278(n+1), A359475(#)]` -/
def P10116673171267001670.Spec : Prop :=
  ∀ n, P10116673171267001670.a n = A402670 (n + 1)

end A402670

/-! ## A402670.P5704449942055637564

`filter[A004279(n), A359475(#)]`
-/

namespace A402670.P5704449942055637564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004279 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A402670.P5704449942055637564

namespace A402670

/-- `filter[A004279(n), A359475(#)]` -/
def P5704449942055637564.Spec : Prop :=
  ∀ n, P5704449942055637564.a n = A402670 (n + 1)

end A402670

/-! ## A402670.P14342652032324291789

`filter[A004271(n+1), A359475(#)]`
-/

namespace A402670.P14342652032324291789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004271 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A402670.P14342652032324291789

namespace A402670

/-- `filter[A004271(n+1), A359475(#)]` -/
def P14342652032324291789.Spec : Prop :=
  ∀ n, P14342652032324291789.a n = A402670 (n + 1)

end A402670

/-! ## A402670.P6626148226930672488

`filter[A004272(n+1), A359475(#)]`
-/

namespace A402670.P6626148226930672488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A402670.P6626148226930672488

namespace A402670

/-- `filter[A004272(n+1), A359475(#)]` -/
def P6626148226930672488.Spec : Prop :=
  ∀ n, P6626148226930672488.a n = A402670 (n + 1)

end A402670

/-!
# A402671: Odd cubefree nonsquares whose factorization into a product of primes contains exactly one square.

The programs for A402671, the canonical program `A402671.P13479458117502659840` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402671 has offset 1).

The definition of A402671 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6569 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402671.P13479458117502659840

`filter[2*n+1, A359475(#)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A402671

/-- `filter[2*n+1, A359475(#)]` -/
def P13479458117502659840.Spec : Prop :=
  ∀ n, (P13479458117502659840.a n : ℤ) = A402671 (n + 1)

theorem P13479458117502659840.correct : P13479458117502659840.Spec := by
  intro n
  simp only [A402671, Nat.add_sub_cancel]

end A402671

/-! ## A402671.P3256177838681216233

`∩[2*n+1, A072357(n+1)]`
-/

namespace A402671.P3256177838681216233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P3256177838681216233

namespace A402671

/-- `∩[2*n+1, A072357(n+1)]` -/
def P3256177838681216233.Spec : Prop :=
  ∀ n, (P3256177838681216233.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P11244565304484741026

`∩[A072357(n+1), A124438(n+1)]`
-/

namespace A402671.P11244565304484741026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124438 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P11244565304484741026

namespace A402671

/-- `∩[A072357(n+1), A124438(n+1)]` -/
def P11244565304484741026.Spec : Prop :=
  ∀ n, (P11244565304484741026.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P5635953507996834409

`∩[A072357(n+1), A139392(n+1)]`
-/

namespace A402671.P5635953507996834409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P5635953507996834409

namespace A402671

/-- `∩[A072357(n+1), A139392(n+1)]` -/
def P5635953507996834409.Spec : Prop :=
  ∀ n, (P5635953507996834409.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P15464377415468610047

`∩[A072357(n+1), A274720(n+1)]`
-/

namespace A402671.P15464377415468610047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274720 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P15464377415468610047

namespace A402671

/-- `∩[A072357(n+1), A274720(n+1)]` -/
def P15464377415468610047.Spec : Prop :=
  ∀ n, (P15464377415468610047.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P13118638267743556877

`∩[A072357(n+1), A360769(n+1)]`
-/

namespace A402671.P13118638267743556877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360769 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P13118638267743556877

namespace A402671

/-- `∩[A072357(n+1), A360769(n+1)]` -/
def P13118638267743556877.Spec : Prop :=
  ∀ n, (P13118638267743556877.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P10315671434439493626

`∩[A072357(n+1), A381823(n+1)]`
-/

namespace A402671.P10315671434439493626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381823 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P10315671434439493626

namespace A402671

/-- `∩[A072357(n+1), A381823(n+1)]` -/
def P10315671434439493626.Spec : Prop :=
  ∀ n, (P10315671434439493626.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P15905327889758484506

`∩[A072357(n+1), A381950(n+1)]`
-/

namespace A402671.P15905327889758484506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381950 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P15905327889758484506

namespace A402671

/-- `∩[A072357(n+1), A381950(n+1)]` -/
def P15905327889758484506.Spec : Prop :=
  ∀ n, (P15905327889758484506.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P15165332620534375903

`∩[A060687(n+1), A360769(n+1)]`
-/

namespace A402671.P15165332620534375903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060687 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360769 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P15165332620534375903

namespace A402671

/-- `∩[A060687(n+1), A360769(n+1)]` -/
def P15165332620534375903.Spec : Prop :=
  ∀ n, (P15165332620534375903.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P15518784956713830927

`∩[A060687(n+1), A391025(n+1)]`
-/

namespace A402671.P15518784956713830927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060687 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391025 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P15518784956713830927

namespace A402671

/-- `∩[A060687(n+1), A391025(n+1)]` -/
def P15518784956713830927.Spec : Prop :=
  ∀ n, (P15518784956713830927.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P14373988491408944042

`∩[A060687(n+1), A333326(n+1)]`
-/

namespace A402671.P14373988491408944042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060687 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333326 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P14373988491408944042

namespace A402671

/-- `∩[A060687(n+1), A333326(n+1)]` -/
def P14373988491408944042.Spec : Prop :=
  ∀ n, (P14373988491408944042.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P1237794953720728744

`∩[A072357(n+1), A333326(n+1)]`
-/

namespace A402671.P1237794953720728744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333326 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P1237794953720728744

namespace A402671

/-- `∩[A072357(n+1), A333326(n+1)]` -/
def P1237794953720728744.Spec : Prop :=
  ∀ n, (P1237794953720728744.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P6470316455948484731

`∩[A060687(n+1), A348741(n+1)]`
-/

namespace A402671.P6470316455948484731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060687 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348741 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P6470316455948484731

namespace A402671

/-- `∩[A060687(n+1), A348741(n+1)]` -/
def P6470316455948484731.Spec : Prop :=
  ∀ n, (P6470316455948484731.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P17226111972455785515

`∩[A072357(n+1), A348741(n+1)]`
-/

namespace A402671.P17226111972455785515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348741 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P17226111972455785515

namespace A402671

/-- `∩[A072357(n+1), A348741(n+1)]` -/
def P17226111972455785515.Spec : Prop :=
  ∀ n, (P17226111972455785515.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P12320308324346882030

`∩[A060687(n+1), A176847(n+1)]`
-/

namespace A402671.P12320308324346882030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060687 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176847 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P12320308324346882030

namespace A402671

/-- `∩[A060687(n+1), A176847(n+1)]` -/
def P12320308324346882030.Spec : Prop :=
  ∀ n, (P12320308324346882030.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P17502211441960869449

`∩[A072357(n+1), A176847(n+1)]`
-/

namespace A402671.P17502211441960869449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176847 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P17502211441960869449

namespace A402671

/-- `∩[A072357(n+1), A176847(n+1)]` -/
def P17502211441960869449.Spec : Prop :=
  ∀ n, (P17502211441960869449.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P17318981450027000015

`∩[A381823(n+1), A393946(n+1)]`
-/

namespace A402671.P17318981450027000015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381823 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P17318981450027000015

namespace A402671

/-- `∩[A381823(n+1), A393946(n+1)]` -/
def P17318981450027000015.Spec : Prop :=
  ∀ n, (P17318981450027000015.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P15024691421687574159

`∩[A376250(n+1), A381823(n+1)]`
-/

namespace A402671.P15024691421687574159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376250 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381823 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P15024691421687574159

namespace A402671

/-- `∩[A376250(n+1), A381823(n+1)]` -/
def P15024691421687574159.Spec : Prop :=
  ∀ n, (P15024691421687574159.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P16167495336404225512

`∩[A072357(n+1), A381956(n+1)]`
-/

namespace A402671.P16167495336404225512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381956 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P16167495336404225512

namespace A402671

/-- `∩[A072357(n+1), A381956(n+1)]` -/
def P16167495336404225512.Spec : Prop :=
  ∀ n, (P16167495336404225512.a n : ℤ) = A402671 (n + 1)

end A402671

/-! ## A402671.P13937382121261372678

`∩[A060687(n+1), A082686(n+1)]`
-/

namespace A402671.P13937382121261372678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060687 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402671.P13937382121261372678

namespace A402671

/-- `∩[A060687(n+1), A082686(n+1)]` -/
def P13937382121261372678.Spec : Prop :=
  ∀ n, (P13937382121261372678.a n : ℤ) = A402671 (n + 1)

end A402671

/-!
# A402673: Exponentially odd numbers that are perfect powers.

The programs for A402673, there is no canonical definition to state claims against.
-/

/-! ## A402673.P12787449164219860032

`∩[A070265(n+1), A335988(n+1)]`
-/

namespace A402673.P12787449164219860032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070265 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335988 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402673.P12787449164219860032

/-! ## A402673.P6630845078701207485

`∩[A076467(n+1), A335988(n+1)]`
-/

namespace A402673.P6630845078701207485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076467 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335988 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402673.P6630845078701207485

/-! ## A402673.P6382050243877273076

`∩[A335988(n+1), A402672(n+1)]`
-/

namespace A402673.P6382050243877273076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335988 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402672 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402673.P6382050243877273076

/-! ## A402673.P9651917026689582113

`∩[A382062(n+1), A402672(n+1)]`
-/

namespace A402673.P9651917026689582113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402672 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402673.P9651917026689582113

/-! ## A402673.P3584610688377516514

`∩[A001597(n+1), A335988(n+1)]`
-/

namespace A402673.P3584610688377516514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335988 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402673.P3584610688377516514

/-!
# A402674: Exponentially odd Achilles numbers.

The programs for A402674, there is no canonical definition to state claims against.
-/

/-! ## A402674.P2885454628676458830

`∩[A335988(n+1), A388293(n+1)]`
-/

namespace A402674.P2885454628676458830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335988 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388293 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402674.P2885454628676458830

/-! ## A402674.P10124737441282534573

`∩[A335988(n+1), A391980(n+1)]`
-/

namespace A402674.P10124737441282534573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335988 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402674.P10124737441282534573

/-! ## A402674.P1715007033540466615

`∩[A052486(n+1), A335988(n+1)]`
-/

namespace A402674.P1715007033540466615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335988 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402674.P1715007033540466615

/-! ## A402674.P18341137968926434133

`∩[A335988(n+1), A389959(n+1)]`
-/

namespace A402674.P18341137968926434133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335988 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389959 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402674.P18341137968926434133

/-! ## A402674.P10688787445383281993

`filter[A052486(n+1), A295316(#)]`
-/

namespace A402674.P10688787445383281993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A295316 (f1 j).toNat = 1) n)

end

end A402674.P10688787445383281993

/-!
# A402680: Number of two-digit Brazilian representations of n as aa_b, with 1 < a < b < n-1.

The programs for A402680, the canonical program `A402680.P8431924174075925229` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402680 has offset 1).

The definition of A402680 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402680.P8431924174075925229

`A033831(n+1)-A157928(n)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A402680

/-- `A033831(n+1)-A157928(n)` -/
def P8431924174075925229.Spec : Prop :=
  ∀ n, P8431924174075925229.a n = A402680 (n + 1)

theorem P8431924174075925229.correct : P8431924174075925229.Spec := by
  intro n
  simp only [A402680, Nat.add_sub_cancel]

end A402680

/-! ## A402680.P7922770633207623279

`A220136(n+1)-A402681(n+1)`
-/

namespace A402680.P7922770633207623279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1) - A402681 (n + 1)

end

end A402680.P7922770633207623279

namespace A402680

/-- `A220136(n+1)-A402681(n+1)` -/
def P7922770633207623279.Spec : Prop :=
  ∀ n, P7922770633207623279.a n = A402680 (n + 1)

end A402680

/-! ## A402680.P798613831360198364

`A097208(n)%A321469(n+1)`
-/

namespace A402680.P798613831360198364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A097208 n) (A321469 (n + 1))

end

end A402680.P798613831360198364

namespace A402680

/-- `A097208(n)%A321469(n+1)` -/
def P798613831360198364.Spec : Prop :=
  ∀ n, P798613831360198364.a n = A402680 (n + 1)

end A402680

/-! ## A402680.P5637465703478525877

`and(A074169(n+1), A403082(n+1))`
-/

namespace A402680.P5637465703478525877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A074169 (n + 1)) (A403082 (n + 1))

end

end A402680.P5637465703478525877

namespace A402680

/-- `and(A074169(n+1), A403082(n+1))` -/
def P5637465703478525877.Spec : Prop :=
  ∀ n, P5637465703478525877.a n = A402680 (n + 1)

end A402680

/-! ## A402680.P15623742218281697400

`A074169(n+1)%A234013(n+1)`
-/

namespace A402680.P15623742218281697400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A074169 (n + 1)) (A234013 (n + 1))

end

end A402680.P15623742218281697400

namespace A402680

/-- `A074169(n+1)%A234013(n+1)` -/
def P15623742218281697400.Spec : Prop :=
  ∀ n, P15623742218281697400.a n = A402680 (n + 1)

end A402680

/-!
# A402681: Number of Brazilian representations of n having at least three digits (repdigits in bases b >= 2); denoted by beta"(n).

The programs for A402681, there is no canonical definition to state claims against.
-/

/-! ## A402681.P16557254312218226730

`A220136(n+1)-A402680(n+1)`
-/

namespace A402681.P16557254312218226730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220136 (n + 1) - A402680 (n + 1)

end

end A402681.P16557254312218226730

/-! ## A402681.P4522561540291398259

`and(A250237(n+1), A373832(n+1))`
-/

namespace A402681.P4522561540291398259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A250237 (n + 1)) (A373832 (n + 1))

end

end A402681.P4522561540291398259

/-! ## A402681.P12333719847395457416

`A369036(A049399(n+1))`
-/

namespace A402681.P12333719847395457416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369036 (A049399 (n + 1)).toNat

end

end A402681.P12333719847395457416

/-! ## A402681.P1088858539969370361

`A078672(n+6)%A055443(n+1)`
-/

namespace A402681.P1088858539969370361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A078672 (n + 6)) (A055443 (n + 1))

end

end A402681.P1088858539969370361

/-! ## A402681.P3119817339162621351

`and(A078672(n+6), A286654(n+1))`
-/

namespace A402681.P3119817339162621351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A078672 (n + 6)) (A286654 (n + 1))

end

end A402681.P3119817339162621351

/-!
# A402682: Number of positive integers m <= 5^n outside 1 + K_5 that create no 5-term arithmetic progression with m as first term and four terms in the tail {1+x: x >= 5^n, all base-5 digits of x in {0,1,2,3}}.

The programs for A402682, the canonical program `A402682.P14141162490307084383` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402682 has offset 1).

The definition of A402682 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402682.P14141162490307084383

`ogf((2x^5-2x^6)/(1-15x+80x^2-167x^3+62x^4+93x^5+116x^6-22x^7-40x^8))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A402682

/-- `ogf((2x^5-2x^6)/(1-15x+80x^2-167x^3+62x^4+93x^5+116x^6-22x^7-40x^8))` -/
def P14141162490307084383.Spec : Prop :=
  ∀ n, P14141162490307084383.a n = A402682 (n + 1)

theorem P14141162490307084383.correct : P14141162490307084383.Spec := by
  intro n
  simp only [A402682, Nat.add_sub_cancel]

end A402682

/-! ## A402682.P8590537991582882680

`A004524(A323346(A038504(n+1))-n)`
-/

namespace A402682.P8590537991582882680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A323346 (A038504 (n + 1)).toNat - (n : ℤ)).toNat

end

end A402682.P8590537991582882680

namespace A402682

/-- `A004524(A323346(A038504(n+1))-n)` -/
def P8590537991582882680.Spec : Prop :=
  ∀ n, P8590537991582882680.a n = A402682 (n + 1)

end A402682

/-! ## A402682.P14238398975308029210

`A342712(A124808(A248333(A000217(A342712(n+1)))))`
-/

namespace A402682.P14238398975308029210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342712 (A124808 (A248333 (A000217 (A342712 (n + 1)).toNat).toNat).toNat).toNat

end

end A402682.P14238398975308029210

namespace A402682

/-- `A342712(A124808(A248333(A000217(A342712(n+1)))))` -/
def P14238398975308029210.Spec : Prop :=
  ∀ n, P14238398975308029210.a n = A402682 (n + 1)

end A402682

/-!
# A402687: Lexicographically earliest sequence of positive integers in which every term after the first divides one more than the product of its two neighbors and no ordered pair of consecutive terms occurs twice.

The programs for A402687, there is no canonical definition to state claims against.
-/

/-! ## A402687.P1337784961461714794

`A324286(A381069(n+2))`
-/

namespace A402687.P1337784961461714794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324286 (A381069 (n + 2)).toNat

end

end A402687.P1337784961461714794

/-! ## A402687.P4116092109034294732

`A139124(A317318(n))`
-/

namespace A402687.P4116092109034294732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139124 (A317318 n).toNat

end

end A402687.P4116092109034294732

/-! ## A402687.P10319033335884533851

`A287051(A077741(n+1))`
-/

namespace A402687.P10319033335884533851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287051 (A077741 (n + 1)).toNat

end

end A402687.P10319033335884533851

/-! ## A402687.P13848250277798618064

`A124768(A306899(n+1))`
-/

namespace A402687.P13848250277798618064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124768 (A306899 (n + 1)).toNat

end

end A402687.P13848250277798618064

/-! ## A402687.P9279590451391062945

`A368147(A101318(n+1))`
-/

namespace A402687.P9279590451391062945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368147 (A101318 (n + 1)).toNat

end

end A402687.P9279590451391062945

/-!
# A402688: Positions of 1's in A402687.

The programs for A402688, there is no canonical definition to state claims against.
-/

/-! ## A402688.P13155570260288740198

`A100417(A018155(n))`
-/

namespace A402688.P13155570260288740198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100417 (A018155 n).toNat

end

end A402688.P13155570260288740198

/-! ## A402688.P10163379792661404965

`A229219(A018044(n))`
-/

namespace A402688.P10163379792661404965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229219 (A018044 n).toNat

end

end A402688.P10163379792661404965

/-! ## A402688.P15970539123620914261

`A235963(A027099(n))`
-/

namespace A402688.P15970539123620914261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235963 (A027099 n).toNat

end

end A402688.P15970539123620914261

/-! ## A402688.P14032328187511682039

`A116939(A163315(n))`
-/

namespace A402688.P14032328187511682039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116939 (A163315 n).toNat

end

end A402688.P14032328187511682039

/-! ## A402688.P15667717645935277293

`A161205(A114624(n+1))`
-/

namespace A402688.P15667717645935277293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161205 (A114624 (n + 1)).toNat

end

end A402688.P15667717645935277293

/-!
# A402689: Numbers that are the area - inradius of a primitive Pythagorean triple.

The programs for A402689, there is no canonical definition to state claims against.
-/

/-! ## A402689.P18214572049755500010

`A024406(n+1)-A024406(n+1)/A094183(n+1)`
-/

namespace A402689.P18214572049755500010
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024406 (n + 1) : ℚ) - (A024406 (n + 1) : ℚ) / (A094183 (n + 1) : ℚ)

end

end A402689.P18214572049755500010

/-!
# A402695: a(n) is the maximum number of subsets of an n-element set of positive integers that can be written in the form {x, 2x, 3x, 5x} for some positive integer x.

The programs for A402695, the canonical program `A402695.P9430086521158809628` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402695 has offset 1).

The definition of A402695 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402695.P9430086521158809628

`n+1-A123579(n+1)`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A402695

/-- `n+1-A123579(n+1)` -/
def P9430086521158809628.Spec : Prop :=
  ∀ n, P9430086521158809628.a n = A402695 (n + 1)

theorem P9430086521158809628.correct : P9430086521158809628.Spec := by
  intro n
  simp only [A402695, Nat.add_sub_cancel]

end A402695

/-! ## A402695.P6680339436592679621

`A123580(A123575(n+1))`
-/

namespace A402695.P6680339436592679621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123580 (A123575 (n + 1)).toNat

end

end A402695.P6680339436592679621

namespace A402695

/-- `A123580(A123575(n+1))` -/
def P6680339436592679621.Spec : Prop :=
  ∀ n, P6680339436592679621.a n = A402695 (n + 1)

end A402695

/-! ## A402695.P348902420512297553

`A302931(A078175(n+2))`
-/

namespace A402695.P348902420512297553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302931 (A078175 (n + 2)).toNat

end

end A402695.P348902420512297553

namespace A402695

/-- `A302931(A078175(n+2))` -/
def P348902420512297553.Spec : Prop :=
  ∀ n, P348902420512297553.a n = A402695 (n + 1)

end A402695

/-!
# A402698: Maximum number of abelian subgroups needed to cover a finite group with at most n pairwise noncommuting elements.

The programs for A402698, there is no canonical definition to state claims against.
-/

/-! ## A402698.P4186654520841495565

`A305461(A401676(n+1))`
-/

namespace A402698.P4186654520841495565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305461 (A401676 (n + 1)).toNat

end

end A402698.P4186654520841495565

