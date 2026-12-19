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
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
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
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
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
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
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
# A038700: Smallest prime == -1 (mod n).

The programs for A038700, there is no canonical definition to state claims against.
-/

/-! ## A038700.P6779382642946157260

`(1+n)*A053989(n+1)-1`
-/

namespace A038700.P6779382642946157260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A053989 (n + 1) - 1

end

end A038700.P6779382642946157260

/-! ## A038700.P10674555174774932743

`A086508(n+1)+A086507(n+1)-A034694(n+1)`
-/

namespace A038700.P10674555174774932743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086508 (n + 1) + A086507 (n + 1) - A034694 (n + 1)

end

end A038700.P10674555174774932743

/-! ## A038700.P2552987393902203179

`A000040(A219109(1+n))`
-/

namespace A038700.P2552987393902203179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A219109 (1 + n)).toNat

end

end A038700.P2552987393902203179

/-! ## A038700.P10210961449843384291

`A008578(A219109(n+1)+1)`
-/

namespace A038700.P10210961449843384291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A219109 (n + 1) + 1).toNat

end

end A038700.P10210961449843384291

/-! ## A038700.P8130737466310417575

`A182986(A219109(n+1)+1)`
-/

namespace A038700.P8130737466310417575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A219109 (n + 1) + 1).toNat

end

end A038700.P8130737466310417575

/-! ## A038700.P10145333966798200448

`A093868((n+1)*A053989(n+1))`
-/

namespace A038700.P10145333966798200448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093868 ((n + 1 : ℤ) * A053989 (n + 1)).toNat

end

end A038700.P10145333966798200448

/-! ## A038700.P14954408888050201043

`A136623((n+1)*A053989(n+1))`
-/

namespace A038700.P14954408888050201043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136623 ((n + 1 : ℤ) * A053989 (n + 1)).toNat

end

end A038700.P14954408888050201043

/-! ## A038700.P1897014290266999547

`A393607(∑[n+1])`
-/

namespace A038700.P1897014290266999547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393607 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A038700.P1897014290266999547

/-! ## A038700.P14525314988518747691

`A282049(A162657(n+1))`
-/

namespace A038700.P14525314988518747691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282049 (A162657 (n + 1)).toNat

end

end A038700.P14525314988518747691

/-!
# A038701: Prime powers q for which f(g(m(q))) = m(q), where f = A051703, g = A008475 and m = A003418.

The programs for A038701, there is no canonical definition to state claims against.
-/

/-! ## A038701.P4544907640963597259

`∩[A115919(n+1), A325400(n+1)]`
-/

namespace A038701.P4544907640963597259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115919 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325400 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A038701.P4544907640963597259

/-! ## A038701.P15747558803434469651

`lt[A140437(A056056(n+1)), A014963(n+1)]+1`
-/

namespace A038701.P15747558803434469651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140437 (A056056 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A038701.P15747558803434469651

/-! ## A038701.P17047196335951364060

`lt[A145078(2*(n-A004396(n))+1), A014963(n+1)]+1`
-/

namespace A038701.P17047196335951364060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145078 (2 * ((n : ℤ) - A004396 n) + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A038701.P17047196335951364060

/-! ## A038701.P14571633958400647979

`lt[A000217(A317624(2*n)), n]`
-/

namespace A038701.P14571633958400647979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A317624 (2 * n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A038701.P14571633958400647979

/-! ## A038701.P14993838272706537660

`lt[A070803(A379157(n+1)), A275288(n+1)]+1`
-/

namespace A038701.P14993838272706537660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070803 (A379157 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275288 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A038701.P14993838272706537660

/-!
# A038702: a(n) = prime(n)^2 mod prime(n-1).

The programs for A038702, the canonical program `A038702.P16349650016963023649` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038702 has offset 2).

The definition of A038702 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+2)²%A000040(n+1)` (program `A038702.P16349650016963023649`, by `A038702.P16349650016963023649.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A038702.P16349650016963023649

`A000040(n+2)²%A000040(n+1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A038702

/-- `A000040(n+2)²%A000040(n+1)` -/
def P16349650016963023649.Spec : Prop :=
  ∀ n, P16349650016963023649.a n = A038702 (n + 2)

theorem P16349650016963023649.correct : P16349650016963023649.Spec := by
  intro n
  simp only [A038702, Nat.add_sub_cancel]

end A038702

/-! ## A038702.P10090318013240003903

`A069484(1+n)%Δ[A007504(n)]`
-/

namespace A038702.P10090318013240003903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069484 (1 + n)) (f1 (n + 1) - f1 n)

end

end A038702.P10090318013240003903

namespace A038702

/-- `A069484(1+n)%Δ[A007504(n)]` -/
def P10090318013240003903.Spec : Prop :=
  ∀ n, P10090318013240003903.a n = A038702 (n + 2)

end A038702

/-! ## A038702.P1485147991271648377

`A076821(n+1)%Δ[A007504(n)]`
-/

namespace A038702.P1485147991271648377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A076821 (n + 1)) (f1 (n + 1) - f1 n)

end

end A038702.P1485147991271648377

namespace A038702

/-- `A076821(n+1)%Δ[A007504(n)]` -/
def P1485147991271648377.Spec : Prop :=
  ∀ n, P1485147991271648377.a n = A038702 (n + 2)

end A038702

/-! ## A038702.P18295288891106667257

`A069484(n+1)%Δ[A117128(n)]`
-/

namespace A038702.P18295288891106667257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117128 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069484 (n + 1)) (f1 (n + 1) - f1 n)

end

end A038702.P18295288891106667257

namespace A038702

/-- `A069484(n+1)%Δ[A117128(n)]` -/
def P18295288891106667257.Spec : Prop :=
  ∀ n, P18295288891106667257.a n = A038702 (n + 2)

end A038702

/-! ## A038702.P2177541823983281062

`A048852(n+1)%A000040(n+1)`
-/

namespace A038702.P2177541823983281062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048852 (n + 1)) (A000040 (n + 1))

end

end A038702.P2177541823983281062

namespace A038702

/-- `A048852(n+1)%A000040(n+1)` -/
def P2177541823983281062.Spec : Prop :=
  ∀ n, P2177541823983281062.a n = A038702 (n + 2)

end A038702

/-! ## A038702.P6051187609094335067

`A069482(n+1)%A000040(n+1)`
-/

namespace A038702.P6051187609094335067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069482 (n + 1)) (A000040 (n + 1))

end

end A038702.P6051187609094335067

namespace A038702

/-- `A069482(n+1)%A000040(n+1)` -/
def P6051187609094335067.Spec : Prop :=
  ∀ n, P6051187609094335067.a n = A038702 (n + 2)

end A038702

/-! ## A038702.P1424677205040354438

`A261465(n+1)%A000040(n+1)`
-/

namespace A038702.P1424677205040354438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A261465 (n + 1)) (A000040 (n + 1))

end

end A038702.P1424677205040354438

namespace A038702

/-- `A261465(n+1)%A000040(n+1)` -/
def P1424677205040354438.Spec : Prop :=
  ∀ n, P1424677205040354438.a n = A038702 (n + 2)

end A038702

/-! ## A038702.P12180695122373631127

`A349660(n+1)%A000040(n+1)`
-/

namespace A038702.P12180695122373631127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A349660 (n + 1)) (A000040 (n + 1))

end

end A038702.P12180695122373631127

namespace A038702

/-- `A349660(n+1)%A000040(n+1)` -/
def P12180695122373631127.Spec : Prop :=
  ∀ n, P12180695122373631127.a n = A038702 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12180695122373631127.correct : P12180695122373631127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038702] [A038702.P12180695122373631127.a, A038702.P16349650016963023649.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A349660, A349660.P9981326327431548497.a, A001248, A001248.P16278241061688229202.a]

end A038702

/-! ## A038702.P16948814277694507501

`A001223(n+1)²%Δ[A007504(n)]`
-/

namespace A038702.P16948814277694507501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001223 (n + 1) ^ 2) (f1 (n + 1) - f1 n)

end

end A038702.P16948814277694507501

namespace A038702

/-- `A001223(n+1)²%Δ[A007504(n)]` -/
def P16948814277694507501.Spec : Prop :=
  ∀ n, P16948814277694507501.a n = A038702 (n + 2)

end A038702

/-! ## A038702.P13525084578890847750

`A001248(n+2)%Δ[A007504(n)]`
-/

namespace A038702.P13525084578890847750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001248 (n + 2)) (f1 (n + 1) - f1 n)

end

end A038702.P13525084578890847750

namespace A038702

/-- `A001248(n+2)%Δ[A007504(n)]` -/
def P13525084578890847750.Spec : Prop :=
  ∀ n, P13525084578890847750.a n = A038702 (n + 2)

end A038702

/-! ## A038702.P15450438363961972524

`A000040(n+2)²%p?[A352844(n)]`
-/

namespace A038702.P15450438363961972524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352844 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 2) ^ 2) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A038702.P15450438363961972524

namespace A038702

/-- `A000040(n+2)²%p?[A352844(n)]` -/
def P15450438363961972524.Spec : Prop :=
  ∀ n, P15450438363961972524.a n = A038702 (n + 2)

end A038702

/-!
# A038703: Primes p such that p^2 mod q is odd, where q is the previous prime.

The programs for A038703, there is no canonical definition to state claims against.
-/

/-! ## A038703.P10183012284994514873

`A066168(∑[n²]+1)`
-/

namespace A038703.P10183012284994514873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066168 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A038703.P10183012284994514873

/-!
# A038705: Position of the incrementally largest term in continued fraction for Champernowne constant (A030167).

The programs for A038705, there is no canonical definition to state claims against.
-/

/-! ## A038705.P10953490299613927693

`A143533(n+1)+1`
-/

namespace A038705.P10953490299613927693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143533 (n + 1) + 1

end

end A038705.P10953490299613927693

/-! ## A038705.P12706672355698817921

`A353833(∑[∑[A048993(3*n)]])`
-/

namespace A038705.P12706672355698817921
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 (3 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353833 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A038705.P12706672355698817921

/-! ## A038705.P13390538579710049111

`record[A006530(A129154(floor(n²/2)))]`
-/

namespace A038705.P13390538579710049111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A129154 ⌊(n ^ 2 : ℚ) / 2⌋.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038705.P13390538579710049111

/-!
# A038707: a(n) = floor(n*(n+1/2)/2).

The programs for A038707, the canonical program `A038707.P10340700461919097071` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038707 has offset 0).

The definition of A038707 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n+1/2)/2)` (program `A038707.P10340700461919097071`, by `A038707.P10340700461919097071.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A038707.P10340700461919097071

`floor(n*(n+1/2)/2)`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038707

/-- `floor(n*(n+1/2)/2)` -/
def P10340700461919097071.Spec : Prop :=
  ∀ n, P10340700461919097071.a n = A038707 n

theorem P10340700461919097071.correct : P10340700461919097071.Spec := by
  intro n
  simp only [A038707]

end A038707

/-! ## A038707.P16119984142462740867

`ogf((2x^2+x^3+x^4)/(1-2x+x^2-x^4+2x^5-x^6))`
-/

namespace A038707.P16119984142462740867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 1, 1] [1, -2, 1, 0, -1, 2, -1] n

end

end A038707.P16119984142462740867

namespace A038707

/-- `ogf((2x^2+x^3+x^4)/(1-2x+x^2-x^4+2x^5-x^6))` -/
def P16119984142462740867.Spec : Prop :=
  ∀ n, P16119984142462740867.a n = A038707 n

end A038707

/-! ## A038707.P2759216188246757571

`2*a(n-1)-a(n-2)+a(n-4)-2*a(n-5)+a(n-6)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=5, a(4)=9, a(5)=13`
-/

namespace A038707.P2759216188246757571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2, 5, 9, 13] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 4) - 2 * a (n - 5) + a (n - 6)

end

end A038707.P2759216188246757571

namespace A038707

/-- `2*a(n-1)-a(n-2)+a(n-4)-2*a(n-5)+a(n-6)` -/
def P2759216188246757571.Spec : Prop :=
  ∀ n, P2759216188246757571.a n = A038707 n

end A038707

/-! ## A038707.P13227876679530627947

`floor(C(Δ[n²], 2)/4)`
-/

namespace A038707.P13227876679530627947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat 2 : ℚ) / 4⌋

end

end A038707.P13227876679530627947

namespace A038707

/-- `floor(C(Δ[n²], 2)/4)` -/
def P13227876679530627947.Spec : Prop :=
  ∀ n, P13227876679530627947.a n = A038707 n

end A038707

/-! ## A038707.P21580421448299854

`floor(∑[comp[or(2, n)]]/2)`
-/

namespace A038707.P21580421448299854
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2⌋

end

end A038707.P21580421448299854

namespace A038707

/-- `floor(∑[comp[or(2, n)]]/2)` -/
def P21580421448299854.Spec : Prop :=
  ∀ n, P21580421448299854.a n = A038707 n

end A038707

/-! ## A038707.P10884407941190734295

`floor(lcm(n, Δ[n²])/4)`
-/

namespace A038707.P10884407941190734295
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.lcm (n : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℚ) / 4⌋

end

end A038707.P10884407941190734295

namespace A038707

/-- `floor(lcm(n, Δ[n²])/4)` -/
def P10884407941190734295.Spec : Prop :=
  ∀ n, P10884407941190734295.a n = A038707 n

end A038707

/-! ## A038707.P6939831725258198794

`∑[n-∑[∑[n]]%2]`
-/

namespace A038707.P6939831725258198794
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (((∑ j ∈ Finset.range (n + 1), f2 j) % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038707.P6939831725258198794

namespace A038707

/-- `∑[n-∑[∑[n]]%2]` -/
def P6939831725258198794.Spec : Prop :=
  ∀ n, P6939831725258198794.a n = A038707 n

end A038707

/-! ## A038707.P3594865974800474835

`∑[n-and(1, ∑[∑[n]])]`
-/

namespace A038707.P3594865974800474835
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.land 1 (∑ j ∈ Finset.range (n + 1), f2 j) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038707.P3594865974800474835

namespace A038707

/-- `∑[n-and(1, ∑[∑[n]])]` -/
def P3594865974800474835.Spec : Prop :=
  ∀ n, P3594865974800474835.a n = A038707 n

end A038707

/-! ## A038707.P189514055765040760

`∑[xor(n, and(1, ∑[∑[n]]))]`
-/

namespace A038707.P189514055765040760
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (Nat.land 1 (∑ j ∈ Finset.range (n + 1), f2 j))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038707.P189514055765040760

namespace A038707

/-- `∑[xor(n, and(1, ∑[∑[n]]))]` -/
def P189514055765040760.Spec : Prop :=
  ∀ n, (P189514055765040760.a n : ℤ) = A038707 n

end A038707

/-! ## A038707.P1177238111729654393

`∑[and(n, fp[∑[and(2, n)]])]`
-/

namespace A038707.P1177238111729654393
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (SequenceMachineLib.nth (fun j => n < f2 j) 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038707.P1177238111729654393

namespace A038707

/-- `∑[and(n, fp[∑[and(2, n)]])]` -/
def P1177238111729654393.Spec : Prop :=
  ∀ n, (P1177238111729654393.a n : ℤ) = A038707 n

end A038707

/-! ## A038707.P12232002313243302326

`C(n+1, 2)-ceil(n/4)`
-/

namespace A038707.P12232002313243302326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) 2 : ℤ) - ⌈(n : ℚ) / 4⌉

end

end A038707.P12232002313243302326

namespace A038707

/-- `C(n+1, 2)-ceil(n/4)` -/
def P12232002313243302326.Spec : Prop :=
  ∀ n, P12232002313243302326.a n = A038707 n

end A038707

/-! ## A038707.P100249841838527360

`∑[gcd(2, ∑[∑[n]])-2+n]`
-/

namespace A038707.P100249841838527360
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 (∑ j ∈ Finset.range (n + 1), f2 j) : ℤ) - 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038707.P100249841838527360

namespace A038707

/-- `∑[gcd(2, ∑[∑[n]])-2+n]` -/
def P100249841838527360.Spec : Prop :=
  ∀ n, P100249841838527360.a n = A038707 n

end A038707

/-! ## A038707.P8758820365065954376

`∑[a(n-4)+4]` with `a(0)=0, a(1)=0, a(2)=2, a(3)=3`
-/

namespace A038707.P8758820365065954376
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2, 3] fun n f1 =>
  f1 (n - 4) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038707.P8758820365065954376

namespace A038707

/-- `∑[a(n-4)+4]` -/
def P8758820365065954376.Spec : Prop :=
  ∀ n, (P8758820365065954376.a n : ℤ) = A038707 n

end A038707

/-! ## A038707.P800856483595051514

`∑[∑[floor(a(n-4))]]` with `a(0)=0, a(1)=0, a(2)=2, a(3)=1, a(4)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A038707.P800856483595051514
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2, 1, 1] fun n f2 =>
  f2 (n - 4)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038707.P800856483595051514

namespace A038707

/-- `∑[∑[floor(a(n-4))]]` -/
def P800856483595051514.Spec : Prop :=
  ∀ n, (P800856483595051514.a n : ℤ) = A038707 n

end A038707

/-! ## A038707.P13405110385598333841

`and(-4, C(2*n+1, 2))/4`
-/

namespace A038707.P13405110385598333841
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (-4) (Nat.choose (2 * n + 1) 2 : ℤ) : ℚ) / 4

end

end A038707.P13405110385598333841

namespace A038707

/-- `and(-4, C(2*n+1, 2))/4` -/
def P13405110385598333841.Spec : Prop :=
  ∀ n, P13405110385598333841.a n = (A038707 n : ℚ)

end A038707

/-! ## A038707.P5031060527004393100

`and(n*(2*n+1), -4)/4`
-/

namespace A038707.P5031060527004393100
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (n * (2 * n + 1) : ℤ) (-4) : ℚ) / 4

end

end A038707.P5031060527004393100

namespace A038707

/-- `and(n*(2*n+1), -4)/4` -/
def P5031060527004393100.Spec : Prop :=
  ∀ n, P5031060527004393100.a n = (A038707 n : ℚ)

end A038707

/-! ## A038707.P1759913076299395861

`round((C(2*n+1, 2)-ϕ)/4)`
-/

namespace A038707.P1759913076299395861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((Nat.choose (2 * n + 1) 2 : ℝ) - Real.goldenRatio) / 4)

end

end A038707.P1759913076299395861

namespace A038707

/-- `round((C(2*n+1, 2)-ϕ)/4)` -/
def P1759913076299395861.Spec : Prop :=
  ∀ n, P1759913076299395861.a n = A038707 n

end A038707

/-! ## A038707.P14036363285983567801

`∑[n]-∑[a(n-4)²]` with `a(0)=0, a(1)=1, a(2)=0, a(3)=0`
-/

namespace A038707.P14036363285983567801
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0, 0] fun n f2 =>
  f2 (n - 4) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A038707.P14036363285983567801

namespace A038707

/-- `∑[n]-∑[a(n-4)²]` -/
def P14036363285983567801.Spec : Prop :=
  ∀ n, P14036363285983567801.a n = A038707 n

end A038707

/-! ## A038707.P9143559459225965680

`floor((2*n²-a(n-1))/3)` with `a(0)=0`
-/

namespace A038707.P9143559459225965680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊((2 * n ^ 2 : ℤ) - a (n - 1) : ℚ) / 3⌋

end

end A038707.P9143559459225965680

namespace A038707

/-- `floor((2*n²-a(n-1))/3)` -/
def P9143559459225965680.Spec : Prop :=
  ∀ n, P9143559459225965680.a n = A038707 n

end A038707

/-! ## A038707.P9119941175843232904

`ceil(record[(2*n+1)*(n-2)/4])`
-/

namespace A038707.P9119941175843232904
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) * (((n : ℤ) - 2 : ℚ) / 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌉

end

end A038707.P9119941175843232904

namespace A038707

/-- `ceil(record[(2*n+1)*(n-2)/4])` -/
def P9119941175843232904.Spec : Prop :=
  ∀ n, P9119941175843232904.a n = A038707 n

end A038707

/-!
# A038708: Primes of the form (k-th primorial) + (k+1)-st prime.

The programs for A038708, there is no canonical definition to state claims against.
-/

/-! ## A038708.P1863684642213752072

`record[A065315(n+1)]`
-/

namespace A038708.P1863684642213752072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065315 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038708.P1863684642213752072

/-! ## A038708.P5199053606436669513

`A035345(A035346(n+1))`
-/

namespace A038708.P5199053606436669513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035345 (A035346 (n + 1)).toNat

end

end A038708.P5199053606436669513

/-!
# A038709: a(n) = floor(n*(n+1/2)/4).

The programs for A038709, the canonical program `A038709.P8875377009990259508` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038709 has offset 0).

The definition of A038709 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n+1/2)/4)` (program `A038709.P8875377009990259508`, by `A038709.P8875377009990259508.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A038709.P8875377009990259508

`floor(n*(n+1/2)/4)`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038709

/-- `floor(n*(n+1/2)/4)` -/
def P8875377009990259508.Spec : Prop :=
  ∀ n, P8875377009990259508.a n = A038709 n

theorem P8875377009990259508.correct : P8875377009990259508.Spec := by
  intro n
  simp only [A038709]

end A038709

/-! ## A038709.P11272167360860088486

`ogf((x^2+x^4+x^6+x^7)/(1-2x+x^2-x^8+2x^9-x^10))`
-/

namespace A038709.P11272167360860088486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 0, 1, 0, 1, 1] [1, -2, 1, 0, 0, 0, 0, 0, -1, 2, -1] n

end

end A038709.P11272167360860088486

namespace A038709

/-- `ogf((x^2+x^4+x^6+x^7)/(1-2x+x^2-x^8+2x^9-x^10))` -/
def P11272167360860088486.Spec : Prop :=
  ∀ n, P11272167360860088486.a n = A038709 n

end A038709

/-! ## A038709.P15695686733134251212

`2*a(n-1)-a(n-2)+a(n-8)-2*a(n-9)+a(n-10)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=2, a(4)=4, a(5)=6, a(6)=9, a(7)=13, a(8)=17, a(9)=21`
-/

namespace A038709.P15695686733134251212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1, 2, 4, 6, 9, 13, 17, 21] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 8) - 2 * a (n - 9) + a (n - 10)

end

end A038709.P15695686733134251212

namespace A038709

/-- `2*a(n-1)-a(n-2)+a(n-8)-2*a(n-9)+a(n-10)` -/
def P15695686733134251212.Spec : Prop :=
  ∀ n, P15695686733134251212.a n = A038709 n

end A038709

/-! ## A038709.P2528736341766119381

`floor(C(Δ[n²], 2)/8)`
-/

namespace A038709.P2528736341766119381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat 2 : ℚ) / 8⌋

end

end A038709.P2528736341766119381

namespace A038709

/-- `floor(C(Δ[n²], 2)/8)` -/
def P2528736341766119381.Spec : Prop :=
  ∀ n, P2528736341766119381.a n = A038709 n

end A038709

/-! ## A038709.P15852278312272704476

`∑[ceil(∑[and(6, n)/6])]`
-/

namespace A038709.P15852278312272704476
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.land 6 n : ℚ) / 6

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f2 j⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038709.P15852278312272704476

namespace A038709

/-- `∑[ceil(∑[and(6, n)/6])]` -/
def P15852278312272704476.Spec : Prop :=
  ∀ n, P15852278312272704476.a n = A038709 n

end A038709

/-! ## A038709.P16909417843193420177

`floor(∑[a(n-2)+4]/4)` with `a(0)=0, a(1)=1`
-/

namespace A038709.P16909417843193420177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 2) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 4⌋

end

end A038709.P16909417843193420177

namespace A038709

/-- `floor(∑[a(n-2)+4]/4)` -/
def P16909417843193420177.Spec : Prop :=
  ∀ n, P16909417843193420177.a n = A038709 n

end A038709

/-! ## A038709.P2800087940640884496

`floor(∑[∑[4-a(n-1)]]/4)` with `a(0)=0, a(1)=1`
-/

namespace A038709.P2800087940640884496
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  4 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4⌋

end

end A038709.P2800087940640884496

namespace A038709

/-- `floor(∑[∑[4-a(n-1)]]/4)` -/
def P2800087940640884496.Spec : Prop :=
  ∀ n, P2800087940640884496.a n = A038709 n

end A038709

/-! ## A038709.P5284824416189215744

`ceil(A082645(n)/2)`
-/

namespace A038709.P5284824416189215744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A082645 n : ℚ) / 2⌉

end

end A038709.P5284824416189215744

namespace A038709

/-- `ceil(A082645(n)/2)` -/
def P5284824416189215744.Spec : Prop :=
  ∀ n, P5284824416189215744.a n = A038709 n

end A038709

/-! ## A038709.P4679088404471201513

`ceil(A100041(n)/8)`
-/

namespace A038709.P4679088404471201513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A100041 n : ℚ) / 8⌉

end

end A038709.P4679088404471201513

namespace A038709

/-- `ceil(A100041(n)/8)` -/
def P4679088404471201513.Spec : Prop :=
  ∀ n, P4679088404471201513.a n = A038709 n

end A038709

/-! ## A038709.P12472426163875781794

`∑[fp[A047510(n+1)]]`
-/

namespace A038709.P12472426163875781794
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047510 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038709.P12472426163875781794

namespace A038709

/-- `∑[fp[A047510(n+1)]]` -/
def P12472426163875781794.Spec : Prop :=
  ∀ n, (P12472426163875781794.a n : ℤ) = A038709 n

end A038709

/-! ## A038709.P12054650535846512708

`∑[A004526(n)+char[or(7, n)]]`
-/

namespace A038709.P12054650535846512708
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 7 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n + ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038709.P12054650535846512708

namespace A038709

/-- `∑[A004526(n)+char[or(7, n)]]` -/
def P12054650535846512708.Spec : Prop :=
  ∀ n, P12054650535846512708.a n = A038709 n

end A038709

/-! ## A038709.P2230694423755518339

`A002620(n)+∑[char[A004771(n)]]`
-/

namespace A038709.P2230694423755518339
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004771 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A038709.P2230694423755518339

namespace A038709

/-- `A002620(n)+∑[char[A004771(n)]]` -/
def P2230694423755518339.Spec : Prop :=
  ∀ n, P2230694423755518339.a n = A038709 n

end A038709

/-! ## A038709.P10979081043185779697

`A002620(n)+A002265(A004524(n)+1)`
-/

namespace A038709.P10979081043185779697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 n + A002265 (A004524 n + 1).toNat

end

end A038709.P10979081043185779697

namespace A038709

/-- `A002620(n)+A002265(A004524(n)+1)` -/
def P10979081043185779697.Spec : Prop :=
  ∀ n, P10979081043185779697.a n = A038709 n

end A038709

/-! ## A038709.P5444192021556222463

`A002620(n)+Δ[A118729(n)]`
-/

namespace A038709.P5444192021556222463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118729 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 n + (f1 (n + 1) - f1 n)

end

end A038709.P5444192021556222463

namespace A038709

/-- `A002620(n)+Δ[A118729(n)]` -/
def P5444192021556222463.Spec : Prop :=
  ∀ n, P5444192021556222463.a n = A038709 n

end A038709

/-! ## A038709.P7432105217987395399

`A002620(n)+A002265(A004524(n+1))`
-/

namespace A038709.P7432105217987395399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 n + A002265 (A004524 (n + 1)).toNat

end

end A038709.P7432105217987395399

namespace A038709

/-- `A002620(n)+A002265(A004524(n+1))` -/
def P7432105217987395399.Spec : Prop :=
  ∀ n, P7432105217987395399.a n = A038709 n

end A038709

/-! ## A038709.P9899377604399149445

`A004526(A002265(n+1))+A002620(n)`
-/

namespace A038709.P9899377604399149445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A002265 (n + 1)).toNat + A002620 n

end

end A038709.P9899377604399149445

namespace A038709

/-- `A004526(A002265(n+1))+A002620(n)` -/
def P9899377604399149445.Spec : Prop :=
  ∀ n, P9899377604399149445.a n = A038709 n

end A038709

/-! ## A038709.P14021247546039924599

`A118729(n+1)+A002620(n)-A118729(n)`
-/

namespace A038709.P14021247546039924599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118729 (n + 1) + (A002620 n - A118729 n)

end

end A038709.P14021247546039924599

namespace A038709

/-- `A118729(n+1)+A002620(n)-A118729(n)` -/
def P14021247546039924599.Spec : Prop :=
  ∀ n, P14021247546039924599.a n = A038709 n

end A038709

/-! ## A038709.P18049799108616508007

`A132292(n+2)+A004526(n+1)*A004526(n)`
-/

namespace A038709.P18049799108616508007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132292 (n + 2) + A004526 (n + 1) * A004526 n

end

end A038709.P18049799108616508007

namespace A038709

/-- `A132292(n+2)+A004526(n+1)*A004526(n)` -/
def P18049799108616508007.Spec : Prop :=
  ∀ n, P18049799108616508007.a n = A038709 n

end A038709

/-! ## A038709.P2795881975267832951

`∑[A057354(A245231(n+1))]`
-/

namespace A038709.P2795881975267832951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057354 (A245231 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038709.P2795881975267832951

namespace A038709

/-- `∑[A057354(A245231(n+1))]` -/
def P2795881975267832951.Spec : Prop :=
  ∀ n, P2795881975267832951.a n = A038709 n

end A038709

/-! ## A038709.P17924580517215312147

`A011869(Δ[n²])`
-/

namespace A038709.P17924580517215312147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011869 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A038709.P17924580517215312147

namespace A038709

/-- `A011869(Δ[n²])` -/
def P17924580517215312147.Spec : Prop :=
  ∀ n, P17924580517215312147.a n = A038709 n

end A038709

/-!
# A038710: a(n) is the smallest prime > product of the first n primes (A002110(n)).

The programs for A038710, there is no canonical definition to state claims against.
-/

/-! ## A038710.P12369865593290820054

`A002110(n)+A038711(n)`
-/

namespace A038710.P12369865593290820054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n + A038711 n

end

end A038710.P12369865593290820054

/-! ## A038710.P3027189602552485866

`A038711(n)+∏[lt[∏{d}[n, #], n+1]]`
-/

namespace A038710.P3027189602552485866
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f3 n), d

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f4 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038711 n + ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A038710.P3027189602552485866

/-! ## A038710.P10634587854648053830

`A096334(∑[n])+A038711(n)`
-/

namespace A038710.P10634587854648053830
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096334 (∑ j ∈ Finset.range (n + 1), f1 j) + A038711 n

end

end A038710.P10634587854648053830

/-! ## A038710.P12785334416619217722

`A121281(∑[n])+A038711(n)`
-/

namespace A038710.P12785334416619217722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121281 (∑ j ∈ Finset.range (n + 1), f1 j) + A038711 n

end

end A038710.P12785334416619217722

/-! ## A038710.P3925812809548708699

`A038711(n)+record[A121281(n)]`
-/

namespace A038710.P3925812809548708699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121281 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038711 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038710.P3925812809548708699

/-! ## A038710.P15819216633090588145

`A006862(n)+A038711(n)-1`
-/

namespace A038710.P15819216633090588145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006862 n + (A038711 n - 1)

end

end A038710.P15819216633090588145

/-! ## A038710.P7157408224831582405

`A038711(n)+∏[A008578(n+1)]`
-/

namespace A038710.P7157408224831582405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038711 n + ∏ j ∈ Finset.range (n + 1), f1 j

end

end A038710.P7157408224831582405

/-! ## A038710.P13210379254344957133

`A038711(n)+∏[A015919(n+1)]`
-/

namespace A038710.P13210379254344957133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015919 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038711 n + ∏ j ∈ Finset.range (n + 1), f1 j

end

end A038710.P13210379254344957133

/-! ## A038710.P3059139089471453725

`A038711(n)+∏[A064555(n+1)]`
-/

namespace A038710.P3059139089471453725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064555 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038711 n + ∏ j ∈ Finset.range (n + 1), f1 j

end

end A038710.P3059139089471453725

/-! ## A038710.P11454118136780616029

`A038711(n)+record[A181811(n+1)]`
-/

namespace A038710.P11454118136780616029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181811 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038711 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038710.P11454118136780616029

/-!
# A038711: a(n) is the smallest m such that A002110(n) + m is prime.

The programs for A038711, there is no canonical definition to state claims against.
-/

/-! ## A038711.P17163406062392997773

`A038710(n)-A002110(n)`
-/

namespace A038711.P17163406062392997773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038710 n - A002110 n

end

end A038711.P17163406062392997773

/-! ## A038711.P17629900953118298438

`A038710(n)-A096334(∑[n])`
-/

namespace A038711.P17629900953118298438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038710 n - A096334 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A038711.P17629900953118298438

/-! ## A038711.P5935568954660188704

`A038710(n)-A121281(∑[n])`
-/

namespace A038711.P5935568954660188704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038710 n - A121281 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A038711.P5935568954660188704

/-! ## A038711.P12592849901926260269

`A038710(n)+1-A006862(n)`
-/

namespace A038711.P12592849901926260269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038710 n + (1 - A006862 n)

end

end A038711.P12592849901926260269

/-! ## A038711.P3612536141373960632

`A038710(n)-∏[A008578(n+1)]`
-/

namespace A038711.P3612536141373960632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038710 n - ∏ j ∈ Finset.range (n + 1), f1 j

end

end A038711.P3612536141373960632

/-! ## A038711.P1645294148941824702

`A038710(n)-∏[A015919(n+1)]`
-/

namespace A038711.P1645294148941824702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015919 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038710 n - ∏ j ∈ Finset.range (n + 1), f1 j

end

end A038711.P1645294148941824702

/-! ## A038711.P12501909099386030570

`A038710(n)-∏[A064555(n+1)]`
-/

namespace A038711.P12501909099386030570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064555 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038710 n - ∏ j ∈ Finset.range (n + 1), f1 j

end

end A038711.P12501909099386030570

/-! ## A038711.P7770322521157856774

`A038710(n)-∏[record[A006530(n+1)]]`
-/

namespace A038711.P7770322521157856774
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038710 n - ∏ j ∈ Finset.range (n + 1), f1 j

end

end A038711.P7770322521157856774

/-! ## A038711.P11159029786359315588

`A038710(n)-∏[record[A020639(n+1)]]`
-/

namespace A038711.P11159029786359315588
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038710 n - ∏ j ∈ Finset.range (n + 1), f1 j

end

end A038711.P11159029786359315588

/-! ## A038711.P6250523978909763445

`A038710(n)-∏[lt[A001222(n+1), 2]+1]`
-/

namespace A038711.P6250523978909763445
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038710 n - ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A038711.P6250523978909763445

/-!
# A038712: Let k be the exponent of highest power of 2 dividing n (A007814); a(n) = 2^(k+1)-1.

The programs for A038712, the canonical program `A038712.P3404197303190209645` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038712 has offset 1).

The definition of A038712 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038712.P3404197303190209645

`xor(n+1, n)`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038712

/-- `xor(n+1, n)` -/
def P3404197303190209645.Spec : Prop :=
  ∀ n, (P3404197303190209645.a n : ℤ) = A038712 (n + 1)

theorem P3404197303190209645.correct : P3404197303190209645.Spec := by
  intro n
  simp only [A038712, Nat.add_sub_cancel]

end A038712

/-! ## A038712.P17880507332433460825

`2*A006519(n+1)-1`
-/

namespace A038712.P17880507332433460825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006519 (n + 1) - 1

end

end A038712.P17880507332433460825

namespace A038712

/-- `2*A006519(n+1)-1` -/
def P17880507332433460825.Spec : Prop :=
  ∀ n, P17880507332433460825.a n = A038712 (n + 1)

end A038712

/-! ## A038712.P17438212344799972426

`2^A001511(n+1)-1`
-/

namespace A038712.P17438212344799972426
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001511 (n + 1) : ℤ) - 1

end

end A038712.P17438212344799972426

namespace A038712

/-- `2^A001511(n+1)-1` -/
def P17438212344799972426.Spec : Prop :=
  ∀ n, P17438212344799972426.a n = (A038712 (n + 1) : ℚ)

end A038712

/-! ## A038712.P16432039536795339526

`2^(A007814(n+1)+1)-1`
-/

namespace A038712.P16432039536795339526
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A007814 (n + 1) + 1 : ℤ) - 1

end

end A038712.P16432039536795339526

namespace A038712

/-- `2^(A007814(n+1)+1)-1` -/
def P16432039536795339526.Spec : Prop :=
  ∀ n, P16432039536795339526.a n = (A038712 (n + 1) : ℚ)

end A038712

/-! ## A038712.P12706271976954998021

`A000225(A001511(n+1))`
-/

namespace A038712.P12706271976954998021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (A001511 (n + 1)).toNat

end

end A038712.P12706271976954998021

namespace A038712

/-- `A000225(A001511(n+1))` -/
def P12706271976954998021.Spec : Prop :=
  ∀ n, P12706271976954998021.a n = A038712 (n + 1)

end A038712

/-! ## A038712.P4355687321946947743

`A000203(n+1)/A000593(n+1)`
-/

namespace A038712.P4355687321946947743
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A000593 (n + 1) : ℚ)

end

end A038712.P4355687321946947743

namespace A038712

/-- `A000203(n+1)/A000593(n+1)` -/
def P4355687321946947743.Spec : Prop :=
  ∀ n, P4355687321946947743.a n = (A038712 (n + 1) : ℚ)

end A038712

/-! ## A038712.P4473437085269927866

`2^(1+A183063(n+1)/A001227(n+1))-1`
-/

namespace A038712.P4473437085269927866
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (1 + (A183063 (n + 1) : ℚ) / (A001227 (n + 1) : ℚ) : ℝ) - 1

end

end A038712.P4473437085269927866

namespace A038712

/-- `2^(1+A183063(n+1)/A001227(n+1))-1` -/
def P4473437085269927866.Spec : Prop :=
  ∀ n, P4473437085269927866.a n = (A038712 (n + 1) : ℝ)

end A038712

/-! ## A038712.P9151068694732223088

`A000203(n+1)/(A000203(2*(n+1))-2*A000203(n+1))`
-/

namespace A038712.P9151068694732223088
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A000203 (2 * (n + 1)) - 2 * A000203 (n + 1) : ℚ)

end

end A038712.P9151068694732223088

namespace A038712

/-- `A000203(n+1)/(A000203(2*(n+1))-2*A000203(n+1))` -/
def P9151068694732223088.Spec : Prop :=
  ∀ n, P9151068694732223088.a n = (A038712 (n + 1) : ℚ)

end A038712

/-! ## A038712.P15529484757654627324

`A086799(2*(n+1))-2*(n+1)`
-/

namespace A038712.P15529484757654627324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086799 (2 * (n + 1)) - (2 * (n + 1) : ℤ)

end

end A038712.P15529484757654627324

namespace A038712

/-- `A086799(2*(n+1))-2*(n+1)` -/
def P15529484757654627324.Spec : Prop :=
  ∀ n, P15529484757654627324.a n = A038712 (n + 1)

end A038712

/-! ## A038712.P365466604233349174

`abs(xor(n, -xor(n, -1)))`
-/

namespace A038712.P365466604233349174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-Int.xor (n : ℤ) (-1))|

end

end A038712.P365466604233349174

namespace A038712

/-- `abs(xor(n, -xor(n, -1)))` -/
def P365466604233349174.Spec : Prop :=
  ∀ n, P365466604233349174.a n = A038712 (n + 1)

end A038712

/-! ## A038712.P6819376601395939758

`ceil(ratio[xor(n, abs(1-n))])`
-/

namespace A038712.P6819376601395939758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) |1 - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌉

end

end A038712.P6819376601395939758

namespace A038712

/-- `ceil(ratio[xor(n, abs(1-n))])` -/
def P6819376601395939758.Spec : Prop :=
  ∀ n, P6819376601395939758.a n = A038712 (n + 1)

end A038712

/-! ## A038712.P3261717678878892933

`∏[abs(ratio[xor(n, n-1)])]`
-/

namespace A038712.P3261717678878892933
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ((n : ℤ) - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(f2 (n + 1) : ℚ) / (f2 n : ℚ)|

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A038712.P3261717678878892933

namespace A038712

/-- `∏[abs(ratio[xor(n, n-1)])]` -/
def P3261717678878892933.Spec : Prop :=
  ∀ n, P3261717678878892933.a n = (A038712 (n + 1) : ℚ)

end A038712

/-! ## A038712.P9532389082139537386

`∑{d}[2^val(n+1, 2), #]`
-/

namespace A038712.P9532389082139537386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A038712.P9532389082139537386

namespace A038712

/-- `∑{d}[2^val(n+1, 2), #]` -/
def P9532389082139537386.Spec : Prop :=
  ∀ n, (P9532389082139537386.a n : ℤ) = A038712 (n + 1)

end A038712

/-! ## A038712.P13993177617467097500

`filter[xor(n, n-1), #%2]`
-/

namespace A038712.P13993177617467097500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 2 = 1) n)

end

end A038712.P13993177617467097500

namespace A038712

/-- `filter[xor(n, n-1), #%2]` -/
def P13993177617467097500.Spec : Prop :=
  ∀ n, P13993177617467097500.a n = A038712 (n + 1)

end A038712

/-! ## A038712.P13499034047714271674

`or(1, xor(n, -xor(n, -1)))`
-/

namespace A038712.P13499034047714271674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (Int.xor (n : ℤ) (-Int.xor (n : ℤ) (-1)))

end

end A038712.P13499034047714271674

namespace A038712

/-- `or(1, xor(n, -xor(n, -1)))` -/
def P13499034047714271674.Spec : Prop :=
  ∀ n, P13499034047714271674.a n = A038712 (n + 1)

end A038712

/-! ## A038712.P12693138376735444930

`∑{d}[or(n, n+1)-n, #]`
-/

namespace A038712.P12693138376735444930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor n (n + 1) : ℤ) - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A038712.P12693138376735444930

namespace A038712

/-- `∑{d}[or(n, n+1)-n, #]` -/
def P12693138376735444930.Spec : Prop :=
  ∀ n, (P12693138376735444930.a n : ℤ) = A038712 (n + 1)

end A038712

/-! ## A038712.P3580369018435155772

`2*and(n, -(n+2))+1`
-/

namespace A038712.P3580369018435155772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.land (n : ℤ) (-(n + 2 : ℤ)) + 1

end

end A038712.P3580369018435155772

namespace A038712

/-- `2*and(n, -(n+2))+1` -/
def P3580369018435155772.Spec : Prop :=
  ∀ n, P3580369018435155772.a n = A038712 (n + 1)

end A038712

/-! ## A038712.P6946444461737177481

`lcm(2, and(n, -(n+2)))+1`
-/

namespace A038712.P6946444461737177481
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (Int.land (n : ℤ) (-(n + 2 : ℤ))) + 1

end

end A038712.P6946444461737177481

namespace A038712

/-- `lcm(2, and(n, -(n+2)))+1` -/
def P6946444461737177481.Spec : Prop :=
  ∀ n, (P6946444461737177481.a n : ℤ) = A038712 (n + 1)

end A038712

/-! ## A038712.P5920135358619902437

`abs(xor(n, 1-(n-2*n)))`
-/

namespace A038712.P5920135358619902437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (1 - ((n : ℤ) - (2 * n : ℤ)))|

end

end A038712.P5920135358619902437

namespace A038712

/-- `abs(xor(n, 1-(n-2*n)))` -/
def P5920135358619902437.Spec : Prop :=
  ∀ n, P5920135358619902437.a n = A038712 (n + 1)

end A038712

/-! ## A038712.P15555466176844192530

`∑{d}[and(n+1, -(n+1)), #]`
-/

namespace A038712.P15555466176844192530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (-(n + 1 : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A038712.P15555466176844192530

namespace A038712

/-- `∑{d}[and(n+1, -(n+1)), #]` -/
def P15555466176844192530.Spec : Prop :=
  ∀ n, (P15555466176844192530.a n : ℤ) = A038712 (n + 1)

end A038712

/-!
# A038713: a(n) = n XOR (n-1), i.e., nim-sum of sequential pairs, written in binary.

The programs for A038713, the canonical program `A038713.P2410717636388933865` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038713 has offset 1).

The definition of A038713 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038713.P2410717636388933865

`(10^(val(n+1, 2)+1)-1)/9`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038713

/-- `(10^(val(n+1, 2)+1)-1)/9` -/
def P2410717636388933865.Spec : Prop :=
  ∀ n, P2410717636388933865.a n = (A038713 (n + 1) : ℚ)

end A038713

/-! ## A038713.P10094084862516100098

`∑{#}[val(1+n, 2), 10^#]`
-/

namespace A038713.P10094084862516100098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 + n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 10 ^ k

end

end A038713.P10094084862516100098

namespace A038713

/-- `∑{#}[val(1+n, 2), 10^#]` -/
def P10094084862516100098.Spec : Prop :=
  ∀ n, (P10094084862516100098.a n : ℤ) = A038713 (n + 1)

end A038713

/-! ## A038713.P9324508244216404993

`(10^and(1, n)*a(floor(n/2))+1)^and(1, n)` with `a(0)=1`
-/

namespace A038713.P9324508244216404993
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (10 ^ Nat.land 1 n * a ⌊(n : ℚ) / 2⌋.toNat + 1) ^ Nat.land 1 n

end

end A038713.P9324508244216404993

namespace A038713

/-- `(10^and(1, n)*a(floor(n/2))+1)^and(1, n)` -/
def P9324508244216404993.Spec : Prop :=
  ∀ n, (P9324508244216404993.a n : ℤ) = A038713 (n + 1)

end A038713

/-! ## A038713.P4745434599618136885

`C(5*(2*a(floor(n/2))-(-1)^n+1)-9, n%2)` with `a(0)=1`
-/

namespace A038713.P4745434599618136885
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (5 * ((2 * a ⌊(n : ℚ) / 2⌋.toNat : ℤ) - (-1) ^ n + 1) - 9).toNat (n % 2)

end

end A038713.P4745434599618136885

namespace A038713

/-- `C(5*(2*a(floor(n/2))-(-1)^n+1)-9, n%2)` -/
def P4745434599618136885.Spec : Prop :=
  ∀ n, (P4745434599618136885.a n : ℤ) = A038713 (n + 1)

end A038713

/-! ## A038713.P9667925413879399454

`A007088(xor(1+n, n))`
-/

namespace A038713.P9667925413879399454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (Nat.xor (1 + n) n)

end

end A038713.P9667925413879399454

namespace A038713

/-- `A007088(xor(1+n, n))` -/
def P9667925413879399454.Spec : Prop :=
  ∀ n, P9667925413879399454.a n = A038713 (n + 1)

end A038713

/-! ## A038713.P14332480931371913072

`A000042(1+val(n+1, 2))`
-/

namespace A038713.P14332480931371913072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (1 + SequenceMachineLib.valuation (n + 1) 2)

end

end A038713.P14332480931371913072

namespace A038713

/-- `A000042(1+val(n+1, 2))` -/
def P14332480931371913072.Spec : Prop :=
  ∀ n, P14332480931371913072.a n = A038713 (n + 1)

end A038713

/-! ## A038713.P15068260678384450873

`A002275(val(n+1, 2)+1)`
-/

namespace A038713.P15068260678384450873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 (SequenceMachineLib.valuation (n + 1) 2 + 1)

end

end A038713.P15068260678384450873

namespace A038713

/-- `A002275(val(n+1, 2)+1)` -/
def P15068260678384450873.Spec : Prop :=
  ∀ n, P15068260678384450873.a n = A038713 (n + 1)

end A038713

/-! ## A038713.P345344691942995983

`A265510(A135481(n))`
-/

namespace A038713.P345344691942995983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265510 (A135481 n).toNat

end

end A038713.P345344691942995983

namespace A038713

/-- `A265510(A135481(n))` -/
def P345344691942995983.Spec : Prop :=
  ∀ n, P345344691942995983.a n = A038713 (n + 1)

end A038713

/-! ## A038713.P11649169499425160149

`A068995(A037227(n+1))`
-/

namespace A038713.P11649169499425160149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068995 (A037227 (n + 1)).toNat

end

end A038713.P11649169499425160149

namespace A038713

/-- `A068995(A037227(n+1))` -/
def P11649169499425160149.Spec : Prop :=
  ∀ n, P11649169499425160149.a n = A038713 (n + 1)

end A038713

/-! ## A038713.P14244444030675086625

`A063431(A115364(n+1))`
-/

namespace A038713.P14244444030675086625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063431 (A115364 (n + 1)).toNat

end

end A038713.P14244444030675086625

namespace A038713

/-- `A063431(A115364(n+1))` -/
def P14244444030675086625.Spec : Prop :=
  ∀ n, P14244444030675086625.a n = A038713 (n + 1)

end A038713

/-! ## A038713.P17979790917104255752

`A081857(A366839(n+1))`
-/

namespace A038713.P17979790917104255752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081857 (A366839 (n + 1)).toNat

end

end A038713.P17979790917104255752

namespace A038713

/-- `A081857(A366839(n+1))` -/
def P17979790917104255752.Spec : Prop :=
  ∀ n, P17979790917104255752.a n = A038713 (n + 1)

end A038713

/-! ## A038713.P11648156597883578381

`∑{d}[n+1, A099894(#-1)*A138342((n+1)/#)]`
-/

namespace A038713.P11648156597883578381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A099894 (d - 1) * A138342 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A038713.P11648156597883578381

namespace A038713

/-- `∑{d}[n+1, A099894(#-1)*A138342((n+1)/#)]` -/
def P11648156597883578381.Spec : Prop :=
  ∀ n, P11648156597883578381.a n = A038713 (n + 1)

end A038713

/-! ## A038713.P3976046578079788097

`A333415((n+1)/A030101(A030101(n+1)))`
-/

namespace A038713.P3976046578079788097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333415 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A030101 (A030101 (n + 1)).toNat : ℚ))).toNat

end

end A038713.P3976046578079788097

namespace A038713

/-- `A333415((n+1)/A030101(A030101(n+1)))` -/
def P3976046578079788097.Spec : Prop :=
  ∀ n, P3976046578079788097.a n = A038713 (n + 1)

end A038713

/-! ## A038713.P6903973404953123141

`A007931(xor(n, n+1))`
-/

namespace A038713.P6903973404953123141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007931 (Nat.xor n (n + 1))

end

end A038713.P6903973404953123141

namespace A038713

/-- `A007931(xor(n, n+1))` -/
def P6903973404953123141.Spec : Prop :=
  ∀ n, P6903973404953123141.a n = A038713 (n + 1)

end A038713

/-! ## A038713.P16712647100901159748

`A032822(xor(n, n+1))`
-/

namespace A038713.P16712647100901159748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032822 (Nat.xor n (n + 1))

end

end A038713.P16712647100901159748

namespace A038713

/-- `A032822(xor(n, n+1))` -/
def P16712647100901159748.Spec : Prop :=
  ∀ n, P16712647100901159748.a n = A038713 (n + 1)

end A038713

/-! ## A038713.P17125755371394440172

`A032917(xor(n, n+1))`
-/

namespace A038713.P17125755371394440172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032917 (Nat.xor n (n + 1))

end

end A038713.P17125755371394440172

namespace A038713

/-- `A032917(xor(n, n+1))` -/
def P17125755371394440172.Spec : Prop :=
  ∀ n, P17125755371394440172.a n = A038713 (n + 1)

end A038713

/-! ## A038713.P8406284830645964401

`A038585(xor(n, n+1))`
-/

namespace A038713.P8406284830645964401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038585 (Nat.xor n (n + 1))

end

end A038713.P8406284830645964401

namespace A038713

/-- `A038585(xor(n, n+1))` -/
def P8406284830645964401.Spec : Prop :=
  ∀ n, P8406284830645964401.a n = A038713 (n + 1)

end A038713

/-! ## A038713.P10845210007243524958

`A059941(xor(n, n+1))`
-/

namespace A038713.P10845210007243524958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059941 (Nat.xor n (n + 1))

end

end A038713.P10845210007243524958

namespace A038713

/-- `A059941(xor(n, n+1))` -/
def P10845210007243524958.Spec : Prop :=
  ∀ n, P10845210007243524958.a n = A038713 (n + 1)

end A038713

/-! ## A038713.P18102880646858675854

`A062128(xor(n, n+1))`
-/

namespace A038713.P18102880646858675854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062128 (Nat.xor n (n + 1))

end

end A038713.P18102880646858675854

namespace A038713

/-- `A062128(xor(n, n+1))` -/
def P18102880646858675854.Spec : Prop :=
  ∀ n, P18102880646858675854.a n = A038713 (n + 1)

end A038713

/-! ## A038713.P16411555805084486196

`A071160(xor(n, n+1))`
-/

namespace A038713.P16411555805084486196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071160 (Nat.xor n (n + 1))

end

end A038713.P16411555805084486196

namespace A038713

/-- `A071160(xor(n, n+1))` -/
def P16411555805084486196.Spec : Prop :=
  ∀ n, P16411555805084486196.a n = A038713 (n + 1)

end A038713

/-!
# A038714: Pronic numbers repeated 4 times; a(n) = floor(n/4) * ceiling((n+1)/4).

The programs for A038714, the canonical program `A038714.P12896136081027992850` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038714 has offset 0).

The definition of A038714 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n/4)*ceil((n+1)/4)` (program `A038714.P12896136081027992850`, by `A038714.P12896136081027992850.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A038714.P8481970847758463474

`floor(n/4)*(floor(n/4)+1)`
-/

namespace A038714.P8481970847758463474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋ * (⌊(n : ℚ) / 4⌋ + 1)

end

end A038714.P8481970847758463474

namespace A038714

/-- `floor(n/4)*(floor(n/4)+1)` -/
def P8481970847758463474.Spec : Prop :=
  ∀ n, P8481970847758463474.a n = A038714 n

end A038714

/-! ## A038714.P12896136081027992850

`floor(n/4)*ceil((n+1)/4)`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038714

/-- `floor(n/4)*ceil((n+1)/4)` -/
def P12896136081027992850.Spec : Prop :=
  ∀ n, P12896136081027992850.a n = A038714 n

theorem P12896136081027992850.correct : P12896136081027992850.Spec := by
  intro n
  simp only [A038714]

end A038714

/-! ## A038714.P17224496314198515865

`ogf(2x^4/(1-x-2x^4+2x^5+x^8-x^9))`
-/

namespace A038714.P17224496314198515865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 2] [1, -1, 0, 0, -2, 2, 0, 0, 1, -1] n

end

end A038714.P17224496314198515865

namespace A038714

/-- `ogf(2x^4/(1-x-2x^4+2x^5+x^8-x^9))` -/
def P17224496314198515865.Spec : Prop :=
  ∀ n, P17224496314198515865.a n = A038714 n

end A038714

/-! ## A038714.P13584069717602882881

`a(n-1)+2*a(n-4)-2*a(n-5)-a(n-8)+a(n-9)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=2, a(5)=2, a(6)=2, a(7)=2, a(8)=6`
-/

namespace A038714.P13584069717602882881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 2, 2, 2, 2, 6] fun n a =>
  a (n - 1) + 2 * a (n - 4) - 2 * a (n - 5) - a (n - 8) + a (n - 9)

end

end A038714.P13584069717602882881

namespace A038714

/-- `a(n-1)+2*a(n-4)-2*a(n-5)-a(n-8)+a(n-9)` -/
def P13584069717602882881.Spec : Prop :=
  ∀ n, P13584069717602882881.a n = A038714 n

end A038714

/-! ## A038714.P12082699799435661369

`2*C(∑[char[4*n]], 2)`
-/

namespace A038714.P12082699799435661369
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A038714.P12082699799435661369

namespace A038714

/-- `2*C(∑[char[4*n]], 2)` -/
def P12082699799435661369.Spec : Prop :=
  ∀ n, (P12082699799435661369.a n : ℤ) = A038714 n

end A038714

/-! ## A038714.P4475604049364710481

`∑[n*2%gcd(4, n)/4]`
-/

namespace A038714.P4475604049364710481
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (((2 % Nat.gcd 4 n : ℕ) : ℚ) / 4)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038714.P4475604049364710481

namespace A038714

/-- `∑[n*2%gcd(4, n)/4]` -/
def P4475604049364710481.Spec : Prop :=
  ∀ n, P4475604049364710481.a n = (A038714 n : ℚ)

end A038714

/-! ## A038714.P12464858727963779617

`lcm(floor(n/4), ∑[char[4*n]])`
-/

namespace A038714.P12464858727963779617
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ⌊(n : ℚ) / 4⌋ ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A038714.P12464858727963779617

namespace A038714

/-- `lcm(floor(n/4), ∑[char[4*n]])` -/
def P12464858727963779617.Spec : Prop :=
  ∀ n, (P12464858727963779617.a n : ℤ) = A038714 n

end A038714

/-! ## A038714.P4046681352762663159

`∑[n-n/gcd(n+2, ∑[n])]`
-/

namespace A038714.P4046681352762663159
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) - (n : ℚ) / (Nat.gcd (n + 2) (∑ j ∈ Finset.range (n + 1), f2 j) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038714.P4046681352762663159

namespace A038714

/-- `∑[n-n/gcd(n+2, ∑[n])]` -/
def P4046681352762663159.Spec : Prop :=
  ∀ n, P4046681352762663159.a n = (A038714 n : ℚ)

end A038714

/-! ## A038714.P10587113329217240454

`∑[n/2*∑[∑[n+1]]%2]`
-/

namespace A038714.P10587113329217240454
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (((∑ j ∈ Finset.range (n + 1), f2 j) % 2 : ℕ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038714.P10587113329217240454

namespace A038714

/-- `∑[n/2*∑[∑[n+1]]%2]` -/
def P10587113329217240454.Spec : Prop :=
  ∀ n, P10587113329217240454.a n = (A038714 n : ℚ)

end A038714

/-! ## A038714.P3702786444647707888

`a(n-1)+(∑[n+1]*∑[n])%n` with `a(0)=0`
-/

namespace A038714.P3702786444647707888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j) % n

end

end A038714.P3702786444647707888

namespace A038714

/-- `a(n-1)+(∑[n+1]*∑[n])%n` -/
def P3702786444647707888.Spec : Prop :=
  ∀ n, (P3702786444647707888.a n : ℤ) = A038714 n

end A038714

/-! ## A038714.P10848834679969318064

`∑[floor(a(n-4))]+a(n-4)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A038714.P10848834679969318064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 0, 2] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 0, 2] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 4)

end

end A038714.P10848834679969318064

namespace A038714

/-- `∑[floor(a(n-4))]+a(n-4)` -/
def P10848834679969318064.Spec : Prop :=
  ∀ n, (P10848834679969318064.a n : ℤ) = A038714 n

end A038714

/-! ## A038714.P6649040925216727000

`A008238(or(1, n))`
-/

namespace A038714.P6649040925216727000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008238 (Nat.lor 1 n)

end

end A038714.P6649040925216727000

namespace A038714

/-- `A008238(or(1, n))` -/
def P6649040925216727000.Spec : Prop :=
  ∀ n, P6649040925216727000.a n = A038714 n

end A038714

/-! ## A038714.P2202398337879737958

`A296159(or(1, n))`
-/

namespace A038714.P2202398337879737958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296159 (Nat.lor 1 n)

end

end A038714.P2202398337879737958

namespace A038714

/-- `A296159(or(1, n))` -/
def P2202398337879737958.Spec : Prop :=
  ∀ n, P2202398337879737958.a n = A038714 n

end A038714

/-! ## A038714.P11207868385814781704

`A008217(or(3, n))`
-/

namespace A038714.P11207868385814781704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008217 (Nat.lor 3 n)

end

end A038714.P11207868385814781704

namespace A038714

/-- `A008217(or(3, n))` -/
def P11207868385814781704.Spec : Prop :=
  ∀ n, P11207868385814781704.a n = A038714 n

end A038714

/-! ## A038714.P12189535894733226610

`A008797(or(3, n))`
-/

namespace A038714.P12189535894733226610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008797 (Nat.lor 3 n)

end

end A038714.P12189535894733226610

namespace A038714

/-- `A008797(or(3, n))` -/
def P12189535894733226610.Spec : Prop :=
  ∀ n, P12189535894733226610.a n = A038714 n

end A038714

/-! ## A038714.P15065240174392307187

`A131118(or(3, n))`
-/

namespace A038714.P15065240174392307187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131118 (Nat.lor 3 n)

end

end A038714.P15065240174392307187

namespace A038714

/-- `A131118(or(3, n))` -/
def P15065240174392307187.Spec : Prop :=
  ∀ n, P15065240174392307187.a n = A038714 n

end A038714

/-! ## A038714.P1866229434638022758

`A220838(or(3, n))`
-/

namespace A038714.P1866229434638022758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220838 (Nat.lor 3 n)

end

end A038714.P1866229434638022758

namespace A038714

/-- `A220838(or(3, n))` -/
def P1866229434638022758.Spec : Prop :=
  ∀ n, P1866229434638022758.a n = A038714 n

end A038714

/-! ## A038714.P1313413121160636342

`A110660(floor(n/2))`
-/

namespace A038714.P1313413121160636342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110660 ⌊(n : ℚ) / 2⌋.toNat

end

end A038714.P1313413121160636342

namespace A038714

/-- `A110660(floor(n/2))` -/
def P1313413121160636342.Spec : Prop :=
  ∀ n, P1313413121160636342.a n = A038714 n

end A038714

/-! ## A038714.P13692742673804513208

`A038715(or(1, n)-1)`
-/

namespace A038714.P13692742673804513208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038715 (Nat.lor 1 n - 1)

end

end A038714.P13692742673804513208

namespace A038714

/-- `A038715(or(1, n)-1)` -/
def P13692742673804513208.Spec : Prop :=
  ∀ n, P13692742673804513208.a n = A038714 n

end A038714

/-! ## A038714.P4372818202010795219

`A296141(gcd(2, n)+n)`
-/

namespace A038714.P4372818202010795219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296141 (Nat.gcd 2 n + n)

end

end A038714.P4372818202010795219

namespace A038714

/-- `A296141(gcd(2, n)+n)` -/
def P4372818202010795219.Spec : Prop :=
  ∀ n, P4372818202010795219.a n = A038714 n

end A038714

/-!
# A038715: a(n) = floor(n/4)*ceiling((n+2)/4).

The programs for A038715, the canonical program `A038715.P4898977727383590326` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038715 has offset 0).

The definition of A038715 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n/4)*ceil((n+2)/4)` (program `A038715.P4898977727383590326`, by `A038715.P4898977727383590326.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A038715.P4898977727383590326

`floor(n/4)*ceil((n+2)/4)`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038715

/-- `floor(n/4)*ceil((n+2)/4)` -/
def P4898977727383590326.Spec : Prop :=
  ∀ n, P4898977727383590326.a n = A038715 n

theorem P4898977727383590326.correct : P4898977727383590326.Spec := by
  intro n
  simp only [A038715]

end A038715

/-! ## A038715.P10003907657334307838

`ogf((2x^4-2x^5+2x^6-x^7)/(1-2x+2x^2-2x^3+2x^5-2x^6+2x^7-x^8))`
-/

namespace A038715.P10003907657334307838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 2, -2, 2, -1] [1, -2, 2, -2, 0, 2, -2, 2, -1] n

end

end A038715.P10003907657334307838

namespace A038715

/-- `ogf((2x^4-2x^5+2x^6-x^7)/(1-2x+2x^2-2x^3+2x^5-2x^6+2x^7-x^8))` -/
def P10003907657334307838.Spec : Prop :=
  ∀ n, P10003907657334307838.a n = A038715 n

end A038715

/-! ## A038715.P11663818626646341730

`floor(A008217(n)+n/4)`
-/

namespace A038715.P11663818626646341730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A008217 n : ℚ) + (n : ℚ) / 4⌋

end

end A038715.P11663818626646341730

namespace A038715

/-- `floor(A008217(n)+n/4)` -/
def P11663818626646341730.Spec : Prop :=
  ∀ n, P11663818626646341730.a n = A038715 n

end A038715

/-! ## A038715.P5808535332681419691

`floor((A004525(n+1)²+3)/4)-1`
-/

namespace A038715.P5808535332681419691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A004525 (n + 1) ^ 2 + 3 : ℚ) / 4⌋ - 1

end

end A038715.P5808535332681419691

namespace A038715

/-- `floor((A004525(n+1)²+3)/4)-1` -/
def P5808535332681419691.Spec : Prop :=
  ∀ n, P5808535332681419691.a n = A038715 n

end A038715

/-! ## A038715.P1133740317196995217

`A198442(n/2-sqrt(n²%8)/2+1)`
-/

namespace A038715.P1133740317196995217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198442 (SequenceMachineLib.roundAway (((n : ℚ) / 2 : ℝ) - Real.sqrt ((n ^ 2 % 8 : ℕ) : ℝ) / 2 + 1)).toNat

end

end A038715.P1133740317196995217

namespace A038715

/-- `A198442(n/2-sqrt(n²%8)/2+1)` -/
def P1133740317196995217.Spec : Prop :=
  ∀ n, P1133740317196995217.a n = A038715 n

end A038715

/-! ## A038715.P8485429791800654668

`A038716(A290561(n))`
-/

namespace A038715.P8485429791800654668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038716 (A290561 n).toNat

end

end A038715.P8485429791800654668

namespace A038715

/-- `A038716(A290561(n))` -/
def P8485429791800654668.Spec : Prop :=
  ∀ n, P8485429791800654668.a n = A038715 n

end A038715

/-! ## A038715.P9517020868890760572

`A008217(n)+A002265(n)`
-/

namespace A038715.P9517020868890760572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008217 n + A002265 n

end

end A038715.P9517020868890760572

namespace A038715

/-- `A008217(n)+A002265(n)` -/
def P9517020868890760572.Spec : Prop :=
  ∀ n, P9517020868890760572.a n = A038715 n

end A038715

/-! ## A038715.P16746426252487106464

`A302488(n)-A389430(n)`
-/

namespace A038715.P16746426252487106464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302488 n - A389430 n

end

end A038715.P16746426252487106464

namespace A038715

/-- `A302488(n)-A389430(n)` -/
def P16746426252487106464.Spec : Prop :=
  ∀ n, P16746426252487106464.a n = A038715 n

end A038715

/-! ## A038715.P3208801798280512195

`A002620(A004524(n))+A002265(n)`
-/

namespace A038715.P3208801798280512195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (A004524 n).toNat + A002265 n

end

end A038715.P3208801798280512195

namespace A038715

/-- `A002620(A004524(n))+A002265(n)` -/
def P3208801798280512195.Spec : Prop :=
  ∀ n, P3208801798280512195.a n = A038715 n

end A038715

/-! ## A038715.P3858159365289719864

`A008238(n+1)-A011765(n+1)`
-/

namespace A038715.P3858159365289719864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008238 (n + 1) - A011765 (n + 1)

end

end A038715.P3858159365289719864

namespace A038715

/-- `A008238(n+1)-A011765(n+1)` -/
def P3858159365289719864.Spec : Prop :=
  ∀ n, P3858159365289719864.a n = A038715 n

end A038715

/-! ## A038715.P6772860792766943410

`A002265(n)+A002265(n)*A002265(n+1)`
-/

namespace A038715.P6772860792766943410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 n + A002265 n * A002265 (n + 1)

end

end A038715.P6772860792766943410

namespace A038715

/-- `A002265(n)+A002265(n)*A002265(n+1)` -/
def P6772860792766943410.Spec : Prop :=
  ∀ n, P6772860792766943410.a n = A038715 n

end A038715

/-! ## A038715.P17429361430262575736

`A008238(n+1)+A002265(n)-A002265(n+1)`
-/

namespace A038715.P17429361430262575736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008238 (n + 1) + A002265 n - A002265 (n + 1)

end

end A038715.P17429361430262575736

namespace A038715

/-- `A008238(n+1)+A002265(n)-A002265(n+1)` -/
def P17429361430262575736.Spec : Prop :=
  ∀ n, P17429361430262575736.a n = A038715 n

end A038715

/-! ## A038715.P15521686899905664237

`A008621(n)*A008621(n+1)-A008621(n+1)`
-/

namespace A038715.P15521686899905664237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 n * A008621 (n + 1) - A008621 (n + 1)

end

end A038715.P15521686899905664237

namespace A038715

/-- `A008621(n)*A008621(n+1)-A008621(n+1)` -/
def P15521686899905664237.Spec : Prop :=
  ∀ n, P15521686899905664237.a n = A038715 n

end A038715

/-! ## A038715.P6166461900505904697

`A028392(A008217(n))`
-/

namespace A038715.P6166461900505904697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028392 (A008217 n).toNat

end

end A038715.P6166461900505904697

namespace A038715

/-- `A028392(A008217(n))` -/
def P6166461900505904697.Spec : Prop :=
  ∀ n, P6166461900505904697.a n = A038715 n

end A038715

/-! ## A038715.P16486254992174587506

`A059169(A285870(A293990(n+1))²)`
-/

namespace A038715.P16486254992174587506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059169 (A285870 (A293990 (n + 1)).toNat ^ 2).toNat

end

end A038715.P16486254992174587506

namespace A038715

/-- `A059169(A285870(A293990(n+1))²)` -/
def P16486254992174587506.Spec : Prop :=
  ∀ n, P16486254992174587506.a n = A038715 n

end A038715

/-! ## A038715.P15253993076887274970

`A002265(A129756(n)*A129756(n+1))`
-/

namespace A038715.P15253993076887274970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A129756 n * A129756 (n + 1)).toNat

end

end A038715.P15253993076887274970

namespace A038715

/-- `A002265(A129756(n)*A129756(n+1))` -/
def P15253993076887274970.Spec : Prop :=
  ∀ n, P15253993076887274970.a n = A038715 n

end A038715

/-!
# A038716: a(n) = floor(n/4)*ceiling((n+3)/4).

The programs for A038716, the canonical program `A038716.P12711388585788164190` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038716 has offset 0).

The definition of A038716 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n/4)*ceil((n+3)/4)` (program `A038716.P12711388585788164190`, by `A038716.P12711388585788164190.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A038716.P12711388585788164190

`floor(n/4)*ceil((n+3)/4)`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038716

/-- `floor(n/4)*ceil((n+3)/4)` -/
def P12711388585788164190.Spec : Prop :=
  ∀ n, P12711388585788164190.a n = A038716 n

theorem P12711388585788164190.correct : P12711388585788164190.Spec := by
  intro n
  simp only [A038716]

end A038716

/-! ## A038716.P4919982697442087474

`ogf((2x^4-x^6)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`
-/

namespace A038716.P4919982697442087474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 2, 0, -1] [1, -1, -1, 1, -1, 1, 1, -1] n

end

end A038716.P4919982697442087474

namespace A038716

/-- `ogf((2x^4-x^6)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))` -/
def P4919982697442087474.Spec : Prop :=
  ∀ n, P4919982697442087474.a n = A038716 n

end A038716

/-! ## A038716.P2177485879393072948

`floor((∑[n%2-1]²-1)/4)`
-/

namespace A038716.P2177485879393072948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - 1 : ℤ) : ℚ) / 4⌋

end

end A038716.P2177485879393072948

namespace A038716

/-- `floor((∑[n%2-1]²-1)/4)` -/
def P2177485879393072948.Spec : Prop :=
  ∀ n, P2177485879393072948.a n = A038716 n

end A038716

/-! ## A038716.P12542321154067057791

`floor((∑[char[lcm(2, n)]]^2-1)/4)`
-/

namespace A038716.P12542321154067057791
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - 1 : ℚ) / 4⌋

end

end A038716.P12542321154067057791

namespace A038716

/-- `floor((∑[char[lcm(2, n)]]^2-1)/4)` -/
def P12542321154067057791.Spec : Prop :=
  ∀ n, P12542321154067057791.a n = A038716 n

end A038716

/-! ## A038716.P1973275626151242613

`floor(n/2)+a(n-4)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0`
-/

namespace A038716.P1973275626151242613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0] fun n a =>
  ⌊(n : ℚ) / 2⌋ + a (n - 4)

end

end A038716.P1973275626151242613

namespace A038716

/-- `floor(n/2)+a(n-4)` -/
def P1973275626151242613.Spec : Prop :=
  ∀ n, P1973275626151242613.a n = A038716 n

end A038716

/-! ## A038716.P4771533004475441399

`∑[(∑[n]-a(n-2))%n]` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A038716.P4771533004475441399
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n f1 =>
  Int.tmod (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - f1 (n - 2)) (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038716.P4771533004475441399

namespace A038716

/-- `∑[(∑[n]-a(n-2))%n]` -/
def P4771533004475441399.Spec : Prop :=
  ∀ n, P4771533004475441399.a n = A038716 n

end A038716

/-! ## A038716.P1864619891682524367

`ceil((∑[∑[((-1)^(n+1))%2]]/2)²)-1`
-/

namespace A038716.P1864619891682524367
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((-1) ^ (n + 1)) 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2) ^ 2⌉ - 1

end

end A038716.P1864619891682524367

namespace A038716

/-- `ceil((∑[∑[((-1)^(n+1))%2]]/2)²)-1` -/
def P1864619891682524367.Spec : Prop :=
  ∀ n, P1864619891682524367.a n = A038716 n

end A038716

/-! ## A038716.P9462250601457314057

`A038715(or(1, n))`
-/

namespace A038716.P9462250601457314057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038715 (Nat.lor 1 n)

end

end A038716.P9462250601457314057

namespace A038716

/-- `A038715(or(1, n))` -/
def P9462250601457314057.Spec : Prop :=
  ∀ n, P9462250601457314057.a n = A038716 n

end A038716

/-! ## A038716.P1466239436640489942

`A198442(∑[char[2*n]])`
-/

namespace A038716.P1466239436640489942
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198442 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A038716.P1466239436640489942

namespace A038716

/-- `A198442(∑[char[2*n]])` -/
def P1466239436640489942.Spec : Prop :=
  ∀ n, P1466239436640489942.a n = A038716 n

end A038716

/-! ## A038716.P2296651983818137051

`A002620(floor(n/2))+floor(n/4)`
-/

namespace A038716.P2296651983818137051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 ⌊(n : ℚ) / 2⌋.toNat + ⌊(n : ℚ) / 4⌋

end

end A038716.P2296651983818137051

namespace A038716

/-- `A002620(floor(n/2))+floor(n/4)` -/
def P2296651983818137051.Spec : Prop :=
  ∀ n, P2296651983818137051.a n = A038716 n

end A038716

/-! ## A038716.P9057300950533605094

`A004652(A008619(n))-1`
-/

namespace A038716.P9057300950533605094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 (A008619 n).toNat - 1

end

end A038716.P9057300950533605094

namespace A038716

/-- `A004652(A008619(n))-1` -/
def P9057300950533605094.Spec : Prop :=
  ∀ n, P9057300950533605094.a n = A038716 n

end A038716

/-! ## A038716.P15761985170438536185

`A004652(A004526(n)+1)-1`
-/

namespace A038716.P15761985170438536185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 (A004526 n + 1).toNat - 1

end

end A038716.P15761985170438536185

namespace A038716

/-- `A004652(A004526(n)+1)-1` -/
def P15761985170438536185.Spec : Prop :=
  ∀ n, P15761985170438536185.a n = A038716 n

end A038716

/-! ## A038716.P4834178081302502716

`A004652(A110654(n+1))-1`
-/

namespace A038716.P4834178081302502716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 (A110654 (n + 1)).toNat - 1

end

end A038716.P4834178081302502716

namespace A038716

/-- `A004652(A110654(n+1))-1` -/
def P4834178081302502716.Spec : Prop :=
  ∀ n, P4834178081302502716.a n = A038716 n

end A038716

/-! ## A038716.P15660675953944931140

`A008642(n)-A128929(n+4)`
-/

namespace A038716.P15660675953944931140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008642 n - A128929 (n + 4)

end

end A038716.P15660675953944931140

namespace A038716

/-- `A008642(n)-A128929(n+4)` -/
def P15660675953944931140.Spec : Prop :=
  ∀ n, P15660675953944931140.a n = A038716 n

end A038716

/-! ## A038716.P14570795061421062085

`Δ[∑[A004652(A110654(n))]-n]`
-/

namespace A038716.P14570795061421062085
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 (A110654 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A038716.P14570795061421062085

namespace A038716

/-- `Δ[∑[A004652(A110654(n))]-n]` -/
def P14570795061421062085.Spec : Prop :=
  ∀ n, P14570795061421062085.a n = A038716 n

end A038716

/-! ## A038716.P12721942001402829535

`A008642(n)-A008619(A008619(n))`
-/

namespace A038716.P12721942001402829535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008642 n - A008619 (A008619 n).toNat

end

end A038716.P12721942001402829535

namespace A038716

/-- `A008642(n)-A008619(A008619(n))` -/
def P12721942001402829535.Spec : Prop :=
  ∀ n, P12721942001402829535.a n = A038716 n

end A038716

/-! ## A038716.P7145279068302398068

`A004652(A110655(2*n+1))-1`
-/

namespace A038716.P7145279068302398068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 (A110655 (2 * n + 1)).toNat - 1

end

end A038716.P7145279068302398068

namespace A038716

/-- `A004652(A110655(2*n+1))-1` -/
def P7145279068302398068.Spec : Prop :=
  ∀ n, P7145279068302398068.a n = A038716 n

end A038716

/-! ## A038716.P17776410436506910349

`A398341(A008642(n))`
-/

namespace A038716.P17776410436506910349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398341 (A008642 n).toNat

end

end A038716.P17776410436506910349

namespace A038716

/-- `A398341(A008642(n))` -/
def P17776410436506910349.Spec : Prop :=
  ∀ n, P17776410436506910349.a n = A038716 n

end A038716

/-! ## A038716.P8619586276200124687

`A059169(A008619(n)²)`
-/

namespace A038716.P8619586276200124687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059169 (A008619 n ^ 2).toNat

end

end A038716.P8619586276200124687

namespace A038716

/-- `A059169(A008619(n)²)` -/
def P8619586276200124687.Spec : Prop :=
  ∀ n, P8619586276200124687.a n = A038716 n

end A038716

/-! ## A038716.P5474650566205059674

`A002265(A008794(n+2)-1)`
-/

namespace A038716.P5474650566205059674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A008794 (n + 2) - 1).toNat

end

end A038716.P5474650566205059674

namespace A038716

/-- `A002265(A008794(n+2)-1)` -/
def P5474650566205059674.Spec : Prop :=
  ∀ n, P5474650566205059674.a n = A038716 n

end A038716

/-!
# A038718: Number of permutations P of {1,2,...,n} such that P(1)=1 and |P^-1(i+1)-P^-1(i)| equals 1 or 2 for i=1,2,...,n-1.

The programs for A038718, the canonical program `A038718.P5241560716220405868` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038718 has offset 1).

The definition of A038718 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038718.P8876440018018301628

`ogf((1-x+x^2)/(1-2x+x^2-x^3+x^4))`
-/

namespace A038718.P8876440018018301628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1] [1, -2, 1, -1, 1] n

end

end A038718.P8876440018018301628

namespace A038718

/-- `ogf((1-x+x^2)/(1-2x+x^2-x^3+x^4))` -/
def P8876440018018301628.Spec : Prop :=
  ∀ n, P8876440018018301628.a n = A038718 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8876440018018301628.correct : P8876440018018301628.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A038718, Nat.add_sub_cancel, A038718.P8876440018018301628.a, A038718.P5241560716220405868.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A038718

/-! ## A038718.P5241560716220405868

`a(n-1)+a(n-3)+1` with `a(0)=1, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038718

/-- `a(n-1)+a(n-3)+1` -/
def P5241560716220405868.Spec : Prop :=
  ∀ n, (P5241560716220405868.a n : ℤ) = A038718 (n + 1)

theorem P5241560716220405868.correct : P5241560716220405868.Spec := by
  intro n
  simp only [A038718, Nat.add_sub_cancel]

end A038718

/-! ## A038718.P5165460049092695869

`A097333(n+1)-1`
-/

namespace A038718.P5165460049092695869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097333 (n + 1) - 1

end

end A038718.P5165460049092695869

namespace A038718

/-- `A097333(n+1)-1` -/
def P5165460049092695869.Spec : Prop :=
  ∀ n, P5165460049092695869.a n = A038718 (n + 1)

end A038718

/-! ## A038718.P10975992758424370852

`∑[a(n-1)+a(n-3)]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A038718.P10975992758424370852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  f1 (n - 1) + f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038718.P10975992758424370852

namespace A038718

/-- `∑[a(n-1)+a(n-3)]` -/
def P10975992758424370852.Spec : Prop :=
  ∀ n, (P10975992758424370852.a n : ℤ) = A038718 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10975992758424370852.correct : P10975992758424370852.Spec := by
  sequence_tactic Tactics.keepers_merged [A038718] [A038718.P10975992758424370852.f1, A038718.P10975992758424370852.a, A038718.P5241560716220405868.a] []

end A038718

/-! ## A038718.P11194850407697516236

`1+a(n-1)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A038718.P11194850407697516236
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  1 + a (n - 1) + a (n - 3)

end

end A038718.P11194850407697516236

namespace A038718

/-- `1+a(n-1)+a(n-3)` -/
def P11194850407697516236.Spec : Prop :=
  ∀ n, (P11194850407697516236.a n : ℤ) = A038718 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P11194850407697516236.correct : P11194850407697516236.Spec := by
  intro n
  simp only [A038718, Nat.add_sub_cancel, A038718.P11194850407697516236.a, A038718.P5241560716220405868.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A038718

/-! ## A038718.P7387449811771314783

`a(n-1)-xor(-1, a(n-3))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A038718.P7387449811771314783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  a (n - 1) - Int.xor (-1) (a (n - 3))

end

end A038718.P7387449811771314783

namespace A038718

/-- `a(n-1)-xor(-1, a(n-3))` -/
def P7387449811771314783.Spec : Prop :=
  ∀ n, P7387449811771314783.a n = A038718 (n + 1)

end A038718

/-! ## A038718.P10071476485316560520

`2-floor(1-a(n-1)-a(n-3))` with `a(0)=1, a(1)=1, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A038718.P10071476485316560520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  2 - (1 - a (n - 1) - a (n - 3))

end

end A038718.P10071476485316560520

namespace A038718

/-- `2-floor(1-a(n-1)-a(n-3))` -/
def P10071476485316560520.Spec : Prop :=
  ∀ n, P10071476485316560520.a n = A038718 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10071476485316560520.correct : P10071476485316560520.Spec := by
  sequence_tactic Tactics.keepers_merged [A038718] [A038718.P10071476485316560520.a, A038718.P5241560716220405868.a] []

end A038718

/-! ## A038718.P4038126149040418686

`A170934(n)-3`
-/

namespace A038718.P4038126149040418686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170934 n - 3

end

end A038718.P4038126149040418686

namespace A038718

/-- `A170934(n)-3` -/
def P4038126149040418686.Spec : Prop :=
  ∀ n, P4038126149040418686.a n = A038718 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4038126149040418686.correct : P4038126149040418686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038718] [A038718.P4038126149040418686.a, A038718.P5241560716220405868.a] [A170934, A170934.P13846523480904168990.a]

end A038718

/-! ## A038718.P5051669100953230593

`∑[A058278(n+1)]`
-/

namespace A038718.P5051669100953230593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058278 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038718.P5051669100953230593

namespace A038718

/-- `∑[A058278(n+1)]` -/
def P5051669100953230593.Spec : Prop :=
  ∀ n, P5051669100953230593.a n = A038718 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5051669100953230593.correct : P5051669100953230593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038718] [A038718.P5051669100953230593.f1, A038718.P5051669100953230593.a, A038718.P5241560716220405868.a] [A058278, A058278.P13103122703430390268.a]

end A038718

/-! ## A038718.P3086814252695201716

`∑[abs(Δ[A097333(n)])]`
-/

namespace A038718.P3086814252695201716
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097333 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038718.P3086814252695201716

namespace A038718

/-- `∑[abs(Δ[A097333(n)])]` -/
def P3086814252695201716.Spec : Prop :=
  ∀ n, P3086814252695201716.a n = A038718 (n + 1)

end A038718

/-! ## A038718.P1073398432683016441

`abs(Δ[A199804(n)])-1`
-/

namespace A038718.P1073398432683016441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n| - 1

end

end A038718.P1073398432683016441

namespace A038718

/-- `abs(Δ[A199804(n)])-1` -/
def P1073398432683016441.Spec : Prop :=
  ∀ n, P1073398432683016441.a n = A038718 (n + 1)

end A038718

/-! ## A038718.P8088147810518673967

`∑[A226916(2*(n+2))]`
-/

namespace A038718.P8088147810518673967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226916 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038718.P8088147810518673967

namespace A038718

/-- `∑[A226916(2*(n+2))]` -/
def P8088147810518673967.Spec : Prop :=
  ∀ n, P8088147810518673967.a n = A038718 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8088147810518673967.correct : P8088147810518673967.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038718] [A038718.P8088147810518673967.f1, A038718.P8088147810518673967.a, A038718.P5241560716220405868.a] [A226916, A226916.P14110521250199670476.a]

end A038718

/-! ## A038718.P16536224526846286163

`A226275(n)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A038718.P16536224526846286163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  A226275 n + a (n - 3)

end

end A038718.P16536224526846286163

namespace A038718

/-- `A226275(n)+a(n-3)` -/
def P16536224526846286163.Spec : Prop :=
  ∀ n, P16536224526846286163.a n = A038718 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16536224526846286163.correct : P16536224526846286163.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038718] [A038718.P16536224526846286163.a, A038718.P5241560716220405868.a] [A226275, A226275.P10793750658135636758.a]

end A038718

/-! ## A038718.P11428381428038555246

`A003410(A028310(n))-1`
-/

namespace A038718.P11428381428038555246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003410 (A028310 n).toNat - 1

end

end A038718.P11428381428038555246

namespace A038718

/-- `A003410(A028310(n))-1` -/
def P11428381428038555246.Spec : Prop :=
  ∀ n, P11428381428038555246.a n = A038718 (n + 1)

end A038718

/-! ## A038718.P8735592583112379741

`A057428(n)+A003410(n)`
-/

namespace A038718.P8735592583112379741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + A003410 n

end

end A038718.P8735592583112379741

namespace A038718

/-- `A057428(n)+A003410(n)` -/
def P8735592583112379741.Spec : Prop :=
  ∀ n, P8735592583112379741.a n = A038718 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8735592583112379741.correct : P8735592583112379741.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038718] [A038718.P8735592583112379741.a, A038718.P5241560716220405868.a] [A003410, A003410.P14524727469238702388.a, A057428, A057428.P8574537373872850588.a]

end A038718

/-! ## A038718.P2976650214898741056

`A003410(n)-A057427(n)`
-/

namespace A038718.P2976650214898741056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003410 n - A057427 n

end

end A038718.P2976650214898741056

namespace A038718

/-- `A003410(n)-A057427(n)` -/
def P2976650214898741056.Spec : Prop :=
  ∀ n, P2976650214898741056.a n = A038718 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2976650214898741056.correct : P2976650214898741056.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038718] [A038718.P2976650214898741056.a, A038718.P5241560716220405868.a] [A003410, A003410.P14524727469238702388.a, A057427, A057427.P17645173493419391152.a]

end A038718

/-! ## A038718.P344183681053754628

`A226916(A020744(n+1))-1`
-/

namespace A038718.P344183681053754628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226916 (A020744 (n + 1)).toNat - 1

end

end A038718.P344183681053754628

namespace A038718

/-- `A226916(A020744(n+1))-1` -/
def P344183681053754628.Spec : Prop :=
  ∀ n, P344183681053754628.a n = A038718 (n + 1)

end A038718

/-! ## A038718.P4859385037445065272

`A196382(n+1)+A058278(n)`
-/

namespace A038718.P4859385037445065272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196382 (n + 1) + A058278 n

end

end A038718.P4859385037445065272

namespace A038718

/-- `A196382(n+1)+A058278(n)` -/
def P4859385037445065272.Spec : Prop :=
  ∀ n, P4859385037445065272.a n = A038718 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4859385037445065272.correct : P4859385037445065272.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038718] [A038718.P4859385037445065272.a, A038718.P5241560716220405868.a] [A058278, A058278.P13103122703430390268.a, A196382, A196382.P4423133540513963599.a]

end A038718

/-! ## A038718.P9191318342356908351

`A000930(n)+A068921(n)-1`
-/

namespace A038718.P9191318342356908351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 n + (A068921 n - 1)

end

end A038718.P9191318342356908351

namespace A038718

/-- `A000930(n)+A068921(n)-1` -/
def P9191318342356908351.Spec : Prop :=
  ∀ n, P9191318342356908351.a n = A038718 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9191318342356908351.correct : P9191318342356908351.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038718] [A038718.P9191318342356908351.a, A038718.P5241560716220405868.a] [A000930, A000930.P1809025983395262284.a, A068921, A068921.P14390823611597591154.a]

end A038718

/-! ## A038718.P2136290299218331447

`A003410(n)+A054977(n)-2`
-/

namespace A038718.P2136290299218331447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003410 n + (A054977 n - 2)

end

end A038718.P2136290299218331447

namespace A038718

/-- `A003410(n)+A054977(n)-2` -/
def P2136290299218331447.Spec : Prop :=
  ∀ n, P2136290299218331447.a n = A038718 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2136290299218331447.correct : P2136290299218331447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038718] [A038718.P2136290299218331447.a, A038718.P5241560716220405868.a] [A003410, A003410.P14524727469238702388.a, A054977, A054977.P14182425161666618402.a]

end A038718

/-!
# A038719: Triangle T(n,k) (0 <= k <= n) giving number of chains of length k in partially ordered set formed from subsets of n-set by inclusion.

The programs for A038719, the canonical program `A038719.P5780237162468262938` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038719 has offset 0).

The definition of A038719 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A143494, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A038719.P5780237162468262938

`col(n)!*A143494(C(row(n)+1, 2)+col(n)+2)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A038719

/-- `col(n)!*A143494(C(row(n)+1, 2)+col(n)+2)` -/
def P5780237162468262938.Spec : Prop :=
  ∀ n, P5780237162468262938.a n = A038719 n

theorem P5780237162468262938.correct : P5780237162468262938.Spec := by
  intro n
  simp only [A038719]

end A038719

/-! ## A038719.P12219750937683098548

`(T(n-1,k-1)+T(n-1,k))*col(n)+2*T(n-1,k)` with `a(0)=1`
-/

namespace A038719.P12219750937683098548
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) * SequenceMachineLib.triCol n + 2 * SequenceMachineLib.triUp a n

end

end A038719.P12219750937683098548

namespace A038719

/-- `(T(n-1,k-1)+T(n-1,k))*col(n)+2*T(n-1,k)` -/
def P12219750937683098548.Spec : Prop :=
  ∀ n, (P12219750937683098548.a n : ℤ) = A038719 n

end A038719

/-! ## A038719.P8054016538680053496

`col(n)!*A143494(n+2)`
-/

namespace A038719.P8054016538680053496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.triCol n) : ℤ) * A143494 (n + 2)

end

end A038719.P8054016538680053496

namespace A038719

/-- `col(n)!*A143494(n+2)` -/
def P8054016538680053496.Spec : Prop :=
  ∀ n, P8054016538680053496.a n = A038719 n

end A038719

/-! ## A038719.P12509775679882527453

`A143494(2+n)*A233543(n)`
-/

namespace A038719.P12509775679882527453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143494 (2 + n) * A233543 n

end

end A038719.P12509775679882527453

namespace A038719

/-- `A143494(2+n)*A233543(n)` -/
def P12509775679882527453.Spec : Prop :=
  ∀ n, P12509775679882527453.a n = A038719 n

end A038719

/-! ## A038719.P5888388607873930685

`abs(Δ[A003056(n)-A163626(n)])`
-/

namespace A038719.P5888388607873930685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n - A163626 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A038719.P5888388607873930685

namespace A038719

/-- `abs(Δ[A003056(n)-A163626(n)])` -/
def P5888388607873930685.Spec : Prop :=
  ∀ n, P5888388607873930685.a n = A038719 n

end A038719

/-! ## A038719.P18407143339898548910

`A002262(n)!*A143494(n+2)`
-/

namespace A038719.P18407143339898548910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A002262 n).toNat : ℤ) * A143494 (n + 2)

end

end A038719.P18407143339898548910

namespace A038719

/-- `A002262(n)!*A143494(n+2)` -/
def P18407143339898548910.Spec : Prop :=
  ∀ n, P18407143339898548910.a n = A038719 n

end A038719

/-! ## A038719.P13680585914251829801

`abs(Δ[A002024(n+1)-A163626(n)])`
-/

namespace A038719.P13680585914251829801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1) - A163626 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A038719.P13680585914251829801

namespace A038719

/-- `abs(Δ[A002024(n+1)-A163626(n)])` -/
def P13680585914251829801.Spec : Prop :=
  ∀ n, P13680585914251829801.a n = A038719 n

end A038719

/-! ## A038719.P6492978885659121457

`abs(Δ[A003057(n+2)-A163626(n)])`
-/

namespace A038719.P6492978885659121457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003057 (n + 2) - A163626 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A038719.P6492978885659121457

namespace A038719

/-- `abs(Δ[A003057(n+2)-A163626(n)])` -/
def P6492978885659121457.Spec : Prop :=
  ∀ n, P6492978885659121457.a n = A038719 n

end A038719

/-! ## A038719.P4518451270840319578

`A166350(n+1)/A002260(n+1)*A143494(n+2)`
-/

namespace A038719.P4518451270840319578
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166350 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ) * (A143494 (n + 2) : ℚ)

end

end A038719.P4518451270840319578

namespace A038719

/-- `A166350(n+1)/A002260(n+1)*A143494(n+2)` -/
def P4518451270840319578.Spec : Prop :=
  ∀ n, P4518451270840319578.a n = (A038719 n : ℚ)

end A038719

/-! ## A038719.P14663403675419940930

`A028246(n+1)+A028246(n+2)%A019538(n+2)`
-/

namespace A038719.P14663403675419940930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028246 (n + 1) + Int.tmod (A028246 (n + 2)) (A019538 (n + 2))

end

end A038719.P14663403675419940930

namespace A038719

/-- `A028246(n+1)+A028246(n+2)%A019538(n+2)` -/
def P14663403675419940930.Spec : Prop :=
  ∀ n, P14663403675419940930.a n = A038719 n

end A038719

/-! ## A038719.P2241479145010118792

`A199400(n)/A002260(n+1)`
-/

namespace A038719.P2241479145010118792
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199400 n : ℚ) / (A002260 (n + 1) : ℚ)

end

end A038719.P2241479145010118792

namespace A038719

/-- `A199400(n)/A002260(n+1)` -/
def P2241479145010118792.Spec : Prop :=
  ∀ n, P2241479145010118792.a n = (A038719 n : ℚ)

end A038719

/-! ## A038719.P6720535374723887114

`abs(A162508(n+1)/A002260(n+1))`
-/

namespace A038719.P6720535374723887114
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A162508 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)|

end

end A038719.P6720535374723887114

namespace A038719

/-- `abs(A162508(n+1)/A002260(n+1))` -/
def P6720535374723887114.Spec : Prop :=
  ∀ n, P6720535374723887114.a n = (A038719 n : ℚ)

end A038719

/-!
# A038720: a(n) = (n+3)*n!/2.

The programs for A038720, the canonical program `A038720.P8538500865009068744` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038720 has offset 1).

The definition of A038720 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038720.P8538500865009068744

`(n+4)*(n+1)!/2`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038720

/-- `(n+4)*(n+1)!/2` -/
def P8538500865009068744.Spec : Prop :=
  ∀ n, P8538500865009068744.a n = (A038720 (n + 1) : ℚ)

end A038720

/-! ## A038720.P11079417695144752492

`A052572(n+1)/2`
-/

namespace A038720.P11079417695144752492
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052572 (n + 1) : ℚ) / 2

end

end A038720.P11079417695144752492

namespace A038720

/-- `A052572(n+1)/2` -/
def P11079417695144752492.Spec : Prop :=
  ∀ n, P11079417695144752492.a n = (A038720 (n + 1) : ℚ)

end A038720

/-! ## A038720.P8428480485552583658

`∑[2+n]*n!`
-/

namespace A038720.P8428480485552583658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * Nat.factorial n

end

end A038720.P8428480485552583658

namespace A038720

/-- `∑[2+n]*n!` -/
def P8428480485552583658.Spec : Prop :=
  ∀ n, (P8428480485552583658.a n : ℤ) = A038720 (n + 1)

end A038720

/-! ## A038720.P10836243040970360734

`∑{#}[n, (#+2)*n!]`
-/

namespace A038720.P10836243040970360734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 2) * Nat.factorial n

end

end A038720.P10836243040970360734

namespace A038720

/-- `∑{#}[n, (#+2)*n!]` -/
def P10836243040970360734.Spec : Prop :=
  ∀ n, (P10836243040970360734.a n : ℤ) = A038720 (n + 1)

end A038720

/-! ## A038720.P15280933361500436001

`(n+1)!*(n/2+2)`
-/

namespace A038720.P15280933361500436001
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℚ) * ((n : ℚ) / 2 + 2)

end

end A038720.P15280933361500436001

namespace A038720

/-- `(n+1)!*(n/2+2)` -/
def P15280933361500436001.Spec : Prop :=
  ∀ n, P15280933361500436001.a n = (A038720 (n + 1) : ℚ)

end A038720

/-! ## A038720.P14760439216747088258

`n!/∑[n+2]^-1`
-/

namespace A038720.P14760439216747088258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) ^ (-1 : ℤ)

end

end A038720.P14760439216747088258

namespace A038720

/-- `n!/∑[n+2]^-1` -/
def P14760439216747088258.Spec : Prop :=
  ∀ n, P14760439216747088258.a n = (A038720 (n + 1) : ℚ)

end A038720

/-! ## A038720.P10547740100295313246

`(n+2)*a(n-1)-n!` with `a(0)=2`
-/

namespace A038720.P10547740100295313246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (n + 2 : ℤ) * a (n - 1) - (Nat.factorial n : ℤ)

end

end A038720.P10547740100295313246

namespace A038720

/-- `(n+2)*a(n-1)-n!` -/
def P10547740100295313246.Spec : Prop :=
  ∀ n, P10547740100295313246.a n = A038720 (n + 1)

end A038720

/-! ## A038720.P7500913428346887382

`-(n!*∑[n-2-2*n])`
-/

namespace A038720.P7500913428346887382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2 - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((Nat.factorial n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A038720.P7500913428346887382

namespace A038720

/-- `-(n!*∑[n-2-2*n])` -/
def P7500913428346887382.Spec : Prop :=
  ∀ n, P7500913428346887382.a n = A038720 (n + 1)

end A038720

/-! ## A038720.P8740628244039382719

`n*(a(n-1)+2*a(n-2))` with `a(0)=2, a(1)=5`
-/

namespace A038720.P8740628244039382719
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 5] fun n a =>
  n * (a (n - 1) + 2 * a (n - 2))

end

end A038720.P8740628244039382719

namespace A038720

/-- `n*(a(n-1)+2*a(n-2))` -/
def P8740628244039382719.Spec : Prop :=
  ∀ n, (P8740628244039382719.a n : ℤ) = A038720 (n + 1)

end A038720

/-! ## A038720.P5007802708415205415

`A319495(∑[n+3]+1)`
-/

namespace A038720.P5007802708415205415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319495 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A038720.P5007802708415205415

namespace A038720

/-- `A319495(∑[n+3]+1)` -/
def P5007802708415205415.Spec : Prop :=
  ∀ n, P5007802708415205415.a n = A038720 (n + 1)

end A038720

/-!
# A038721: k=2 column of A038719.

The programs for A038721, the canonical program `A038721.P7529972670454928615` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038721 has offset 1).

The definition of A038721 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038721.P18005835411074545832

`4^(n+2)-2*3^(n+2)+2^(n+2)`
-/

namespace A038721.P18005835411074545832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ (n + 2) : ℤ) - (2 * 3 ^ (n + 2) : ℤ) + (2 ^ (n + 2) : ℤ)

end

end A038721.P18005835411074545832

namespace A038721

/-- `4^(n+2)-2*3^(n+2)+2^(n+2)` -/
def P18005835411074545832.Spec : Prop :=
  ∀ n, P18005835411074545832.a n = A038721 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18005835411074545832.correct : P18005835411074545832.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038721] [A038721.P18005835411074545832.a, A038721.P7529972670454928615.a] [A016269, A016269.P629723056826128420.a]

end A038721

/-! ## A038721.P7529972670454928615

`2*A016269(n)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A038721

/-- `2*A016269(n)` -/
def P7529972670454928615.Spec : Prop :=
  ∀ n, P7529972670454928615.a n = A038721 (n + 1)

theorem P7529972670454928615.correct : P7529972670454928615.Spec := by
  intro n
  simp only [A038721, Nat.add_sub_cancel]

end A038721

/-! ## A038721.P5672659543020990728

`ogf(2/(1-9x+26x^2-24x^3))`
-/

namespace A038721.P5672659543020990728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2] [1, -9, 26, -24] n

end

end A038721.P5672659543020990728

namespace A038721

/-- `ogf(2/(1-9x+26x^2-24x^3))` -/
def P5672659543020990728.Spec : Prop :=
  ∀ n, P5672659543020990728.a n = A038721 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P5672659543020990728.correct : P5672659543020990728.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A038721, Nat.add_sub_cancel, A038721.P5672659543020990728.a, A038721.P7529972670454928615.a, A016269, A016269.P629723056826128420.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [2] [1, -9, 26, -24] [1] [1, -9, 26, -24] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A038721

/-! ## A038721.P10145491596882328884

`9*a(n-1)-26*a(n-2)+24*a(n-3)` with `a(0)=2, a(1)=18, a(2)=110`
-/

namespace A038721.P10145491596882328884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 18, 110] fun n a =>
  9 * a (n - 1) - 26 * a (n - 2) + 24 * a (n - 3)

end

end A038721.P10145491596882328884

namespace A038721

/-- `9*a(n-1)-26*a(n-2)+24*a(n-3)` -/
def P10145491596882328884.Spec : Prop :=
  ∀ n, P10145491596882328884.a n = A038721 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P10145491596882328884.correct : P10145491596882328884.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A038721, Nat.add_sub_cancel, A038721.P10145491596882328884.a, A038721.P7529972670454928615.a, A016269, A016269.P629723056826128420.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A038721, Nat.add_sub_cancel, A038721.P10145491596882328884.a, A038721.P7529972670454928615.a, A016269, A016269.P629723056826128420.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A038721

/-! ## A038721.P18108328183643310097

`∑[2*A027650(n)]`
-/

namespace A038721.P18108328183643310097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A027650 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038721.P18108328183643310097

namespace A038721

/-- `∑[2*A027650(n)]` -/
def P18108328183643310097.Spec : Prop :=
  ∀ n, P18108328183643310097.a n = A038721 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18108328183643310097.correct : P18108328183643310097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038721] [A038721.P18108328183643310097.f1, A038721.P18108328183643310097.a, A038721.P7529972670454928615.a] [A016269, A016269.P629723056826128420.a, A027650, A027650.P18314882017031302540.a]

end A038721

/-! ## A038721.P15301466802541329275

`2*Δ[A056473(2*(n+3))]`
-/

namespace A038721.P15301466802541329275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056473 (2 * (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A038721.P15301466802541329275

namespace A038721

/-- `2*Δ[A056473(2*(n+3))]` -/
def P15301466802541329275.Spec : Prop :=
  ∀ n, P15301466802541329275.a n = A038721 (n + 1)

end A038721

/-! ## A038721.P13801524221194713912

`2*Δ[A056510(2*n+5)]`
-/

namespace A038721.P13801524221194713912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056510 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A038721.P13801524221194713912

namespace A038721

/-- `2*Δ[A056510(2*n+5)]` -/
def P13801524221194713912.Spec : Prop :=
  ∀ n, P13801524221194713912.a n = A038721 (n + 1)

end A038721

/-! ## A038721.P8341261110950468179

`lcm(A010696(n), A016269(n))`
-/

namespace A038721.P8341261110950468179
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010696 n) (A016269 n)

end

end A038721.P8341261110950468179

namespace A038721

/-- `lcm(A010696(n), A016269(n))` -/
def P8341261110950468179.Spec : Prop :=
  ∀ n, (P8341261110950468179.a n : ℤ) = A038721 (n + 1)

end A038721

/-! ## A038721.P13754293139672864437

`∑[A016269(n)+A005061(n+1)]`
-/

namespace A038721.P13754293139672864437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016269 n + A005061 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038721.P13754293139672864437

namespace A038721

/-- `∑[A016269(n)+A005061(n+1)]` -/
def P13754293139672864437.Spec : Prop :=
  ∀ n, P13754293139672864437.a n = A038721 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13754293139672864437.correct : P13754293139672864437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038721] [A038721.P13754293139672864437.f1, A038721.P13754293139672864437.a, A038721.P7529972670454928615.a] [A005061, A005061.P16496871994776631977.a, A016269, A016269.P629723056826128420.a]

end A038721

/-! ## A038721.P144319048614304050

`A126718(n+1)%A126642(n+1)`
-/

namespace A038721.P144319048614304050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A126718 (n + 1)) (A126642 (n + 1))

end

end A038721.P144319048614304050

namespace A038721

/-- `A126718(n+1)%A126642(n+1)` -/
def P144319048614304050.Spec : Prop :=
  ∀ n, P144319048614304050.a n = A038721 (n + 1)

end A038721

/-!
# A038722: Take the sequence of natural numbers (A000027) and reverse successive subsequences of lengths 1,2,3,4,... .

The programs for A038722, the canonical program `A038722.P244822054879230948` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038722 has offset 1).

The definition of A038722 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038722.P244822054879230948

`floor(sqrt(2*(n+1))+1/2)²-(n+1)+1`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038722

/-- `floor(sqrt(2*(n+1))+1/2)²-(n+1)+1` -/
def P244822054879230948.Spec : Prop :=
  ∀ n, P244822054879230948.a n = A038722 (n + 1)

theorem P244822054879230948.correct : P244822054879230948.Spec := by
  intro n
  simp only [A038722, Nat.add_sub_cancel]

end A038722

/-! ## A038722.P10665923638234292510

`fp[∑[n]]²-n`
-/

namespace A038722.P10665923638234292510
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => n < f1 j) 0 ^ 2 : ℤ) - (n : ℤ)

end

end A038722.P10665923638234292510

namespace A038722

/-- `fp[∑[n]]²-n` -/
def P10665923638234292510.Spec : Prop :=
  ∀ n, P10665923638234292510.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P11191501459969449530

`(1+row(n))²-n`
-/

namespace A038722.P11191501459969449530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + SequenceMachineLib.triRow n) ^ 2 : ℤ) - (n : ℤ)

end

end A038722.P11191501459969449530

namespace A038722

/-- `(1+row(n))²-n` -/
def P11191501459969449530.Spec : Prop :=
  ∀ n, P11191501459969449530.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P15331964178889666387

`∑[abs(T(n-1,k))]²-n` with `a(0)=1`
-/

namespace A038722.P15331964178889666387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ)

end

end A038722.P15331964178889666387

namespace A038722

/-- `∑[abs(T(n-1,k))]²-n` -/
def P15331964178889666387.Spec : Prop :=
  ∀ n, P15331964178889666387.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P9313207703323625200

`row(comp[∑[n]])²-n`
-/

namespace A038722.P9313207703323625200
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) ^ 2 : ℤ) - (n : ℤ)

end

end A038722.P9313207703323625200

namespace A038722

/-- `row(comp[∑[n]])²-n` -/
def P9313207703323625200.Spec : Prop :=
  ∀ n, P9313207703323625200.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P17409926111783278010

`xor(row(n), -1)²-n`
-/

namespace A038722.P17409926111783278010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.triRow n : ℤ) (-1) ^ 2 - (n : ℤ)

end

end A038722.P17409926111783278010

namespace A038722

/-- `xor(row(n), -1)²-n` -/
def P17409926111783278010.Spec : Prop :=
  ∀ n, P17409926111783278010.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P8589456049056286898

`∑[char[C(n, 2)]]²-n`
-/

namespace A038722.P8589456049056286898
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ)

end

end A038722.P8589456049056286898

namespace A038722

/-- `∑[char[C(n, 2)]]²-n` -/
def P8589456049056286898.Spec : Prop :=
  ∀ n, P8589456049056286898.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P17674593719719426696

`(row(n)+1)^2-n`
-/

namespace A038722.P17674593719719426696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n + 1) ^ 2 : ℤ) - (n : ℤ)

end

end A038722.P17674593719719426696

namespace A038722

/-- `(row(n)+1)^2-n` -/
def P17674593719719426696.Spec : Prop :=
  ∀ n, P17674593719719426696.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P10939664803289570797

`∑[char[∑[n]]]²-gcd(n, n)`
-/

namespace A038722.P10939664803289570797
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (Nat.gcd n n : ℤ)

end

end A038722.P10939664803289570797

namespace A038722

/-- `∑[char[∑[n]]]²-gcd(n, n)` -/
def P10939664803289570797.Spec : Prop :=
  ∀ n, P10939664803289570797.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P9926683960752833193

`∑[char[∑[n]]]²-and(n, n)`
-/

namespace A038722.P9926683960752833193
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (Nat.land n n : ℤ)

end

end A038722.P9926683960752833193

namespace A038722

/-- `∑[char[∑[n]]]²-and(n, n)` -/
def P9926683960752833193.Spec : Prop :=
  ∀ n, P9926683960752833193.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P14869493073810152554

`∑[char[eq[0, col(n)]]]²-n`
-/

namespace A038722.P14869493073810152554
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j = f4 j) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ)

end

end A038722.P14869493073810152554

namespace A038722

/-- `∑[char[eq[0, col(n)]]]²-n` -/
def P14869493073810152554.Spec : Prop :=
  ∀ n, P14869493073810152554.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P9885290428358894897

`∑[char[n-col(n)]]²-n`
-/

namespace A038722.P9885290428358894897
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.triCol n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ)

end

end A038722.P9885290428358894897

namespace A038722

/-- `∑[char[n-col(n)]]²-n` -/
def P9885290428358894897.Spec : Prop :=
  ∀ n, P9885290428358894897.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P4708679610044152009

`C(row(n)+2, 2)-col(n)`
-/

namespace A038722.P4708679610044152009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n + 2) 2 : ℤ) - (SequenceMachineLib.triCol n : ℤ)

end

end A038722.P4708679610044152009

namespace A038722

/-- `C(row(n)+2, 2)-col(n)` -/
def P4708679610044152009.Spec : Prop :=
  ∀ n, P4708679610044152009.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P12092869931513831414

`(∑[2*n]+1)%comp[∑[n]]`
-/

namespace A038722.P12092869931513831414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 1) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

end

end A038722.P12092869931513831414

namespace A038722

/-- `(∑[2*n]+1)%comp[∑[n]]` -/
def P12092869931513831414.Spec : Prop :=
  ∀ n, (P12092869931513831414.a n : ℤ) = A038722 (n + 1)

end A038722

/-! ## A038722.P4153525927925199429

`-xor(∑[2*n]%comp[∑[n]], -1)`
-/

namespace A038722.P4153525927925199429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℕ) : ℤ) (-1)

end

end A038722.P4153525927925199429

namespace A038722

/-- `-xor(∑[2*n]%comp[∑[n]], -1)` -/
def P4153525927925199429.Spec : Prop :=
  ∀ n, P4153525927925199429.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P14534540696213538912

`row(n)-2*col(n)+1+n`
-/

namespace A038722.P14534540696213538912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ) + 1 + (n : ℤ)

end

end A038722.P14534540696213538912

namespace A038722

/-- `row(n)-2*col(n)+1+n` -/
def P14534540696213538912.Spec : Prop :=
  ∀ n, P14534540696213538912.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P4742945722342926021

`n-col(n)+row(n)-col(n)+1`
-/

namespace A038722.P4742945722342926021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1)

end

end A038722.P4742945722342926021

namespace A038722

/-- `n-col(n)+row(n)-col(n)+1` -/
def P4742945722342926021.Spec : Prop :=
  ∀ n, P4742945722342926021.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P14235401946553283524

`T(row(n)-2, T(n-1,k))+T(n-1,k)+row(n)+1` with `a(0)=1`
-/

namespace A038722.P14235401946553283524
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) + SequenceMachineLib.triUp a n + SequenceMachineLib.triRow n + 1

end

end A038722.P14235401946553283524

namespace A038722

/-- `T(row(n)-2, T(n-1,k))+T(n-1,k)+row(n)+1` -/
def P14235401946553283524.Spec : Prop :=
  ∀ n, (P14235401946553283524.a n : ℤ) = A038722 (n + 1)

end A038722

/-! ## A038722.P14926967484367413694

`A056023(A056011(n+1))`
-/

namespace A038722.P14926967484367413694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056023 (A056011 (n + 1)).toNat

end

end A038722.P14926967484367413694

namespace A038722

/-- `A056023(A056011(n+1))` -/
def P14926967484367413694.Spec : Prop :=
  ∀ n, P14926967484367413694.a n = A038722 (n + 1)

end A038722

/-! ## A038722.P3631182960340025895

`A059399(A064578(n+1))`
-/

namespace A038722.P3631182960340025895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059399 (A064578 (n + 1)).toNat

end

end A038722.P3631182960340025895

namespace A038722

/-- `A059399(A064578(n+1))` -/
def P3631182960340025895.Spec : Prop :=
  ∀ n, P3631182960340025895.a n = A038722 (n + 1)

end A038722

/-!
# A038723: a(n) = 6*a(n-1) - a(n-2), n >= 2, a(0)=1, a(1)=4.

The programs for A038723, the canonical program `A038723.P8027908001074795467` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038723 has offset 0).

The definition of A038723 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)-a(n-2)` (program `A038723.P8027908001074795467`, by `A038723.P8027908001074795467.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A038723.P16649226771773485131

`ogf((1-2x)/(1-6x+x^2))`
-/

namespace A038723.P16649226771773485131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, -6, 1] n

end

end A038723.P16649226771773485131

namespace A038723

/-- `ogf((1-2x)/(1-6x+x^2))` -/
def P16649226771773485131.Spec : Prop :=
  ∀ n, P16649226771773485131.a n = A038723 n

/-- Found by the tactic `generating_function`. -/
theorem P16649226771773485131.correct : P16649226771773485131.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A038723, Nat.add_sub_cancel, A038723.P16649226771773485131.a, A038723.P8027908001074795467.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A038723

/-! ## A038723.P8027908001074795467

`6*a(n-1)-a(n-2)` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038723

/-- `6*a(n-1)-a(n-2)` -/
def P8027908001074795467.Spec : Prop :=
  ∀ n, P8027908001074795467.a n = A038723 n

theorem P8027908001074795467.correct : P8027908001074795467.Spec := by
  intro n
  simp only [A038723]

end A038723

/-! ## A038723.P17692506430115951072

`∑{#}[n, A238731(C(n+1, 2)+#)*3^#]`
-/

namespace A038723.P17692506430115951072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A238731 (Nat.choose (n + 1) 2 + k) * (3 ^ k : ℤ)

end

end A038723.P17692506430115951072

namespace A038723

/-- `∑{#}[n, A238731(C(n+1, 2)+#)*3^#]` -/
def P17692506430115951072.Spec : Prop :=
  ∀ n, P17692506430115951072.a n = A038723 n

end A038723

/-! ## A038723.P10763189840442649055

`A001653(n+1)-A001109(n)`
-/

namespace A038723.P10763189840442649055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001653 (n + 1) - A001109 n

end

end A038723.P10763189840442649055

namespace A038723

/-- `A001653(n+1)-A001109(n)` -/
def P10763189840442649055.Spec : Prop :=
  ∀ n, P10763189840442649055.a n = A038723 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10763189840442649055.correct : P10763189840442649055.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038723] [A038723.P10763189840442649055.a, A038723.P8027908001074795467.a] [A001109, A001109.P14455961844001046772.a, A001653, A001653.P8010489916102110827.a]

end A038723

/-! ## A038723.P16319223038145730512

`(7+a(n-1)²)/a(n-2)` with `a(0)=1, a(1)=4`
-/

namespace A038723.P16319223038145730512
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n a =>
  (7 + a (n - 1) ^ 2) / a (n - 2)

end

end A038723.P16319223038145730512

namespace A038723

/-- `(7+a(n-1)²)/a(n-2)` -/
def P16319223038145730512.Spec : Prop :=
  ∀ n, P16319223038145730512.a n = (A038723 n : ℚ)

end A038723

/-! ## A038723.P13126597293774296541

`floor(a(n-1)/(3-sqrt(8)))` with `a(0)=1, a(1)=4`
-/

namespace A038723.P13126597293774296541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  ⌊(a (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ))⌋

end

end A038723.P13126597293774296541

namespace A038723

/-- `floor(a(n-1)/(3-sqrt(8)))` -/
def P13126597293774296541.Spec : Prop :=
  ∀ n, P13126597293774296541.a n = A038723 n

end A038723

/-! ## A038723.P5058085590043714442

`round(a(n-1)/(3-sqrt(8)))` with `a(0)=1, a(1)=4`
-/

namespace A038723.P5058085590043714442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ)))

end

end A038723.P5058085590043714442

namespace A038723

/-- `round(a(n-1)/(3-sqrt(8)))` -/
def P5058085590043714442.Spec : Prop :=
  ∀ n, P5058085590043714442.a n = A038723 n

end A038723

/-! ## A038723.P2444868344706446471

`A266507(n)/2`
-/

namespace A038723.P2444868344706446471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266507 n : ℚ) / 2

end

end A038723.P2444868344706446471

namespace A038723

/-- `A266507(n)/2` -/
def P2444868344706446471.Spec : Prop :=
  ∀ n, P2444868344706446471.a n = (A038723 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2444868344706446471.correct : P2444868344706446471.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038723] [A038723.P2444868344706446471.a, A038723.P8027908001074795467.a] [A266507, A266507.P1562368809323703233.a]

end A038723

/-! ## A038723.P146429594367746515

`A006452(Δ[n²])`
-/

namespace A038723.P146429594367746515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006452 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A038723.P146429594367746515

namespace A038723

/-- `A006452(Δ[n²])` -/
def P146429594367746515.Spec : Prop :=
  ∀ n, P146429594367746515.a n = A038723 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P146429594367746515.correct : P146429594367746515.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038723] [A038723.P146429594367746515.f1, A038723.P146429594367746515.a, A038723.P8027908001074795467.a] [A006452, A006452.P10442096349668342578.a]

end A038723

/-! ## A038723.P7708242671627027390

`record[A006452(xor(1, n))]`
-/

namespace A038723.P7708242671627027390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006452 (Nat.xor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038723.P7708242671627027390

namespace A038723

/-- `record[A006452(xor(1, n))]` -/
def P7708242671627027390.Spec : Prop :=
  ∀ n, P7708242671627027390.a n = A038723 n

end A038723

/-! ## A038723.P13650100698477330361

`A301318(3*n+2)`
-/

namespace A038723.P13650100698477330361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301318 (3 * n + 2)

end

end A038723.P13650100698477330361

namespace A038723

/-- `A301318(3*n+2)` -/
def P13650100698477330361.Spec : Prop :=
  ∀ n, P13650100698477330361.a n = A038723 n

end A038723

/-! ## A038723.P13664242608393668416

`(A182191(n)+3)/2`
-/

namespace A038723.P13664242608393668416
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182191 n + 3 : ℚ) / 2

end

end A038723.P13664242608393668416

namespace A038723

/-- `(A182191(n)+3)/2` -/
def P13664242608393668416.Spec : Prop :=
  ∀ n, P13664242608393668416.a n = (A038723 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13664242608393668416.correct : P13664242608393668416.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038723] [A038723.P13664242608393668416.a, A038723.P8027908001074795467.a] [A182191, A182191.P18338558622631176917.a]

end A038723

/-! ## A038723.P10319187027442750393

`A216162(4*n+2)`
-/

namespace A038723.P10319187027442750393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216162 (4 * n + 2)

end

end A038723.P10319187027442750393

namespace A038723

/-- `A216162(4*n+2)` -/
def P10319187027442750393.Spec : Prop :=
  ∀ n, P10319187027442750393.a n = A038723 n

end A038723

/-! ## A038723.P8998334197717486099

`∑[abs(A078343(2*n))]`
-/

namespace A038723.P8998334197717486099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A078343 (2 * n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038723.P8998334197717486099

namespace A038723

/-- `∑[abs(A078343(2*n))]` -/
def P8998334197717486099.Spec : Prop :=
  ∀ n, P8998334197717486099.a n = A038723 n

end A038723

/-! ## A038723.P15501737084919703284

`A078343(Δ[n²])/2`
-/

namespace A038723.P15501737084919703284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078343 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A038723.P15501737084919703284

namespace A038723

/-- `A078343(Δ[n²])/2` -/
def P15501737084919703284.Spec : Prop :=
  ∀ n, P15501737084919703284.a n = (A038723 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15501737084919703284.correct : P15501737084919703284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038723] [A038723.P15501737084919703284.f1, A038723.P15501737084919703284.a, A038723.P8027908001074795467.a] [A078343, A078343.P1646667795740139049.a]

end A038723

/-! ## A038723.P9721015799382233860

`A217975(Δ[n²])/2`
-/

namespace A038723.P9721015799382233860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A217975 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A038723.P9721015799382233860

namespace A038723

/-- `A217975(Δ[n²])/2` -/
def P9721015799382233860.Spec : Prop :=
  ∀ n, P9721015799382233860.a n = (A038723 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9721015799382233860.correct : P9721015799382233860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038723] [A038723.P9721015799382233860.f1, A038723.P9721015799382233860.a, A038723.P8027908001074795467.a] [A217975, A217975.P7747702962349785081.a]

end A038723

/-! ## A038723.P13362385638090209180

`record[A006452(n*n%2)]`
-/

namespace A038723.P13362385638090209180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006452 (n * (n % 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038723.P13362385638090209180

namespace A038723

/-- `record[A006452(n*n%2)]` -/
def P13362385638090209180.Spec : Prop :=
  ∀ n, P13362385638090209180.a n = A038723 n

end A038723

/-! ## A038723.P2798561240635537170

`(A174192(2*n)+1)/2`
-/

namespace A038723.P2798561240635537170
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174192 (2 * n) + 1 : ℚ) / 2

end

end A038723.P2798561240635537170

namespace A038723

/-- `(A174192(2*n)+1)/2` -/
def P2798561240635537170.Spec : Prop :=
  ∀ n, P2798561240635537170.a n = (A038723 n : ℚ)

end A038723

/-! ## A038723.P7970871117093072839

`A077447(2*n+1)/4`
-/

namespace A038723.P7970871117093072839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077447 (2 * n + 1) : ℚ) / 4

end

end A038723.P7970871117093072839

namespace A038723

/-- `A077447(2*n+1)/4` -/
def P7970871117093072839.Spec : Prop :=
  ∀ n, P7970871117093072839.a n = (A038723 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7970871117093072839.correct : P7970871117093072839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038723] [A038723.P7970871117093072839.a, A038723.P8027908001074795467.a] [A077447, A077447.P9636244619073163294.a]

end A038723

/-! ## A038723.P4911325192106111494

`∑[∑[A265107(2*n)]+1]`
-/

namespace A038723.P4911325192106111494
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265107 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038723.P4911325192106111494

namespace A038723

/-- `∑[∑[A265107(2*n)]+1]` -/
def P4911325192106111494.Spec : Prop :=
  ∀ n, P4911325192106111494.a n = A038723 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4911325192106111494.correct : P4911325192106111494.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038723] [A038723.P4911325192106111494.f2, A038723.P4911325192106111494.f1, A038723.P4911325192106111494.a, A038723.P8027908001074795467.a] [A265107, A265107.P13550044395211179461.a]

end A038723

/-!
# A038724: Each term describes the ordinal number of its position in the sequence, by a summation of the numerals in that ordinal number and then by the differences between each contiguous pair of the numerals in the order in which they appear.

The programs for A038724, there is no canonical definition to state claims against.
-/

/-! ## A038724.P7923943689705407475

`A080463(10*A240237(n))`
-/

namespace A038724.P7923943689705407475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080463 (10 * A240237 n).toNat

end

end A038724.P7923943689705407475

/-! ## A038724.P4113337526876474580

`A347689(A056143(n))+A338829(A265525(n))`
-/

namespace A038724.P4113337526876474580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347689 (A056143 n).toNat + A338829 (A265525 n).toNat

end

end A038724.P4113337526876474580

/-! ## A038724.P14691947866583363324

`A347689(A181352(n))+A338829(A265525(n))`
-/

namespace A038724.P14691947866583363324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347689 (A181352 n).toNat + A338829 (A265525 n).toNat

end

end A038724.P14691947866583363324

/-! ## A038724.P13144867871288451484

`eq[A053392(A066568(n)), A261424(n)]`
-/

namespace A038724.P13144867871288451484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053392 (A066568 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261424 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A038724.P13144867871288451484

/-! ## A038724.P13336237906827366252

`A010785(n)-A092654(A355588(n+1))`
-/

namespace A038724.P13336237906827366252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010785 n - A092654 (A355588 (n + 1)).toNat

end

end A038724.P13336237906827366252

/-!
# A038725: a(n) = 6*a(n-1) - a(n-2), n >= 2, a(0)=1, a(1)=2.

The programs for A038725, the canonical program `A038725.P11328021704514278055` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038725 has offset 0).

The definition of A038725 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)-a(n-2)` (program `A038725.P11328021704514278055`, by `A038725.P11328021704514278055.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A038725.P7936133409775866631

`ogf((1-4x)/(1-6x+x^2))`
-/

namespace A038725.P7936133409775866631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4] [1, -6, 1] n

end

end A038725.P7936133409775866631

namespace A038725

/-- `ogf((1-4x)/(1-6x+x^2))` -/
def P7936133409775866631.Spec : Prop :=
  ∀ n, P7936133409775866631.a n = A038725 n

/-- Found by the tactic `generating_function`. -/
theorem P7936133409775866631.correct : P7936133409775866631.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A038725, Nat.add_sub_cancel, A038725.P7936133409775866631.a, A038725.P11328021704514278055.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A038725

/-! ## A038725.P11328021704514278055

`6*a(n-1)-a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038725

/-- `6*a(n-1)-a(n-2)` -/
def P11328021704514278055.Spec : Prop :=
  ∀ n, P11328021704514278055.a n = A038725 n

theorem P11328021704514278055.correct : P11328021704514278055.Spec := by
  intro n
  simp only [A038725]

end A038725

/-! ## A038725.P13328085033914108382

`(7+a(n-1)²)/a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A038725.P13328085033914108382
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (7 + a (n - 1) ^ 2) / a (n - 2)

end

end A038725.P13328085033914108382

namespace A038725

/-- `(7+a(n-1)²)/a(n-2)` -/
def P13328085033914108382.Spec : Prop :=
  ∀ n, P13328085033914108382.a n = (A038725 n : ℚ)

end A038725

/-! ## A038725.P7619098754121796786

`floor((sqrt(8)+3)*a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A038725.P7619098754121796786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ⌊(Real.sqrt (8 : ℝ) + 3) * (a (n - 1) : ℝ)⌋

end

end A038725.P7619098754121796786

namespace A038725

/-- `floor((sqrt(8)+3)*a(n-1))` -/
def P7619098754121796786.Spec : Prop :=
  ∀ n, P7619098754121796786.a n = A038725 n

end A038725

/-! ## A038725.P13340864078744595329

`floor(a(n-1)/(3-sqrt(8)))` with `a(0)=1, a(1)=2`
-/

namespace A038725.P13340864078744595329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ⌊(a (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ))⌋

end

end A038725.P13340864078744595329

namespace A038725

/-- `floor(a(n-1)/(3-sqrt(8)))` -/
def P13340864078744595329.Spec : Prop :=
  ∀ n, P13340864078744595329.a n = A038725 n

end A038725

/-! ## A038725.P7379531378203349962

`round(a(n-1)/(3-sqrt(8)))` with `a(0)=1, a(1)=2, a(2)=11`
-/

namespace A038725.P7379531378203349962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 11] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ)))

end

end A038725.P7379531378203349962

namespace A038725

/-- `round(a(n-1)/(3-sqrt(8)))` -/
def P7379531378203349962.Spec : Prop :=
  ∀ n, P7379531378203349962.a n = A038725 n

end A038725

/-! ## A038725.P18418865624325678838

`a(n-1)+lcm(5, a(n-1))-a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A038725.P18418865624325678838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + ((Int.lcm 5 (a (n - 1)) : ℤ) - a (n - 2))

end

end A038725.P18418865624325678838

namespace A038725

/-- `a(n-1)+lcm(5, a(n-1))-a(n-2)` -/
def P18418865624325678838.Spec : Prop :=
  ∀ n, P18418865624325678838.a n = A038725 n

end A038725

/-! ## A038725.P14681974035580421675

`A108261(n)-1`
-/

namespace A038725.P14681974035580421675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108261 n - 1

end

end A038725.P14681974035580421675

namespace A038725

/-- `A108261(n)-1` -/
def P14681974035580421675.Spec : Prop :=
  ∀ n, P14681974035580421675.a n = A038725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14681974035580421675.correct : P14681974035580421675.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038725] [A038725.P14681974035580421675.a, A038725.P11328021704514278055.a] [A108261, A108261.P12236067375405267424.a]

end A038725

/-! ## A038725.P3088228403980350803

`A006452(2*n)`
-/

namespace A038725.P3088228403980350803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006452 (2 * n)

end

end A038725.P3088228403980350803

namespace A038725

/-- `A006452(2*n)` -/
def P3088228403980350803.Spec : Prop :=
  ∀ n, P3088228403980350803.a n = A038725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3088228403980350803.correct : P3088228403980350803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038725] [A038725.P3088228403980350803.a, A038725.P11328021704514278055.a] [A006452, A006452.P10442096349668342578.a]

end A038725

/-! ## A038725.P8064988769190069600

`A216162(4*n)`
-/

namespace A038725.P8064988769190069600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216162 (4 * n)

end

end A038725.P8064988769190069600

namespace A038725

/-- `A216162(4*n)` -/
def P8064988769190069600.Spec : Prop :=
  ∀ n, P8064988769190069600.a n = A038725 n

end A038725

/-! ## A038725.P7189739623354637112

`record[A006452(and(n, n+1))]`
-/

namespace A038725.P7189739623354637112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006452 (Nat.land n (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038725.P7189739623354637112

namespace A038725

/-- `record[A006452(and(n, n+1))]` -/
def P7189739623354637112.Spec : Prop :=
  ∀ n, P7189739623354637112.a n = A038725 n

end A038725

/-! ## A038725.P18134701946547679126

`record[A006452(n)/(-1)^n]`
-/

namespace A038725.P18134701946547679126
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006452 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038725.P18134701946547679126

namespace A038725

/-- `record[A006452(n)/(-1)^n]` -/
def P18134701946547679126.Spec : Prop :=
  ∀ n, P18134701946547679126.a n = (A038725 n : ℚ)

end A038725

/-! ## A038725.P640357823169839412

`A038761(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A038725.P640357823169839412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A038761 (n - 1) + a (n - 1)

end

end A038725.P640357823169839412

namespace A038725

/-- `A038761(n-1)+a(n-1)` -/
def P640357823169839412.Spec : Prop :=
  ∀ n, P640357823169839412.a n = A038725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P640357823169839412.correct : P640357823169839412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038725] [A038725.P640357823169839412.a, A038725.P11328021704514278055.a] [A038761, A038761.P8696052964661000947.a]

end A038725

/-! ## A038725.P7756068044746472802

`A117719(A004273(n))`
-/

namespace A038725.P7756068044746472802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117719 (A004273 n).toNat

end

end A038725.P7756068044746472802

namespace A038725

/-- `A117719(A004273(n))` -/
def P7756068044746472802.Spec : Prop :=
  ∀ n, P7756068044746472802.a n = A038725 n

end A038725

/-! ## A038725.P2993532952231403516

`A001541(n)-A001109(n)`
-/

namespace A038725.P2993532952231403516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001541 n - A001109 n

end

end A038725.P2993532952231403516

namespace A038725

/-- `A001541(n)-A001109(n)` -/
def P2993532952231403516.Spec : Prop :=
  ∀ n, P2993532952231403516.a n = A038725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2993532952231403516.correct : P2993532952231403516.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038725] [A038725.P2993532952231403516.a, A038725.P11328021704514278055.a] [A001109, A001109.P14455961844001046772.a, A001541, A001541.P3730671586373433410.a]

end A038725

/-! ## A038725.P13227557692060893560

`A011900(n)-A182435(n)`
-/

namespace A038725.P13227557692060893560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011900 n - A182435 n

end

end A038725.P13227557692060893560

namespace A038725

/-- `A011900(n)-A182435(n)` -/
def P13227557692060893560.Spec : Prop :=
  ∀ n, P13227557692060893560.a n = A038725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13227557692060893560.correct : P13227557692060893560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038725] [A038725.P13227557692060893560.a, A038725.P11328021704514278055.a] [A011900, A011900.P4302392934725593623.a, A182435, A182435.P17348302907344370827.a]

end A038725

/-! ## A038725.P9965618464858681772

`A053141(n)+1-A182435(n)`
-/

namespace A038725.P9965618464858681772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053141 n + (1 - A182435 n)

end

end A038725.P9965618464858681772

namespace A038725

/-- `A053141(n)+1-A182435(n)` -/
def P9965618464858681772.Spec : Prop :=
  ∀ n, P9965618464858681772.a n = A038725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9965618464858681772.correct : P9965618464858681772.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038725] [A038725.P9965618464858681772.a, A038725.P11328021704514278055.a] [A053141, A053141.P8046980471257932056.a, A182435, A182435.P17348302907344370827.a]

end A038725

/-! ## A038725.P8971419099136089927

`A001333(2*n)-A001109(n)`
-/

namespace A038725.P8971419099136089927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (2 * n) - A001109 n

end

end A038725.P8971419099136089927

namespace A038725

/-- `A001333(2*n)-A001109(n)` -/
def P8971419099136089927.Spec : Prop :=
  ∀ n, P8971419099136089927.a n = A038725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8971419099136089927.correct : P8971419099136089927.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038725] [A038725.P8971419099136089927.a, A038725.P11328021704514278055.a] [A001109, A001109.P14455961844001046772.a, A001333, A001333.P7655660048620087713.a]

end A038725

/-! ## A038725.P8785209603589862213

`A079496(2*n)-A001109(n)`
-/

namespace A038725.P8785209603589862213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079496 (2 * n) - A001109 n

end

end A038725.P8785209603589862213

namespace A038725

/-- `A079496(2*n)-A001109(n)` -/
def P8785209603589862213.Spec : Prop :=
  ∀ n, P8785209603589862213.a n = A038725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8785209603589862213.correct : P8785209603589862213.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038725] [A038725.P8785209603589862213.a, A038725.P11328021704514278055.a] [A001109, A001109.P14455961844001046772.a, A079496, A079496.P13642259077477733113.a]

end A038725

/-! ## A038725.P13636261718511565987

`A123335(2*n)-A001109(n)`
-/

namespace A038725.P13636261718511565987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123335 (2 * n) - A001109 n

end

end A038725.P13636261718511565987

namespace A038725

/-- `A123335(2*n)-A001109(n)` -/
def P13636261718511565987.Spec : Prop :=
  ∀ n, P13636261718511565987.a n = A038725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13636261718511565987.correct : P13636261718511565987.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038725] [A038725.P13636261718511565987.a, A038725.P11328021704514278055.a] [A001109, A001109.P14455961844001046772.a, A123335, A123335.P5525109471307577526.a]

end A038725

/-!
# A038726: The number of n-step self-avoiding walks in a 5-dimensional hypercubic lattice with no non-contiguous adjacencies.

The programs for A038726, there is no canonical definition to state claims against.
-/

/-! ## A038726.P16730016518647534761

`A037471(A034006(n))`
-/

namespace A038726.P16730016518647534761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037471 (A034006 n).toNat

end

end A038726.P16730016518647534761

/-!
# A038728: Configurations of linear chains in a 5-dimensional hypercubic lattice.

The programs for A038728, there is no canonical definition to state claims against.
-/

/-! ## A038728.P902699564920208010

`140*A093391(A006125(n))`
-/

namespace A038728.P902699564920208010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  140 * A093391 (A006125 n).toNat

end

end A038728.P902699564920208010

/-! ## A038728.P3980142619611167480

`A034387(n+1)*A391589(A028362(n))`
-/

namespace A038728.P3980142619611167480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (n + 1) * A391589 (A028362 n).toNat

end

end A038728.P3980142619611167480

/-!
# A038730: Path-counting triangular array T(i,j), read by rows, obtained from array t in A038792 by T(i,j) = t(2*i-j, j) (for i >= 1 and 1 <= j <= i).

The programs for A038730, the canonical program `A038730.P18019078227673309751` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038730 has offset 1).

The definition of A038730 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A038730.P18019078227673309751

`T(n,k-1)+C(2*row(n)-col(n), col(n))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038730

/-- `T(n,k-1)+C(2*row(n)-col(n), col(n))` -/
def P18019078227673309751.Spec : Prop :=
  ∀ n, (P18019078227673309751.a n : ℤ) = A038730 (n + 1)

theorem P18019078227673309751.correct : P18019078227673309751.Spec := by
  intro n
  simp only [A038730, Nat.add_sub_cancel]

end A038730

/-! ## A038730.P3824426609525034497

`A294453(A292564(n))`
-/

namespace A038730.P3824426609525034497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294453 (A292564 n).toNat

end

end A038730.P3824426609525034497

namespace A038730

/-- `A294453(A292564(n))` -/
def P3824426609525034497.Spec : Prop :=
  ∀ n, P3824426609525034497.a n = A038730 (n + 1)

end A038730

/-! ## A038730.P8604202835845632107

`A038792(A292564(n)+1)`
-/

namespace A038730.P8604202835845632107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038792 (A292564 n + 1).toNat

end

end A038730.P8604202835845632107

namespace A038730

/-- `A038792(A292564(n)+1)` -/
def P8604202835845632107.Spec : Prop :=
  ∀ n, P8604202835845632107.a n = A038730 (n + 1)

end A038730

/-! ## A038730.P13152560145965566048

`A099573(A185868(n+1)-1)`
-/

namespace A038730.P13152560145965566048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099573 (A185868 (n + 1) - 1).toNat

end

end A038730.P13152560145965566048

namespace A038730

/-- `A099573(A185868(n+1)-1)` -/
def P13152560145965566048.Spec : Prop :=
  ∀ n, P13152560145965566048.a n = A038730 (n + 1)

end A038730

/-!
# A038731: Number of columns in all directed column-convex polyominoes of area n+1.

The programs for A038731, the canonical program `A038731.P6700874595404502670` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038731 has offset 0).

The definition of A038731 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038731.P13973448640030830818

`ogf((1-3x+3x^2-x^3)/(1-6x+11x^2-6x^3+x^4))`
-/

namespace A038731.P13973448640030830818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 3, -1] [1, -6, 11, -6, 1] n

end

end A038731.P13973448640030830818

namespace A038731

/-- `ogf((1-3x+3x^2-x^3)/(1-6x+11x^2-6x^3+x^4))` -/
def P13973448640030830818.Spec : Prop :=
  ∀ n, P13973448640030830818.a n = A038731 n

/-- Found by the tactic `generating_function`. -/
theorem P13973448640030830818.correct : P13973448640030830818.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A038731, Nat.add_sub_cancel, A038731.P13973448640030830818.a, A038731.P6700874595404502670.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A038731

/-! ## A038731.P6700874595404502670

`6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=10, a(3)=32`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038731

/-- `6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` -/
def P6700874595404502670.Spec : Prop :=
  ∀ n, P6700874595404502670.a n = A038731 n

theorem P6700874595404502670.correct : P6700874595404502670.Spec := by
  intro n
  simp only [A038731]

end A038731

/-! ## A038731.P18116351303939677471

`A134512(2*n)`
-/

namespace A038731.P18116351303939677471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134512 (2 * n)

end

end A038731.P18116351303939677471

namespace A038731

/-- `A134512(2*n)` -/
def P18116351303939677471.Spec : Prop :=
  ∀ n, P18116351303939677471.a n = A038731 n

end A038731

/-! ## A038731.P16222674580887843685

`A291241(2*n)`
-/

namespace A038731.P16222674580887843685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291241 (2 * n)

end

end A038731.P16222674580887843685

namespace A038731

/-- `A291241(2*n)` -/
def P16222674580887843685.Spec : Prop :=
  ∀ n, P16222674580887843685.a n = A038731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16222674580887843685.correct : P16222674580887843685.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038731] [A038731.P16222674580887843685.a, A038731.P6700874595404502670.a] [A291241, A291241.P6020557942906707485.a]

end A038731

/-! ## A038731.P17675952772546800495

`A239342(2*(n+1))/2`
-/

namespace A038731.P17675952772546800495
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A239342 (2 * (n + 1)) : ℚ) / 2

end

end A038731.P17675952772546800495

namespace A038731

/-- `A239342(2*(n+1))/2` -/
def P17675952772546800495.Spec : Prop :=
  ∀ n, P17675952772546800495.a n = (A038731 n : ℚ)

end A038731

/-! ## A038731.P12968421109276392249

`A287349(n)-a(n-1)` with `a(0)=1`
-/

namespace A038731.P12968421109276392249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A287349 n - a (n - 1)

end

end A038731.P12968421109276392249

namespace A038731

/-- `A287349(n)-a(n-1)` -/
def P12968421109276392249.Spec : Prop :=
  ∀ n, P12968421109276392249.a n = A038731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12968421109276392249.correct : P12968421109276392249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038731] [A038731.P12968421109276392249.a, A038731.P6700874595404502670.a] [A287349, A287349.P3431478221353558214.a]

end A038731

/-! ## A038731.P18390728530090458689

`A290917(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A038731.P18390728530090458689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A290917 (n - 1) + a (n - 1)

end

end A038731.P18390728530090458689

namespace A038731

/-- `A290917(n-1)+a(n-1)` -/
def P18390728530090458689.Spec : Prop :=
  ∀ n, P18390728530090458689.a n = A038731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18390728530090458689.correct : P18390728530090458689.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038731] [A038731.P18390728530090458689.a, A038731.P6700874595404502670.a] [A290917, A290917.P8941503681162220233.a]

end A038731

/-! ## A038731.P13092081015712323684

`record[A134512(A014681(n))]`
-/

namespace A038731.P13092081015712323684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134512 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038731.P13092081015712323684

namespace A038731

/-- `record[A134512(A014681(n))]` -/
def P13092081015712323684.Spec : Prop :=
  ∀ n, P13092081015712323684.a n = A038731 n

end A038731

/-! ## A038731.P15583732506084001570

`A238846(n)-A001906(n)`
-/

namespace A038731.P15583732506084001570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238846 n - A001906 n

end

end A038731.P15583732506084001570

namespace A038731

/-- `A238846(n)-A001906(n)` -/
def P15583732506084001570.Spec : Prop :=
  ∀ n, P15583732506084001570.a n = A038731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15583732506084001570.correct : P15583732506084001570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038731] [A038731.P15583732506084001570.a, A038731.P6700874595404502670.a] [A001906, A001906.P15149022156944616941.a, A238846, A238846.P8140967244062019446.a]

end A038731

/-! ## A038731.P7554142611998437655

`A129722(2*n)+A122367(n)`
-/

namespace A038731.P7554142611998437655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129722 (2 * n) + A122367 n

end

end A038731.P7554142611998437655

namespace A038731

/-- `A129722(2*n)+A122367(n)` -/
def P7554142611998437655.Spec : Prop :=
  ∀ n, P7554142611998437655.a n = A038731 n

end A038731

/-! ## A038731.P7101408499534120272

`A238846(n)+A135994(2*n)`
-/

namespace A038731.P7101408499534120272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238846 n + A135994 (2 * n)

end

end A038731.P7101408499534120272

namespace A038731

/-- `A238846(n)+A135994(2*n)` -/
def P7101408499534120272.Spec : Prop :=
  ∀ n, P7101408499534120272.a n = A038731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7101408499534120272.correct : P7101408499534120272.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038731] [A038731.P7101408499534120272.a, A038731.P6700874595404502670.a] [A135994, A135994.P14363201686144935693.a, A238846, A238846.P8140967244062019446.a]

end A038731

/-! ## A038731.P13876659638837488704

`A238846(n)-A000045(2*n)`
-/

namespace A038731.P13876659638837488704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238846 n - A000045 (2 * n)

end

end A038731.P13876659638837488704

namespace A038731

/-- `A238846(n)-A000045(2*n)` -/
def P13876659638837488704.Spec : Prop :=
  ∀ n, P13876659638837488704.a n = A038731 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13876659638837488704.correct : P13876659638837488704.Spec := by
  sequence_tactic Tactics.window7_closers_references [A038731] [A038731.P13876659638837488704.a, A038731.P6700874595404502670.a] [A000045, A000045.P11838749114346432762.a, A238846, A238846.P8140967244062019446.a]

end A038731

/-! ## A038731.P2171945349205634594

`A238846(n)-A109522(2*n)`
-/

namespace A038731.P2171945349205634594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238846 n - A109522 (2 * n)

end

end A038731.P2171945349205634594

namespace A038731

/-- `A238846(n)-A109522(2*n)` -/
def P2171945349205634594.Spec : Prop :=
  ∀ n, P2171945349205634594.a n = A038731 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2171945349205634594.correct : P2171945349205634594.Spec := by
  sequence_tactic Tactics.window7_closers_references [A038731] [A038731.P2171945349205634594.a, A038731.P6700874595404502670.a] [A109522, A109522.P11227030013933118010.a, A238846, A238846.P8140967244062019446.a]

end A038731

/-! ## A038731.P1927930906007500633

`record[A291241(A006257(n+1)-1)]`
-/

namespace A038731.P1927930906007500633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291241 (A006257 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038731.P1927930906007500633

namespace A038731

/-- `record[A291241(A006257(n+1)-1)]` -/
def P1927930906007500633.Spec : Prop :=
  ∀ n, P1927930906007500633.a n = A038731 n

end A038731

/-! ## A038731.P8021797502530589211

`A121486(n+1)+A121483(n+1)`
-/

namespace A038731.P8021797502530589211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121486 (n + 1) + A121483 (n + 1)

end

end A038731.P8021797502530589211

namespace A038731

/-- `A121486(n+1)+A121483(n+1)` -/
def P8021797502530589211.Spec : Prop :=
  ∀ n, P8021797502530589211.a n = A038731 n

end A038731

/-! ## A038731.P17258110702143945761

`A129720(2*n)+A001519(n+1)`
-/

namespace A038731.P17258110702143945761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129720 (2 * n) + A001519 (n + 1)

end

end A038731.P17258110702143945761

namespace A038731

/-- `A129720(2*n)+A001519(n+1)` -/
def P17258110702143945761.Spec : Prop :=
  ∀ n, P17258110702143945761.a n = A038731 n

end A038731

/-! ## A038731.P2065993327545468875

`A129722(2*n)+A001519(n+1)`
-/

namespace A038731.P2065993327545468875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129722 (2 * n) + A001519 (n + 1)

end

end A038731.P2065993327545468875

namespace A038731

/-- `A129722(2*n)+A001519(n+1)` -/
def P2065993327545468875.Spec : Prop :=
  ∀ n, P2065993327545468875.a n = A038731 n

end A038731

/-! ## A038731.P8678670341393742570

`A129722(2*n)+A094967(2*n)`
-/

namespace A038731.P8678670341393742570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129722 (2 * n) + A094967 (2 * n)

end

end A038731.P8678670341393742570

namespace A038731

/-- `A129722(2*n)+A094967(2*n)` -/
def P8678670341393742570.Spec : Prop :=
  ∀ n, P8678670341393742570.a n = A038731 n

end A038731

/-! ## A038731.P16000822493205200891

`A129722(2*n)+A127968(2*n)`
-/

namespace A038731.P16000822493205200891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129722 (2 * n) + A127968 (2 * n)

end

end A038731.P16000822493205200891

namespace A038731

/-- `A129722(2*n)+A127968(2*n)` -/
def P16000822493205200891.Spec : Prop :=
  ∀ n, P16000822493205200891.a n = A038731 n

end A038731

/-! ## A038731.P17554855659410759641

`A129722(2*n)+A000045(Δ[n²])`
-/

namespace A038731.P17554855659410759641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129722 (2 * n) + A000045 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A038731.P17554855659410759641

namespace A038731

/-- `A129722(2*n)+A000045(Δ[n²])` -/
def P17554855659410759641.Spec : Prop :=
  ∀ n, P17554855659410759641.a n = A038731 n

end A038731

/-!
# A038732: T(n,n-3), array T as in A038730.

The programs for A038732, the canonical program `A038732.P17261607542785657851` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038732 has offset 3).

The definition of A038732 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 237 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A038732.P3636530347147347524

`∑[A038739(2+n)]`
-/

namespace A038732.P3636530347147347524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038739 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038732.P3636530347147347524

namespace A038732

/-- `∑[A038739(2+n)]` -/
def P3636530347147347524.Spec : Prop :=
  ∀ n, P3636530347147347524.a n = A038732 (n + 3)

end A038732

/-! ## A038732.P1348466102076612427

`∑[∑[A038737(2+n)]]`
-/

namespace A038732.P1348466102076612427
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038737 (2 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038732.P1348466102076612427

namespace A038732

/-- `∑[∑[A038737(2+n)]]` -/
def P1348466102076612427.Spec : Prop :=
  ∀ n, P1348466102076612427.a n = A038732 (n + 3)

end A038732

/-! ## A038732.P15974751746538195274

`∑[∑[A099572(2*n)]]`
-/

namespace A038732.P15974751746538195274
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099572 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038732.P15974751746538195274

namespace A038732

/-- `∑[∑[A099572(2*n)]]` -/
def P15974751746538195274.Spec : Prop :=
  ∀ n, P15974751746538195274.a n = A038732 (n + 3)

end A038732

/-! ## A038732.P926673732838338273

`∑[∑[∑[A054452(n+2)]]]`
-/

namespace A038732.P926673732838338273
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054452 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038732.P926673732838338273

namespace A038732

/-- `∑[∑[∑[A054452(n+2)]]]` -/
def P926673732838338273.Spec : Prop :=
  ∀ n, P926673732838338273.a n = A038732 (n + 3)

end A038732

/-! ## A038732.P7783333931340204840

`∑[∑[∑[A099571(2*n)]]]`
-/

namespace A038732.P7783333931340204840
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099571 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038732.P7783333931340204840

namespace A038732

/-- `∑[∑[∑[A099571(2*n)]]]` -/
def P7783333931340204840.Spec : Prop :=
  ∀ n, P7783333931340204840.a n = A038732 (n + 3)

end A038732

/-! ## A038732.P17799581838266833579

`∑[∑[∑[A054451(2*n+1)]]]`
-/

namespace A038732.P17799581838266833579
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054451 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038732.P17799581838266833579

namespace A038732

/-- `∑[∑[∑[A054451(2*n+1)]]]` -/
def P17799581838266833579.Spec : Prop :=
  ∀ n, P17799581838266833579.a n = A038732 (n + 3)

end A038732

/-! ## A038732.P1800453546652718295

`∑[∑[∑[A129696(2*n+1)]]]`
-/

namespace A038732.P1800453546652718295
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129696 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038732.P1800453546652718295

namespace A038732

/-- `∑[∑[∑[A129696(2*n+1)]]]` -/
def P1800453546652718295.Spec : Prop :=
  ∀ n, P1800453546652718295.a n = A038732 (n + 3)

end A038732

/-! ## A038732.P17261607542785657851

`∑[∑[∑[A215004(2*n+1)]]]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A038732

/-- `∑[∑[∑[A215004(2*n+1)]]]` -/
def P17261607542785657851.Spec : Prop :=
  ∀ n, P17261607542785657851.a n = A038732 (n + 3)

theorem P17261607542785657851.correct : P17261607542785657851.Spec := by
  intro n
  simp only [A038732, Nat.add_sub_cancel]

end A038732

/-! ## A038732.P14334717790786696310

`∑[∑[∑[∑[∑[∑[A000045(Δ[n²])]]]]]]`
-/

namespace A038732.P14334717790786696310
noncomputable section

def f7 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f6 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 ((f7 (n + 1) : ℤ) - (f7 n : ℤ)).toNat

def f5 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038732.P14334717790786696310

namespace A038732

/-- `∑[∑[∑[∑[∑[∑[A000045(Δ[n²])]]]]]]` -/
def P14334717790786696310.Spec : Prop :=
  ∀ n, P14334717790786696310.a n = A038732 (n + 3)

end A038732

/-! ## A038732.P9613314406116086568

`∑[∑[∑[∑[∑[A000045(2*(n+1))]]]]]`
-/

namespace A038732.P9613314406116086568
noncomputable section

def f5 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * (n + 1))

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038732.P9613314406116086568

namespace A038732

/-- `∑[∑[∑[∑[∑[A000045(2*(n+1))]]]]]` -/
def P9613314406116086568.Spec : Prop :=
  ∀ n, P9613314406116086568.a n = A038732 (n + 3)

end A038732

/-! ## A038732.P12975361489627126376

`A038740(n+4)-(A038740(n+3)+A038739(n+3))`
-/

namespace A038732.P12975361489627126376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038740 (n + 4) - (A038740 (n + 3) + A038739 (n + 3))

end

end A038732.P12975361489627126376

namespace A038732

/-- `A038740(n+4)-(A038740(n+3)+A038739(n+3))` -/
def P12975361489627126376.Spec : Prop :=
  ∀ n, P12975361489627126376.a n = A038732 (n + 3)

end A038732

/-! ## A038732.P15454915548202337820

`∑{#}[n, C(2*(n+3)-#, #)]`
-/

namespace A038732.P15454915548202337820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose ((2 * (n + 3) : ℤ) - (k : ℤ)).toNat k

end

end A038732.P15454915548202337820

namespace A038732

/-- `∑{#}[n, C(2*(n+3)-#, #)]` -/
def P15454915548202337820.Spec : Prop :=
  ∀ n, (P15454915548202337820.a n : ℤ) = A038732 (n + 3)

end A038732

/-! ## A038732.P8629376167646107296

`A038730(A027379(n+2))`
-/

namespace A038732.P8629376167646107296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038730 (A027379 (n + 2)).toNat

end

end A038732.P8629376167646107296

namespace A038732

/-- `A038730(A027379(n+2))` -/
def P8629376167646107296.Spec : Prop :=
  ∀ n, P8629376167646107296.a n = A038732 (n + 3)

end A038732

/-!
# A038733: T(n,n-4), array T as in A038730.

The programs for A038733, the canonical program `A038733.P8120203808211953143` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038733 has offset 4).

The definition of A038733 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 236 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A038733.P8120203808211953143

`∑[A038740(n+3)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A038733

/-- `∑[A038740(n+3)]` -/
def P8120203808211953143.Spec : Prop :=
  ∀ n, P8120203808211953143.a n = A038733 (n + 4)

theorem P8120203808211953143.correct : P8120203808211953143.Spec := by
  intro n
  simp only [A038733, Nat.add_sub_cancel]

end A038733

/-! ## A038733.P11727983891452033360

`∑[∑[A038732(3+n)]]`
-/

namespace A038733.P11727983891452033360
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038732 (3 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038733.P11727983891452033360

namespace A038733

/-- `∑[∑[A038732(3+n)]]` -/
def P11727983891452033360.Spec : Prop :=
  ∀ n, P11727983891452033360.a n = A038733 (n + 4)

end A038733

/-! ## A038733.P12788997782059123446

`∑[∑[∑[A038739(2+n)]]]`
-/

namespace A038733.P12788997782059123446
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038739 (2 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038733.P12788997782059123446

namespace A038733

/-- `∑[∑[∑[A038739(2+n)]]]` -/
def P12788997782059123446.Spec : Prop :=
  ∀ n, P12788997782059123446.a n = A038733 (n + 4)

end A038733

/-! ## A038733.P11396140026863505184

`∑[∑[∑[A099572(2*n+1)]]]`
-/

namespace A038733.P11396140026863505184
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099572 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038733.P11396140026863505184

namespace A038733

/-- `∑[∑[∑[A099572(2*n+1)]]]` -/
def P11396140026863505184.Spec : Prop :=
  ∀ n, P11396140026863505184.a n = A038733 (n + 4)

end A038733

/-! ## A038733.P7339831689360661952

`A038741(n+5)-(A038741(n+4)+A038740(n+4))`
-/

namespace A038733.P7339831689360661952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038741 (n + 5) - (A038741 (n + 4) + A038740 (n + 4))

end

end A038733.P7339831689360661952

namespace A038733

/-- `A038741(n+5)-(A038741(n+4)+A038740(n+4))` -/
def P7339831689360661952.Spec : Prop :=
  ∀ n, P7339831689360661952.a n = A038733 (n + 4)

end A038733

/-! ## A038733.P6141999590727775804

`∑[∑[A038730(A027379(n+2))]]`
-/

namespace A038733.P6141999590727775804
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038730 (A027379 (n + 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038733.P6141999590727775804

namespace A038733

/-- `∑[∑[A038730(A027379(n+2))]]` -/
def P6141999590727775804.Spec : Prop :=
  ∀ n, P6141999590727775804.a n = A038733 (n + 4)

end A038733

/-! ## A038733.P11896874203682787855

`A038730(Δ[∑[∑[n+4]+3]-n])`
-/

namespace A038733.P11896874203682787855
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038730 (f1 (n + 1) - f1 n).toNat

end

end A038733.P11896874203682787855

namespace A038733

/-- `A038730(Δ[∑[∑[n+4]+3]-n])` -/
def P11896874203682787855.Spec : Prop :=
  ∀ n, P11896874203682787855.a n = A038733 (n + 4)

end A038733

/-! ## A038733.P13413702689827420485

`A099573(A187989(n+1))`
-/

namespace A038733.P13413702689827420485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099573 (A187989 (n + 1)).toNat

end

end A038733.P13413702689827420485

namespace A038733

/-- `A099573(A187989(n+1))` -/
def P13413702689827420485.Spec : Prop :=
  ∀ n, P13413702689827420485.a n = A038733 (n + 4)

end A038733

/-!
# A038734: T(n,n-5), array T as in A038730.

The programs for A038734, the canonical program `A038734.P100886971277656856` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038734 has offset 5).

The definition of A038734 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 235 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A038734.P7932584240784416568

`∑[A038741(4+n)]`
-/

namespace A038734.P7932584240784416568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038741 (4 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038734.P7932584240784416568

namespace A038734

/-- `∑[A038741(4+n)]` -/
def P7932584240784416568.Spec : Prop :=
  ∀ n, P7932584240784416568.a n = A038734 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7932584240784416568.correct : P7932584240784416568.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038734] [A038734.P7932584240784416568.f1, A038734.P7932584240784416568.a, A038734.P100886971277656856.f2, A038734.P100886971277656856.f1, A038734.P100886971277656856.a] [A038733, A038733.P8120203808211953143.f1, A038733.P8120203808211953143.a, A038741, A038741.P16649984910025807284.f1, A038741.P16649984910025807284.a, A038740, A038740.P2812919472864606037.a]

end A038734

/-! ## A038734.P100886971277656856

`∑[∑[A038733(4+n)]]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A038734

/-- `∑[∑[A038733(4+n)]]` -/
def P100886971277656856.Spec : Prop :=
  ∀ n, P100886971277656856.a n = A038734 (n + 5)

theorem P100886971277656856.correct : P100886971277656856.Spec := by
  intro n
  simp only [A038734, Nat.add_sub_cancel]

end A038734

/-! ## A038734.P15054041458570274683

`∑[∑[∑[A038740(n+3)]]]`
-/

namespace A038734.P15054041458570274683
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038740 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038734.P15054041458570274683

namespace A038734

/-- `∑[∑[∑[A038740(n+3)]]]` -/
def P15054041458570274683.Spec : Prop :=
  ∀ n, P15054041458570274683.a n = A038734 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15054041458570274683.correct : P15054041458570274683.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038734] [A038734.P15054041458570274683.f3, A038734.P15054041458570274683.f2, A038734.P15054041458570274683.f1, A038734.P15054041458570274683.a, A038734.P100886971277656856.f2, A038734.P100886971277656856.f1, A038734.P100886971277656856.a] [A038733, A038733.P8120203808211953143.f1, A038733.P8120203808211953143.a, A038740, A038740.P2812919472864606037.a]

end A038734

/-! ## A038734.P12391717855646867472

`A038742(n+6)-(A038742(n+5)+A038741(n+5))`
-/

namespace A038734.P12391717855646867472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038742 (n + 6) - (A038742 (n + 5) + A038741 (n + 5))

end

end A038734.P12391717855646867472

namespace A038734

/-- `A038742(n+6)-(A038742(n+5)+A038741(n+5))` -/
def P12391717855646867472.Spec : Prop :=
  ∀ n, P12391717855646867472.a n = A038734 (n + 5)

end A038734

/-! ## A038734.P16314275095118444347

`A038730(A052905(n+3))`
-/

namespace A038734.P16314275095118444347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038730 (A052905 (n + 3)).toNat

end

end A038734.P16314275095118444347

namespace A038734

/-- `A038730(A052905(n+3))` -/
def P16314275095118444347.Spec : Prop :=
  ∀ n, P16314275095118444347.a n = A038734 (n + 5)

end A038734

/-! ## A038734.P2624103892732610540

`A099573(A187989(n+2)-1)`
-/

namespace A038734.P2624103892732610540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099573 (A187989 (n + 2) - 1).toNat

end

end A038734.P2624103892732610540

namespace A038734

/-- `A099573(A187989(n+2)-1)` -/
def P2624103892732610540.Spec : Prop :=
  ∀ n, P2624103892732610540.a n = A038734 (n + 5)

end A038734

/-!
# A038735: T(n,n-6), array T as in A038730.

The programs for A038735, the canonical program `A038735.P3675330770344052257` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038735 has offset 6).

The definition of A038735 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 234 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A038735.P502076505978459879

`∑[A038742(n+5)]`
-/

namespace A038735.P502076505978459879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038742 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038735.P502076505978459879

namespace A038735

/-- `∑[A038742(n+5)]` -/
def P502076505978459879.Spec : Prop :=
  ∀ n, P502076505978459879.a n = A038735 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P502076505978459879.correct : P502076505978459879.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038735] [A038735.P502076505978459879.f1, A038735.P502076505978459879.a, A038735.P3675330770344052257.f2, A038735.P3675330770344052257.f1, A038735.P3675330770344052257.a] [A038734, A038734.P100886971277656856.f2, A038734.P100886971277656856.f1, A038734.P100886971277656856.a, A038742, A038742.P14985125190710247558.f1, A038742.P14985125190710247558.a, A038733, A038733.P8120203808211953143.f1, A038733.P8120203808211953143.a, A038740, A038740.P2812919472864606037.a]

end A038735

/-! ## A038735.P3675330770344052257

`∑[∑[A038734(n+5)]]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A038735

/-- `∑[∑[A038734(n+5)]]` -/
def P3675330770344052257.Spec : Prop :=
  ∀ n, P3675330770344052257.a n = A038735 (n + 6)

theorem P3675330770344052257.correct : P3675330770344052257.Spec := by
  intro n
  simp only [A038735, Nat.add_sub_cancel]

end A038735

/-! ## A038735.P4877652452905860560

`∑[∑[∑[A038741(4+n)]]]`
-/

namespace A038735.P4877652452905860560
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038741 (4 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038735.P4877652452905860560

namespace A038735

/-- `∑[∑[∑[A038741(4+n)]]]` -/
def P4877652452905860560.Spec : Prop :=
  ∀ n, P4877652452905860560.a n = A038735 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4877652452905860560.correct : P4877652452905860560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038735] [A038735.P4877652452905860560.f3, A038735.P4877652452905860560.f2, A038735.P4877652452905860560.f1, A038735.P4877652452905860560.a, A038735.P3675330770344052257.f2, A038735.P3675330770344052257.f1, A038735.P3675330770344052257.a] [A038734, A038734.P100886971277656856.f2, A038734.P100886971277656856.f1, A038734.P100886971277656856.a, A038741, A038741.P16649984910025807284.f1, A038741.P16649984910025807284.a, A038733, A038733.P8120203808211953143.f1, A038733.P8120203808211953143.a, A038740, A038740.P2812919472864606037.a]

end A038735

/-! ## A038735.P13137787624846435533

`A038743(n+7)-(A038743(n+6)+A038742(n+6))`
-/

namespace A038735.P13137787624846435533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038743 (n + 7) - (A038743 (n + 6) + A038742 (n + 6))

end

end A038735.P13137787624846435533

namespace A038735

/-- `A038743(n+7)-(A038743(n+6)+A038742(n+6))` -/
def P13137787624846435533.Spec : Prop :=
  ∀ n, P13137787624846435533.a n = A038735 (n + 6)

end A038735

/-! ## A038735.P864918925897992211

`A038730(A055999(n+4))`
-/

namespace A038735.P864918925897992211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038730 (A055999 (n + 4)).toNat

end

end A038735.P864918925897992211

namespace A038735

/-- `A038730(A055999(n+4))` -/
def P864918925897992211.Spec : Prop :=
  ∀ n, P864918925897992211.a n = A038735 (n + 6)

end A038735

/-! ## A038735.P4430483287235050923

`∑[∑[A125171(A167487(n+9)+3)]]`
-/

namespace A038735.P4430483287235050923
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125171 (A167487 (n + 9) + 3).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038735.P4430483287235050923

namespace A038735

/-- `∑[∑[A125171(A167487(n+9)+3)]]` -/
def P4430483287235050923.Spec : Prop :=
  ∀ n, P4430483287235050923.a n = A038735 (n + 6)

end A038735

/-! ## A038735.P16837924575639997849

`∑[A294453(A152811(n+5))]`
-/

namespace A038735.P16837924575639997849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294453 (A152811 (n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038735.P16837924575639997849

namespace A038735

/-- `∑[A294453(A152811(n+5))]` -/
def P16837924575639997849.Spec : Prop :=
  ∀ n, P16837924575639997849.a n = A038735 (n + 6)

end A038735

/-!
# A038736: a(n) = T(3*n + 1, n + 1), array T as in A038792.

The programs for A038736, the canonical program `A038736.P17896028195456804111` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038736 has offset 0).

The definition of A038736 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038736.P17896028195456804111

`∑{#}[n, C(4*n-#, #)]`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038736

/-- `∑{#}[n, C(4*n-#, #)]` -/
def P17896028195456804111.Spec : Prop :=
  ∀ n, (P17896028195456804111.a n : ℤ) = A038736 n

theorem P17896028195456804111.correct : P17896028195456804111.Spec := by
  intro n
  simp only [A038736]

end A038736

/-! ## A038736.P9081655539781922742

`A134511(C(4*n+1, 2)+2*n)`
-/

namespace A038736.P9081655539781922742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134511 (Nat.choose (4 * n + 1) 2 + 2 * n)

end

end A038736.P9081655539781922742

namespace A038736

/-- `A134511(C(4*n+1, 2)+2*n)` -/
def P9081655539781922742.Spec : Prop :=
  ∀ n, P9081655539781922742.a n = A038736 n

end A038736

/-! ## A038736.P12457818076949723669

`A010754(4*n)`
-/

namespace A038736.P12457818076949723669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010754 (4 * n)

end

end A038736.P12457818076949723669

namespace A038736

/-- `A010754(4*n)` -/
def P12457818076949723669.Spec : Prop :=
  ∀ n, P12457818076949723669.a n = A038736 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12457818076949723669.correct : P12457818076949723669.Spec := by
  sequence_tactic Tactics.window7_closers_references [A038736] [A038736.P12457818076949723669.a, A038736.P17896028195456804111.f1, A038736.P17896028195456804111.a] [A010754, A010754.P12217417838833922753.f1, A010754.P12217417838833922753.a]

end A038736

/-! ## A038736.P2396784665537347392

`A038730(∑[4*n]+1)`
-/

namespace A038736.P2396784665537347392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038730 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A038736.P2396784665537347392

namespace A038736

/-- `A038730(∑[4*n]+1)` -/
def P2396784665537347392.Spec : Prop :=
  ∀ n, P2396784665537347392.a n = A038736 n

end A038736

/-! ## A038736.P8273008273645307291

`A193667(A022266(n))`
-/

namespace A038736.P8273008273645307291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193667 (A022266 n).toNat

end

end A038736.P8273008273645307291

namespace A038736

/-- `A193667(A022266(n))` -/
def P8273008273645307291.Spec : Prop :=
  ∀ n, P8273008273645307291.a n = A038736 n

end A038736

/-!
# A038737: T(n,n-2), array T as in A038792.

The programs for A038737, the canonical program `A038737.P17015178103703654725` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038737 has offset 2).

The definition of A038737 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038737.P17015178103703654725

`ogf(1/(1-6x+13x^2-13x^3+6x^4-x^5))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038737

/-- `ogf(1/(1-6x+13x^2-13x^3+6x^4-x^5))` -/
def P17015178103703654725.Spec : Prop :=
  ∀ n, P17015178103703654725.a n = A038737 (n + 2)

theorem P17015178103703654725.correct : P17015178103703654725.Spec := by
  intro n
  simp only [A038737, Nat.add_sub_cancel]

end A038737

/-! ## A038737.P15127857067250414564

`∑{#}[n+2, C(n+4, #+3)*A000045(#)]`
-/

namespace A038737.P15127857067250414564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 4) (k + 3) : ℤ) * A000045 k

end

end A038737.P15127857067250414564

namespace A038737

/-- `∑{#}[n+2, C(n+4, #+3)*A000045(#)]` -/
def P15127857067250414564.Spec : Prop :=
  ∀ n, P15127857067250414564.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P8916033151011013333

`∑[∑[∑[ogf(1/(1-3x+x^2))]]]`
-/

namespace A038737.P8916033151011013333
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -3, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038737.P8916033151011013333

namespace A038737

/-- `∑[∑[∑[ogf(1/(1-3x+x^2))]]]` -/
def P8916033151011013333.Spec : Prop :=
  ∀ n, P8916033151011013333.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P18249357069831153038

`∑[∑[∑[ceil(ϕ²*a(n-1))]]]` with `a(0)=1`
-/

namespace A038737.P18249357069831153038
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f3 =>
  ⌈Real.goldenRatio ^ 2 * (f3 (n - 1) : ℝ)⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038737.P18249357069831153038

namespace A038737

/-- `∑[∑[∑[ceil(ϕ²*a(n-1))]]]` -/
def P18249357069831153038.Spec : Prop :=
  ∀ n, P18249357069831153038.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P18238425991282127535

`∑[∑[floor(ϕ²*a(n-1))+2]]` with `a(0)=1`
-/

namespace A038737.P18238425991282127535
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  ⌊Real.goldenRatio ^ 2 * (f2 (n - 1) : ℝ)⌋ + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038737.P18238425991282127535

namespace A038737

/-- `∑[∑[floor(ϕ²*a(n-1))+2]]` -/
def P18238425991282127535.Spec : Prop :=
  ∀ n, P18238425991282127535.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P9311207257525753904

`∑[∑[∑[3*a(n-1)-a(n-2)]]]` with `a(0)=1, a(1)=3`
-/

namespace A038737.P9311207257525753904
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f3 =>
  3 * f3 (n - 1) - f3 (n - 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038737.P9311207257525753904

namespace A038737

/-- `∑[∑[∑[3*a(n-1)-a(n-2)]]]` -/
def P9311207257525753904.Spec : Prop :=
  ∀ n, P9311207257525753904.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P14650897363296869268

`A099572(2*n)`
-/

namespace A038737.P14650897363296869268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099572 (2 * n)

end

end A038737.P14650897363296869268

namespace A038737

/-- `A099572(2*n)` -/
def P14650897363296869268.Spec : Prop :=
  ∀ n, P14650897363296869268.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P15113563106018614991

`A099571(Δ[n²])`
-/

namespace A038737.P15113563106018614991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099571 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A038737.P15113563106018614991

namespace A038737

/-- `A099571(Δ[n²])` -/
def P15113563106018614991.Spec : Prop :=
  ∀ n, P15113563106018614991.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P9339907770348614434

`∑[A054452(n+2)]`
-/

namespace A038737.P9339907770348614434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054452 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038737.P9339907770348614434

namespace A038737

/-- `∑[A054452(n+2)]` -/
def P9339907770348614434.Spec : Prop :=
  ∀ n, P9339907770348614434.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P7135992805951915255

`∑[A099571(2*n)]`
-/

namespace A038737.P7135992805951915255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099571 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038737.P7135992805951915255

namespace A038737

/-- `∑[A099571(2*n)]` -/
def P7135992805951915255.Spec : Prop :=
  ∀ n, P7135992805951915255.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P1835427592843917016

`∑[∑[A027941(n+1)]]`
-/

namespace A038737.P1835427592843917016
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027941 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038737.P1835427592843917016

namespace A038737

/-- `∑[∑[A027941(n+1)]]` -/
def P1835427592843917016.Spec : Prop :=
  ∀ n, P1835427592843917016.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P521177727148297823

`∑[∑[A048575(n)-1]]`
-/

namespace A038737.P521177727148297823
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048575 n - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038737.P521177727148297823

namespace A038737

/-- `∑[∑[A048575(n)-1]]` -/
def P521177727148297823.Spec : Prop :=
  ∀ n, P521177727148297823.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P9671176624572178728

`∑[∑[A293064(n+3)]]`
-/

namespace A038737.P9671176624572178728
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293064 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038737.P9671176624572178728

namespace A038737

/-- `∑[∑[A293064(n+3)]]` -/
def P9671176624572178728.Spec : Prop :=
  ∀ n, P9671176624572178728.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P14638395587506256460

`∑[∑[A054451(2*n)]]`
-/

namespace A038737.P14638395587506256460
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054451 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038737.P14638395587506256460

namespace A038737

/-- `∑[∑[A054451(2*n)]]` -/
def P14638395587506256460.Spec : Prop :=
  ∀ n, P14638395587506256460.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P14562188519920418405

`∑[A114185(n+2)+1]`
-/

namespace A038737.P14562188519920418405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114185 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038737.P14562188519920418405

namespace A038737

/-- `∑[A114185(n+2)+1]` -/
def P14562188519920418405.Spec : Prop :=
  ∀ n, P14562188519920418405.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P5357354072518832221

`∑[A129696(2*n+1)]`
-/

namespace A038737.P5357354072518832221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129696 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038737.P5357354072518832221

namespace A038737

/-- `∑[A129696(2*n+1)]` -/
def P5357354072518832221.Spec : Prop :=
  ∀ n, P5357354072518832221.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P12830752426884856832

`∑[A215004(2*n+1)]`
-/

namespace A038737.P12830752426884856832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215004 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038737.P12830752426884856832

namespace A038737

/-- `∑[A215004(2*n+1)]` -/
def P12830752426884856832.Spec : Prop :=
  ∀ n, P12830752426884856832.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P4958828960105161468

`∑[A213043(2*n+3)]`
-/

namespace A038737.P4958828960105161468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213043 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038737.P4958828960105161468

namespace A038737

/-- `∑[A213043(2*n+3)]` -/
def P4958828960105161468.Spec : Prop :=
  ∀ n, P4958828960105161468.a n = A038737 (n + 2)

end A038737

/-! ## A038737.P16641811333940856780

`A027937(n+1)-∑[n]`
-/

namespace A038737.P16641811333940856780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027937 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A038737.P16641811333940856780

namespace A038737

/-- `A027937(n+1)-∑[n]` -/
def P16641811333940856780.Spec : Prop :=
  ∀ n, P16641811333940856780.a n = A038737 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16641811333940856780.correct : P16641811333940856780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038737] [A038737.P16641811333940856780.f1, A038737.P16641811333940856780.a, A038737.P17015178103703654725.a] [A027937, A027937.P10977973690695847010.a]

end A038737

/-! ## A038737.P12937046593486848201

`∑[∑[A052952(2*n+1)]]`
-/

namespace A038737.P12937046593486848201
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052952 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038737.P12937046593486848201

namespace A038737

/-- `∑[∑[A052952(2*n+1)]]` -/
def P12937046593486848201.Spec : Prop :=
  ∀ n, P12937046593486848201.a n = A038737 (n + 2)

end A038737

/-!
# A038738: Path-counting array T(i,j) obtained from array t in A038792 by T(i,j)=t(2i+1,j).

The programs for A038738, the canonical program `A038738.P4151614364816857211` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038738 has offset 1).

The definition of A038738 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A038738.P4151614364816857211

`A038730(1+n)+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A038738

/-- `A038730(1+n)+T(n-1,k-1)` -/
def P4151614364816857211.Spec : Prop :=
  ∀ n, P4151614364816857211.a n = A038738 (n + 1)

theorem P4151614364816857211.correct : P4151614364816857211.Spec := by
  intro n
  simp only [A038738, Nat.add_sub_cancel]

end A038738

/-! ## A038738.P5099419802479976517

`A294453(A341706(gcd(n, A198954(n))))`
-/

namespace A038738.P5099419802479976517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294453 (A341706 (Int.gcd (n : ℤ) (A198954 n))).toNat

end

end A038738.P5099419802479976517

namespace A038738

/-- `A294453(A341706(gcd(n, A198954(n))))` -/
def P5099419802479976517.Spec : Prop :=
  ∀ n, P5099419802479976517.a n = A038738 (n + 1)

end A038738

/-! ## A038738.P1938656911953893094

`A099573(A185869(1+n))`
-/

namespace A038738.P1938656911953893094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099573 (A185869 (1 + n)).toNat

end

end A038738.P1938656911953893094

namespace A038738

/-- `A099573(A185869(1+n))` -/
def P1938656911953893094.Spec : Prop :=
  ∀ n, P1938656911953893094.a n = A038738 (n + 1)

end A038738

/-! ## A038738.P12247613779950027494

`A038792(A341706(1+n))`
-/

namespace A038738.P12247613779950027494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038792 (A341706 (1 + n)).toNat

end

end A038738.P12247613779950027494

namespace A038738

/-- `A038792(A341706(1+n))` -/
def P12247613779950027494.Spec : Prop :=
  ∀ n, P12247613779950027494.a n = A038738 (n + 1)

end A038738

/-! ## A038738.P4385847594357085474

`A294453(A341706(n+1)-1)`
-/

namespace A038738.P4385847594357085474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294453 (A341706 (n + 1) - 1).toNat

end

end A038738.P4385847594357085474

namespace A038738

/-- `A294453(A341706(n+1)-1)` -/
def P4385847594357085474.Spec : Prop :=
  ∀ n, P4385847594357085474.a n = A038738 (n + 1)

end A038738

/-! ## A038738.P8927269041285494365

`A134511(A038722(A038722(n+1)+A016789(n)))`
-/

namespace A038738.P8927269041285494365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134511 (A038722 (A038722 (n + 1) + A016789 n).toNat).toNat

end

end A038738.P8927269041285494365

namespace A038738

/-- `A134511(A038722(A038722(n+1)+A016789(n)))` -/
def P8927269041285494365.Spec : Prop :=
  ∀ n, P8927269041285494365.a n = A038738 (n + 1)

end A038738

/-!
# A038739: T(n,n-2), array T as in A038738.

The programs for A038739, the canonical program `A038739.P9265179239238825040` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038739 has offset 2).

The definition of A038739 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038739.P9265179239238825040

`∑{#}[n+2, C(n+5, #+4)*A000045(#)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A038739

/-- `∑{#}[n+2, C(n+5, #+4)*A000045(#)]` -/
def P9265179239238825040.Spec : Prop :=
  ∀ n, P9265179239238825040.a n = A038739 (n + 2)

theorem P9265179239238825040.correct : P9265179239238825040.Spec := by
  intro n
  simp only [A038739, Nat.add_sub_cancel]

end A038739

/-! ## A038739.P10901802198868359841

`∑[∑[∑[∑[ogf(1/(1-3x+x^2))]]]]`
-/

namespace A038739.P10901802198868359841
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -3, 1] n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P10901802198868359841

namespace A038739

/-- `∑[∑[∑[∑[ogf(1/(1-3x+x^2))]]]]` -/
def P10901802198868359841.Spec : Prop :=
  ∀ n, P10901802198868359841.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P1098709427408684239

`∑[∑[∑[∑[ceil(ϕ²*a(n-1))]]]]` with `a(0)=1`
-/

namespace A038739.P1098709427408684239
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f4 =>
  ⌈Real.goldenRatio ^ 2 * (f4 (n - 1) : ℝ)⌉

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P1098709427408684239

namespace A038739

/-- `∑[∑[∑[∑[ceil(ϕ²*a(n-1))]]]]` -/
def P1098709427408684239.Spec : Prop :=
  ∀ n, P1098709427408684239.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P9724049840385697224

`∑[∑[∑[∑[round(ϕ²*a(n-1))]]]]` with `a(0)=1`
-/

namespace A038739.P9724049840385697224
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f4 =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 * (f4 (n - 1) : ℝ))

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P9724049840385697224

namespace A038739

/-- `∑[∑[∑[∑[round(ϕ²*a(n-1))]]]]` -/
def P9724049840385697224.Spec : Prop :=
  ∀ n, P9724049840385697224.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P12917154288506719563

`∑[∑[∑[∑[3*a(n-1)-a(n-2)]]]]` with `a(0)=1, a(1)=3`
-/

namespace A038739.P12917154288506719563
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f4 =>
  3 * f4 (n - 1) - f4 (n - 2)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P12917154288506719563

namespace A038739

/-- `∑[∑[∑[∑[3*a(n-1)-a(n-2)]]]]` -/
def P12917154288506719563.Spec : Prop :=
  ∀ n, P12917154288506719563.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P6839257470864678222

`A099572(Δ[n²])`
-/

namespace A038739.P6839257470864678222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099572 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A038739.P6839257470864678222

namespace A038739

/-- `A099572(Δ[n²])` -/
def P6839257470864678222.Spec : Prop :=
  ∀ n, P6839257470864678222.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P15850199878349910071

`∑[A038737(n+2)]`
-/

namespace A038739.P15850199878349910071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038737 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P15850199878349910071

namespace A038739

/-- `∑[A038737(n+2)]` -/
def P15850199878349910071.Spec : Prop :=
  ∀ n, P15850199878349910071.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P11397432427697252545

`∑[A099572(2*n)]`
-/

namespace A038739.P11397432427697252545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099572 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P11397432427697252545

namespace A038739

/-- `∑[A099572(2*n)]` -/
def P11397432427697252545.Spec : Prop :=
  ∀ n, P11397432427697252545.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P8065069696574922270

`∑[∑[A054452(n+2)]]`
-/

namespace A038739.P8065069696574922270
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054452 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P8065069696574922270

namespace A038739

/-- `∑[∑[A054452(n+2)]]` -/
def P8065069696574922270.Spec : Prop :=
  ∀ n, P8065069696574922270.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P17749060009671011286

`∑[∑[A099571(2*n)]]`
-/

namespace A038739.P17749060009671011286
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099571 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P17749060009671011286

namespace A038739

/-- `∑[∑[A099571(2*n)]]` -/
def P17749060009671011286.Spec : Prop :=
  ∀ n, P17749060009671011286.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P14106763995762631935

`∑[∑[∑[A027941(n+1)]]]`
-/

namespace A038739.P14106763995762631935
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027941 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P14106763995762631935

namespace A038739

/-- `∑[∑[∑[A027941(n+1)]]]` -/
def P14106763995762631935.Spec : Prop :=
  ∀ n, P14106763995762631935.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P18207266765203025117

`∑[∑[∑[A293064(n+3)]]]`
-/

namespace A038739.P18207266765203025117
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293064 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P18207266765203025117

namespace A038739

/-- `∑[∑[∑[A293064(n+3)]]]` -/
def P18207266765203025117.Spec : Prop :=
  ∀ n, P18207266765203025117.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P1369430691588679527

`∑[∑[∑[A054451(2*n)]]]`
-/

namespace A038739.P1369430691588679527
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054451 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P1369430691588679527

namespace A038739

/-- `∑[∑[∑[A054451(2*n)]]]` -/
def P1369430691588679527.Spec : Prop :=
  ∀ n, P1369430691588679527.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P2908629162916431671

`∑[∑[A114185(n+2)+1]]`
-/

namespace A038739.P2908629162916431671
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114185 (n + 2) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P2908629162916431671

namespace A038739

/-- `∑[∑[A114185(n+2)+1]]` -/
def P2908629162916431671.Spec : Prop :=
  ∀ n, P2908629162916431671.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P12026263166815163085

`∑[∑[A129696(2*n+1)]]`
-/

namespace A038739.P12026263166815163085
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129696 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P12026263166815163085

namespace A038739

/-- `∑[∑[A129696(2*n+1)]]` -/
def P12026263166815163085.Spec : Prop :=
  ∀ n, P12026263166815163085.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P1458319536707306956

`∑[∑[A215004(2*n+1)]]`
-/

namespace A038739.P1458319536707306956
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215004 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P1458319536707306956

namespace A038739

/-- `∑[∑[A215004(2*n+1)]]` -/
def P1458319536707306956.Spec : Prop :=
  ∀ n, P1458319536707306956.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P6562460679741390346

`∑[A027937(n+1)-∑[n]]`
-/

namespace A038739.P6562460679741390346
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027937 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P6562460679741390346

namespace A038739

/-- `∑[A027937(n+1)-∑[n]]` -/
def P6562460679741390346.Spec : Prop :=
  ∀ n, P6562460679741390346.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P12359148722229103221

`∑[∑[∑[A052952(2*n+1)]]]`
-/

namespace A038739.P12359148722229103221
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052952 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P12359148722229103221

namespace A038739

/-- `∑[∑[∑[A052952(2*n+1)]]]` -/
def P12359148722229103221.Spec : Prop :=
  ∀ n, P12359148722229103221.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P5079473602120051327

`∑[∑[∑[A000071(2*n+3)]]]`
-/

namespace A038739.P5079473602120051327
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P5079473602120051327

namespace A038739

/-- `∑[∑[∑[A000071(2*n+3)]]]` -/
def P5079473602120051327.Spec : Prop :=
  ∀ n, P5079473602120051327.a n = A038739 (n + 2)

end A038739

/-! ## A038739.P8151973055588933009

`∑[∑[∑[∑[A000045(2*(n+1))]]]]`
-/

namespace A038739.P8151973055588933009
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * (n + 1))

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038739.P8151973055588933009

namespace A038739

/-- `∑[∑[∑[∑[A000045(2*(n+1))]]]]` -/
def P8151973055588933009.Spec : Prop :=
  ∀ n, P8151973055588933009.a n = A038739 (n + 2)

end A038739

/-!
# A038740: a(n) = T(n,n-3), array T as in A038738.

The programs for A038740, the canonical program `A038740.P2812919472864606037` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038740 has offset 3).

The definition of A038740 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038740.P2812919472864606037

`ogf(1/(1-9x+34x^2-71x^3+90x^4-71x^5+34x^6-9x^7+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038740

/-- `ogf(1/(1-9x+34x^2-71x^3+90x^4-71x^5+34x^6-9x^7+x^8))` -/
def P2812919472864606037.Spec : Prop :=
  ∀ n, P2812919472864606037.a n = A038740 (n + 3)

theorem P2812919472864606037.correct : P2812919472864606037.Spec := by
  intro n
  simp only [A038740, Nat.add_sub_cancel]

end A038740

/-! ## A038740.P3635080967240192653

`∑[A038732(3+n)]`
-/

namespace A038740.P3635080967240192653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038732 (3 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038740.P3635080967240192653

namespace A038740

/-- `∑[A038732(3+n)]` -/
def P3635080967240192653.Spec : Prop :=
  ∀ n, P3635080967240192653.a n = A038740 (n + 3)

end A038740

/-! ## A038740.P13477462418180337627

`∑[∑[A038739(2+n)]]`
-/

namespace A038740.P13477462418180337627
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038739 (2 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038740.P13477462418180337627

namespace A038740

/-- `∑[∑[A038739(2+n)]]` -/
def P13477462418180337627.Spec : Prop :=
  ∀ n, P13477462418180337627.a n = A038740 (n + 3)

end A038740

/-! ## A038740.P12916274078967028555

`∑[∑[∑[A038737(n+2)]]]`
-/

namespace A038740.P12916274078967028555
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038737 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038740.P12916274078967028555

namespace A038740

/-- `∑[∑[∑[A038737(n+2)]]]` -/
def P12916274078967028555.Spec : Prop :=
  ∀ n, P12916274078967028555.a n = A038740 (n + 3)

end A038740

/-! ## A038740.P12052084149509470043

`∑[∑[∑[A099572(2*n)]]]`
-/

namespace A038740.P12052084149509470043
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099572 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038740.P12052084149509470043

namespace A038740

/-- `∑[∑[∑[A099572(2*n)]]]` -/
def P12052084149509470043.Spec : Prop :=
  ∀ n, P12052084149509470043.a n = A038740 (n + 3)

end A038740

/-! ## A038740.P17469860524927578511

`∑[∑[∑[A099571(2*n+1)]]]`
-/

namespace A038740.P17469860524927578511
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099571 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038740.P17469860524927578511

namespace A038740

/-- `∑[∑[∑[A099571(2*n+1)]]]` -/
def P17469860524927578511.Spec : Prop :=
  ∀ n, P17469860524927578511.a n = A038740 (n + 3)

end A038740

/-! ## A038740.P16544168374627100389

`∑[∑[∑[∑[∑[∑[A000045(2*(n+1))]]]]]]`
-/

namespace A038740.P16544168374627100389
noncomputable section

def f6 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * (n + 1))

def f5 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038740.P16544168374627100389

namespace A038740

/-- `∑[∑[∑[∑[∑[∑[A000045(2*(n+1))]]]]]]` -/
def P16544168374627100389.Spec : Prop :=
  ∀ n, P16544168374627100389.a n = A038740 (n + 3)

end A038740

/-! ## A038740.P8011930436775266118

`A038733(n+5)-(A038733(n+4)+A038732(n+4))`
-/

namespace A038740.P8011930436775266118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038733 (n + 5) - (A038733 (n + 4) + A038732 (n + 4))

end

end A038740.P8011930436775266118

namespace A038740

/-- `A038733(n+5)-(A038733(n+4)+A038732(n+4))` -/
def P8011930436775266118.Spec : Prop :=
  ∀ n, P8011930436775266118.a n = A038740 (n + 3)

end A038740

/-! ## A038740.P11197456128161043324

`∑{#}[n, C(2*(n+3)-#+1, #)]`
-/

namespace A038740.P11197456128161043324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose ((2 * (n + 3) : ℤ) - (k : ℤ) + 1).toNat k

end

end A038740.P11197456128161043324

namespace A038740

/-- `∑{#}[n, C(2*(n+3)-#+1, #)]` -/
def P11197456128161043324.Spec : Prop :=
  ∀ n, (P11197456128161043324.a n : ℤ) = A038740 (n + 3)

end A038740

/-! ## A038740.P10980539896826132620

`∑[A038730(A027379(n+2))]`
-/

namespace A038740.P10980539896826132620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038730 (A027379 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038740.P10980539896826132620

namespace A038740

/-- `∑[A038730(A027379(n+2))]` -/
def P10980539896826132620.Spec : Prop :=
  ∀ n, P10980539896826132620.a n = A038740 (n + 3)

end A038740

/-! ## A038740.P2193381403984139142

`∑[A038730(A052905(n+1)+2)]`
-/

namespace A038740.P2193381403984139142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038730 (A052905 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038740.P2193381403984139142

namespace A038740

/-- `∑[A038730(A052905(n+1)+2)]` -/
def P2193381403984139142.Spec : Prop :=
  ∀ n, P2193381403984139142.a n = A038740 (n + 3)

end A038740

/-! ## A038740.P4205368785898797337

`A038738(A000096(n+2)+n+2)`
-/

namespace A038740.P4205368785898797337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038738 (A000096 (n + 2) + (n + 2 : ℤ)).toNat

end

end A038740.P4205368785898797337

namespace A038740

/-- `A038738(A000096(n+2)+n+2)` -/
def P4205368785898797337.Spec : Prop :=
  ∀ n, P4205368785898797337.a n = A038740 (n + 3)

end A038740

/-!
# A038741: T(n,n-4), array T as in A038738.

The programs for A038741, the canonical program `A038741.P16649984910025807284` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038741 has offset 4).

The definition of A038741 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 236 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A038741.P16649984910025807284

`∑[A038733(4+n)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A038741

/-- `∑[A038733(4+n)]` -/
def P16649984910025807284.Spec : Prop :=
  ∀ n, P16649984910025807284.a n = A038741 (n + 4)

theorem P16649984910025807284.correct : P16649984910025807284.Spec := by
  intro n
  simp only [A038741, Nat.add_sub_cancel]

end A038741

/-! ## A038741.P9049571027492429430

`∑[∑[A038740(n+3)]]`
-/

namespace A038741.P9049571027492429430
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038740 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038741.P9049571027492429430

namespace A038741

/-- `∑[∑[A038740(n+3)]]` -/
def P9049571027492429430.Spec : Prop :=
  ∀ n, P9049571027492429430.a n = A038741 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9049571027492429430.correct : P9049571027492429430.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038741] [A038741.P9049571027492429430.f2, A038741.P9049571027492429430.f1, A038741.P9049571027492429430.a, A038741.P16649984910025807284.f1, A038741.P16649984910025807284.a] [A038733, A038733.P8120203808211953143.f1, A038733.P8120203808211953143.a, A038740, A038740.P2812919472864606037.a]

end A038741

/-! ## A038741.P13792109465073536874

`∑[∑[∑[A038732(3+n)]]]`
-/

namespace A038741.P13792109465073536874
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038732 (3 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038741.P13792109465073536874

namespace A038741

/-- `∑[∑[∑[A038732(3+n)]]]` -/
def P13792109465073536874.Spec : Prop :=
  ∀ n, P13792109465073536874.a n = A038741 (n + 4)

end A038741

/-! ## A038741.P5111286185799134069

`A038733(n+4)+a(n-1)` with `a(0)=1`
-/

namespace A038741.P5111286185799134069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A038733 (n + 4) + a (n - 1)

end

end A038741.P5111286185799134069

namespace A038741

/-- `A038733(n+4)+a(n-1)` -/
def P5111286185799134069.Spec : Prop :=
  ∀ n, P5111286185799134069.a n = A038741 (n + 4)

end A038741

/-! ## A038741.P5319340413025135930

`A038734(n+6)-(A038734(n+5)+A038733(n+5))`
-/

namespace A038741.P5319340413025135930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038734 (n + 6) - (A038734 (n + 5) + A038733 (n + 5))

end

end A038741.P5319340413025135930

namespace A038741

/-- `A038734(n+6)-(A038734(n+5)+A038733(n+5))` -/
def P5319340413025135930.Spec : Prop :=
  ∀ n, P5319340413025135930.a n = A038741 (n + 4)

end A038741

/-! ## A038741.P6159836495762070771

`∑[A038730(A046691(n+3))]`
-/

namespace A038741.P6159836495762070771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038730 (A046691 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038741.P6159836495762070771

namespace A038741

/-- `∑[A038730(A046691(n+3))]` -/
def P6159836495762070771.Spec : Prop :=
  ∀ n, P6159836495762070771.a n = A038741 (n + 4)

end A038741

/-! ## A038741.P2231384546103282243

`A125171(A000096(n+8)+10)`
-/

namespace A038741.P2231384546103282243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125171 (A000096 (n + 8) + 10).toNat

end

end A038741.P2231384546103282243

namespace A038741

/-- `A125171(A000096(n+8)+10)` -/
def P2231384546103282243.Spec : Prop :=
  ∀ n, P2231384546103282243.a n = A038741 (n + 4)

end A038741

/-!
# A038742: T(n,n-5), array T as in A038738.

The programs for A038742, the canonical program `A038742.P14985125190710247558` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038742 has offset 5).

The definition of A038742 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 235 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A038742.P14985125190710247558

`∑[A038734(5+n)]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A038742

/-- `∑[A038734(5+n)]` -/
def P14985125190710247558.Spec : Prop :=
  ∀ n, P14985125190710247558.a n = A038742 (n + 5)

theorem P14985125190710247558.correct : P14985125190710247558.Spec := by
  intro n
  simp only [A038742, Nat.add_sub_cancel]

end A038742

/-! ## A038742.P11931536139738753342

`∑[∑[A038741(n+4)]]`
-/

namespace A038742.P11931536139738753342
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038741 (n + 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038742.P11931536139738753342

namespace A038742

/-- `∑[∑[A038741(n+4)]]` -/
def P11931536139738753342.Spec : Prop :=
  ∀ n, P11931536139738753342.a n = A038742 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11931536139738753342.correct : P11931536139738753342.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038742] [A038742.P11931536139738753342.f2, A038742.P11931536139738753342.f1, A038742.P11931536139738753342.a, A038742.P14985125190710247558.f1, A038742.P14985125190710247558.a] [A038734, A038734.P100886971277656856.f2, A038734.P100886971277656856.f1, A038734.P100886971277656856.a, A038741, A038741.P16649984910025807284.f1, A038741.P16649984910025807284.a, A038733, A038733.P8120203808211953143.f1, A038733.P8120203808211953143.a, A038740, A038740.P2812919472864606037.a]

end A038742

/-! ## A038742.P6763468889302768106

`∑[∑[∑[A038733(4+n)]]]`
-/

namespace A038742.P6763468889302768106
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038733 (4 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038742.P6763468889302768106

namespace A038742

/-- `∑[∑[∑[A038733(4+n)]]]` -/
def P6763468889302768106.Spec : Prop :=
  ∀ n, P6763468889302768106.a n = A038742 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6763468889302768106.correct : P6763468889302768106.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038742] [A038742.P6763468889302768106.f3, A038742.P6763468889302768106.f2, A038742.P6763468889302768106.f1, A038742.P6763468889302768106.a, A038742.P14985125190710247558.f1, A038742.P14985125190710247558.a] [A038733, A038733.P8120203808211953143.f1, A038733.P8120203808211953143.a, A038734, A038734.P100886971277656856.f2, A038734.P100886971277656856.f1, A038734.P100886971277656856.a, A038740, A038740.P2812919472864606037.a]

end A038742

/-! ## A038742.P9065897508267145410

`A038734(n+5)+a(n-1)` with `a(0)=1`
-/

namespace A038742.P9065897508267145410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A038734 (n + 5) + a (n - 1)

end

end A038742.P9065897508267145410

namespace A038742

/-- `A038734(n+5)+a(n-1)` -/
def P9065897508267145410.Spec : Prop :=
  ∀ n, P9065897508267145410.a n = A038742 (n + 5)

end A038742

/-! ## A038742.P11108427998582813520

`A038735(n+7)-(A038735(n+6)+A038734(n+6))`
-/

namespace A038742.P11108427998582813520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038735 (n + 7) - (A038735 (n + 6) + A038734 (n + 6))

end

end A038742.P11108427998582813520

namespace A038742

/-- `A038735(n+7)-(A038735(n+6)+A038734(n+6))` -/
def P11108427998582813520.Spec : Prop :=
  ∀ n, P11108427998582813520.a n = A038742 (n + 5)

end A038742

/-! ## A038742.P15444479518747417157

`∑[A038730(A052905(n+3))]`
-/

namespace A038742.P15444479518747417157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038730 (A052905 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038742.P15444479518747417157

namespace A038742

/-- `∑[A038730(A052905(n+3))]` -/
def P15444479518747417157.Spec : Prop :=
  ∀ n, P15444479518747417157.a n = A038742 (n + 5)

end A038742

/-! ## A038742.P14574705272764078252

`∑[A038730(2*(n+1)+A000096(n+3)+5)]`
-/

namespace A038742.P14574705272764078252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038730 ((2 * (n + 1) : ℤ) + (A000096 (n + 3) + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038742.P14574705272764078252

namespace A038742

/-- `∑[A038730(2*(n+1)+A000096(n+3)+5)]` -/
def P14574705272764078252.Spec : Prop :=
  ∀ n, P14574705272764078252.a n = A038742 (n + 5)

end A038742

/-! ## A038742.P9164730731036423008

`A038738(Δ[A055831(5+n)])`
-/

namespace A038742.P9164730731036423008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055831 (5 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038738 (f1 (n + 1) - f1 n).toNat

end

end A038742.P9164730731036423008

namespace A038742

/-- `A038738(Δ[A055831(5+n)])` -/
def P9164730731036423008.Spec : Prop :=
  ∀ n, P9164730731036423008.a n = A038742 (n + 5)

end A038742

/-! ## A038742.P13150770400156060730

`record[A134511(A055998(n)+14)]`
-/

namespace A038742.P13150770400156060730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134511 (A055998 n + 14).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038742.P13150770400156060730

namespace A038742

/-- `record[A134511(A055998(n)+14)]` -/
def P13150770400156060730.Spec : Prop :=
  ∀ n, P13150770400156060730.a n = A038742 (n + 5)

end A038742

/-!
# A038743: T(n,n-6), array T as in A038738.

The programs for A038743, the canonical program `A038743.P9627818471373104012` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038743 has offset 6).

The definition of A038743 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 234 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A038743.P9627818471373104012

`∑[A038735(n+6)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A038743

/-- `∑[A038735(n+6)]` -/
def P9627818471373104012.Spec : Prop :=
  ∀ n, P9627818471373104012.a n = A038743 (n + 6)

theorem P9627818471373104012.correct : P9627818471373104012.Spec := by
  intro n
  simp only [A038743, Nat.add_sub_cancel]

end A038743

/-! ## A038743.P1404979537533209996

`∑[∑[A038742(5+n)]]`
-/

namespace A038743.P1404979537533209996
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038742 (5 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038743.P1404979537533209996

namespace A038743

/-- `∑[∑[A038742(5+n)]]` -/
def P1404979537533209996.Spec : Prop :=
  ∀ n, P1404979537533209996.a n = A038743 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1404979537533209996.correct : P1404979537533209996.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038743] [A038743.P1404979537533209996.f2, A038743.P1404979537533209996.f1, A038743.P1404979537533209996.a, A038743.P9627818471373104012.f1, A038743.P9627818471373104012.a] [A038735, A038735.P3675330770344052257.f2, A038735.P3675330770344052257.f1, A038735.P3675330770344052257.a, A038742, A038742.P14985125190710247558.f1, A038742.P14985125190710247558.a, A038734, A038734.P100886971277656856.f2, A038734.P100886971277656856.f1, A038734.P100886971277656856.a, A038733, A038733.P8120203808211953143.f1, A038733.P8120203808211953143.a, A038740, A038740.P2812919472864606037.a]

end A038743

/-! ## A038743.P10483491024833975956

`∑[∑[∑[A038734(5+n)]]]`
-/

namespace A038743.P10483491024833975956
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038734 (5 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038743.P10483491024833975956

namespace A038743

/-- `∑[∑[∑[A038734(5+n)]]]` -/
def P10483491024833975956.Spec : Prop :=
  ∀ n, P10483491024833975956.a n = A038743 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10483491024833975956.correct : P10483491024833975956.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038743] [A038743.P10483491024833975956.f3, A038743.P10483491024833975956.f2, A038743.P10483491024833975956.f1, A038743.P10483491024833975956.a, A038743.P9627818471373104012.f1, A038743.P9627818471373104012.a] [A038734, A038734.P100886971277656856.f2, A038734.P100886971277656856.f1, A038734.P100886971277656856.a, A038735, A038735.P3675330770344052257.f2, A038735.P3675330770344052257.f1, A038735.P3675330770344052257.a, A038733, A038733.P8120203808211953143.f1, A038733.P8120203808211953143.a, A038740, A038740.P2812919472864606037.a]

end A038743

/-! ## A038743.P13989924999700060030

`∑[A038730(A055999(n+4))]`
-/

namespace A038743.P13989924999700060030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038730 (A055999 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038743.P13989924999700060030

namespace A038743

/-- `∑[A038730(A055999(n+4))]` -/
def P13989924999700060030.Spec : Prop :=
  ∀ n, P13989924999700060030.a n = A038743 (n + 6)

end A038743

/-! ## A038743.P10208346864738475793

`A193923(A000217(n+14)+n)`
-/

namespace A038743.P10208346864738475793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193923 (A000217 (n + 14) + (n : ℤ)).toNat

end

end A038743.P10208346864738475793

namespace A038743

/-- `A193923(A000217(n+14)+n)` -/
def P10208346864738475793.Spec : Prop :=
  ∀ n, P10208346864738475793.a n = A038743 (n + 6)

end A038743

/-!
# A038744: a(n) = T(2n,n), array T as in A038738.

The programs for A038744, the canonical program `A038744.P2446482801178631147` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038744 has offset 0).

The definition of A038744 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038744.P2446482801178631147

`∑{#}[n, C(3*n+#+1, n-#)]`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038744

/-- `∑{#}[n, C(3*n+#+1, n-#)]` -/
def P2446482801178631147.Spec : Prop :=
  ∀ n, (P2446482801178631147.a n : ℤ) = A038744 n

theorem P2446482801178631147.correct : P2446482801178631147.Spec := by
  intro n
  simp only [A038744]

end A038744

/-! ## A038744.P12939049650121199231

`A010754(1+n*4)`
-/

namespace A038744.P12939049650121199231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010754 (1 + n * 4)

end

end A038744.P12939049650121199231

namespace A038744

/-- `A010754(1+n*4)` -/
def P12939049650121199231.Spec : Prop :=
  ∀ n, P12939049650121199231.a n = A038744 n

end A038744

/-! ## A038744.P2490410628470013087

`A038738((1+n)²+n²)`
-/

namespace A038744.P2490410628470013087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038738 ((1 + n) ^ 2 + n ^ 2)

end

end A038744.P2490410628470013087

namespace A038744

/-- `A038738((1+n)²+n²)` -/
def P2490410628470013087.Spec : Prop :=
  ∀ n, P2490410628470013087.a n = A038744 n

end A038744

/-! ## A038744.P16781785591422497278

`A125172(A081267(n))`
-/

namespace A038744.P16781785591422497278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125172 (A081267 n).toNat

end

end A038744.P16781785591422497278

namespace A038744

/-- `A125172(A081267(n))` -/
def P16781785591422497278.Spec : Prop :=
  ∀ n, P16781785591422497278.a n = A038744 n

end A038744

/-! ## A038744.P16432542735114240319

`A193667(A062725(n))`
-/

namespace A038744.P16432542735114240319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193667 (A062725 n).toNat

end

end A038744.P16432542735114240319

namespace A038744

/-- `A193667(A062725(n))` -/
def P16432542735114240319.Spec : Prop :=
  ∀ n, P16432542735114240319.a n = A038744 n

end A038744

/-!
# A038746: Number of equivalence classes under rotations and reflections of non-straight n-step self-avoiding walks on the square lattice having no pair of nonconsecutive vertices that are adjacent in the lattice.

The programs for A038746, there is no canonical definition to state claims against.
-/

/-! ## A038746.P6914466169849729946

`(A182644(n+2)-2)/4`
-/

namespace A038746.P6914466169849729946
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182644 (n + 2) - 2 : ℚ) / 4

end

end A038746.P6914466169849729946

/-! ## A038746.P10817491507469918068

`(A173380(n+1)-4)/8`
-/

namespace A038746.P10817491507469918068
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173380 (n + 1) - 4 : ℚ) / 8

end

end A038746.P10817491507469918068

/-! ## A038746.P5532669198928871256

`floor(A173380(n+1)/8)`
-/

namespace A038746.P5532669198928871256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A173380 (n + 1) : ℚ) / 8⌋

end

end A038746.P5532669198928871256

/-! ## A038746.P9696665451723567164

`A324245(A182644(n+2))`
-/

namespace A038746.P9696665451723567164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324245 (A182644 (n + 2)).toNat

end

end A038746.P9696665451723567164

/-! ## A038746.P15870438615768140590

`A002265(A182644(n+2))`
-/

namespace A038746.P15870438615768140590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A182644 (n + 2)).toNat

end

end A038746.P15870438615768140590

/-!
# A038747: Number of equivalence classes under rotations and reflections of n-step self-avoiding walks on the square lattice having exactly 1 pair of nonconsecutive vertices that are adjacent in the lattice.

The programs for A038747, there is no canonical definition to state claims against.
-/

/-! ## A038747.P277261021280608701

`A033155(n+1)/8`
-/

namespace A038747.P277261021280608701
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033155 (n + 1) : ℚ) / 8

end

end A038747.P277261021280608701

/-! ## A038747.P3192531217238773439

`(A047057(n+1)-48*A038749(n+1))/24`
-/

namespace A038747.P3192531217238773439
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047057 (n + 1) - 48 * A038749 (n + 1) : ℚ) / 24

end

end A038747.P3192531217238773439

/-! ## A038747.P8056232005380056145

`A110962(A033155(n+1)+1)`
-/

namespace A038747.P8056232005380056145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110962 (A033155 (n + 1) + 1).toNat

end

end A038747.P8056232005380056145

/-! ## A038747.P372438549937156641

`A006085(A033155(n+1))`
-/

namespace A038747.P372438549937156641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006085 (A033155 (n + 1)).toNat

end

end A038747.P372438549937156641

/-! ## A038747.P3398433562886995886

`A110658(A033155(n+1)+1)`
-/

namespace A038747.P3398433562886995886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110658 (A033155 (n + 1) + 1).toNat

end

end A038747.P3398433562886995886

/-!
# A038748: Number of equivalence classes under rotations and reflections of nonplanar n-step self-avoiding walks on the simple cubic lattice having no pair of nonconsecutive vertices that are adjacent in the lattice.

The programs for A038748, there is no canonical definition to state claims against.
-/

/-! ## A038748.P10262855221241409611

`(A174319(n+1)-6-24*A038746(n+1))/48`
-/

namespace A038748.P10262855221241409611
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174319 (n + 1) - 6 - 24 * A038746 (n + 1) : ℚ) / 48

end

end A038748.P10262855221241409611

/-! ## A038748.P2437277387468334875

`A082996(A150159(n+1))`
-/

namespace A038748.P2437277387468334875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082996 (A150159 (n + 1)).toNat

end

end A038748.P2437277387468334875

/-! ## A038748.P9168832526063184766

`A344420((n-A003945(n))²)`
-/

namespace A038748.P9168832526063184766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344420 (((n : ℤ) - A003945 n) ^ 2).toNat

end

end A038748.P9168832526063184766

/-!
# A038749: Number of equivalence classes under rotations and reflections of n-step self-avoiding walks on the cubic lattice that use all three coordinate axes and have exactly one pair of nonconsecutive vertices adjacent in the lattice.

The programs for A038749, there is no canonical definition to state claims against.
-/

/-! ## A038749.P16400482543418208464

`(A047057(n+1)-24*A038747(n+1))/48`
-/

namespace A038749.P16400482543418208464
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047057 (n + 1) - 24 * A038747 (n + 1) : ℚ) / 48

end

end A038749.P16400482543418208464

/-! ## A038749.P17271379938808112144

`Δ[A184020(n+1)%A202705(n)]`
-/

namespace A038749.P17271379938808112144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A184020 (n + 1)) (A202705 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A038749.P17271379938808112144

/-! ## A038749.P9384887344578267634

`A000142(n)-A165412(A107597(n))`
-/

namespace A038749.P9384887344578267634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A165412 (A107597 n).toNat

end

end A038749.P9384887344578267634

/-!
# A038753: Nonprime partition numbers.

The programs for A038753, there is no canonical definition to state claims against.
-/

/-! ## A038753.P551095064253693819

`A000041(comp[A046063(n+1)-1]+1)`
-/

namespace A038753.P551095064253693819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046063 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A038753.P551095064253693819

/-! ## A038753.P5454451995524681143

`A000041(lt[n, A096371(n)+1])`
-/

namespace A038753.P5454451995524681143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096371 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A038753.P5454451995524681143

/-! ## A038753.P3584290702775098642

`filter[A000041(n+1), A005171(#)]`
-/

namespace A038753.P3584290702775098642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A038753.P3584290702775098642

/-! ## A038753.P13150401119432326638

`filter[A213598(n+1), A005171(#)]`
-/

namespace A038753.P13150401119432326638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213598 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A038753.P13150401119432326638

/-! ## A038753.P18085496232684422403

`filter[A194451(2*n+1), A005171(#)]`
-/

namespace A038753.P18085496232684422403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194451 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A038753.P18085496232684422403

/-!
# A038754: a(2n) = 3^n, a(2n+1) = 2*3^n.

The programs for A038754, the canonical program `A038754.P7116722868587840909` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038754 has offset 0).

The definition of A038754 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038754.P7116722868587840909

`ogf((1+2x)/(1-3x^2))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038754

/-- `ogf((1+2x)/(1-3x^2))` -/
def P7116722868587840909.Spec : Prop :=
  ∀ n, P7116722868587840909.a n = A038754 n

theorem P7116722868587840909.correct : P7116722868587840909.Spec := by
  intro n
  simp only [A038754]

end A038754

/-! ## A038754.P13322389225864494282

`3*a(n-2)` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A038754.P13322389225864494282
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  3 * a (n - 2)

end

end A038754.P13322389225864494282

namespace A038754

/-- `3*a(n-2)` -/
def P13322389225864494282.Spec : Prop :=
  ∀ n, (P13322389225864494282.a n : ℤ) = A038754 n

/-- Found by the tactic `generating_function`. -/
theorem P13322389225864494282.correct : P13322389225864494282.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A038754, Nat.add_sub_cancel, A038754.P13322389225864494282.a, A038754.P7116722868587840909.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A038754

/-! ## A038754.P5393954259881018087

`(1+n%2)*3^floor(n/2)`
-/

namespace A038754.P5393954259881018087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + n % 2 : ℕ) : ℚ) * (3 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A038754.P5393954259881018087

namespace A038754

/-- `(1+n%2)*3^floor(n/2)` -/
def P5393954259881018087.Spec : Prop :=
  ∀ n, P5393954259881018087.a n = (A038754 n : ℚ)

end A038754

/-! ## A038754.P10234446664222453575

`2^(n%2)*3^((n-n%2)/2)`
-/

namespace A038754.P10234446664222453575
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 ^ (n % 2) : ℝ) * (3 : ℝ) ^ (((n : ℤ) - ((n % 2 : ℕ) : ℤ) : ℚ) / 2 : ℝ)

end

end A038754.P10234446664222453575

namespace A038754

/-- `2^(n%2)*3^((n-n%2)/2)` -/
def P10234446664222453575.Spec : Prop :=
  ∀ n, P10234446664222453575.a n = (A038754 n : ℝ)

end A038754

/-! ## A038754.P2665624767764104618

`2^((1-(-1)^n)/2)*3^((2*n-1+(-1)^n)/4)`
-/

namespace A038754.P2665624767764104618
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ ((1 - (-1) ^ n : ℚ) / 2 : ℝ) * (3 : ℝ) ^ (((2 * n : ℤ) - 1 + (-1) ^ n : ℚ) / 4 : ℝ)

end

end A038754.P2665624767764104618

namespace A038754

/-- `2^((1-(-1)^n)/2)*3^((2*n-1+(-1)^n)/4)` -/
def P2665624767764104618.Spec : Prop :=
  ∀ n, P2665624767764104618.a n = (A038754 n : ℝ)

end A038754

/-! ## A038754.P16534310521412694518

`record[3*T(n-1,k-1)]` with `a(0)=1, a(1)=2`
-/

namespace A038754.P16534310521412694518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  3 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038754.P16534310521412694518

namespace A038754

/-- `record[3*T(n-1,k-1)]` -/
def P16534310521412694518.Spec : Prop :=
  ∀ n, (P16534310521412694518.a n : ℤ) = A038754 n

end A038754

/-! ## A038754.P16241541440957502771

`record[3*T(n-1,k)]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A038754.P16241541440957502771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  3 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038754.P16241541440957502771

namespace A038754

/-- `record[3*T(n-1,k)]` -/
def P16241541440957502771.Spec : Prop :=
  ∀ n, (P16241541440957502771.a n : ℤ) = A038754 n

end A038754

/-! ## A038754.P8871093787178659717

`∏[3/a(n-1)]` with `a(0)=1, a(1)=2`
-/

namespace A038754.P8871093787178659717
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  3 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A038754.P8871093787178659717

namespace A038754

/-- `∏[3/a(n-1)]` -/
def P8871093787178659717.Spec : Prop :=
  ∀ n, P8871093787178659717.a n = (A038754 n : ℚ)

end A038754

/-! ## A038754.P16486390953103584375

`∏[log2(root(8, a(n-1)))]` with `a(0)=1, a(1)=2`
-/

namespace A038754.P16486390953103584375
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  Real.logb 2 ((8 : ℝ) ^ (1 / f1 (n - 1)))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A038754.P16486390953103584375

namespace A038754

/-- `∏[log2(root(8, a(n-1)))]` -/
def P16486390953103584375.Spec : Prop :=
  ∀ n, P16486390953103584375.a n = (A038754 n : ℝ)

end A038754

/-! ## A038754.P4899430388982838300

`a(n-2)/(1-2/3)` with `a(0)=1, a(1)=2`
-/

namespace A038754.P4899430388982838300
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) / (1 - (2 : ℚ) / 3)

end

end A038754.P4899430388982838300

namespace A038754

/-- `a(n-2)/(1-2/3)` -/
def P4899430388982838300.Spec : Prop :=
  ∀ n, P4899430388982838300.a n = (A038754 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4899430388982838300.correct : P4899430388982838300.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A038754, Nat.add_sub_cancel, A038754.P4899430388982838300.a, A038754.P7116722868587840909.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A038754

/-! ## A038754.P6061065728176659795

`a(n-1)+a(n-gcd(2, n))` with `a(0)=1`
-/

namespace A038754.P6061065728176659795
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + a (n - Nat.gcd 2 n)

end

end A038754.P6061065728176659795

namespace A038754

/-- `a(n-1)+a(n-gcd(2, n))` -/
def P6061065728176659795.Spec : Prop :=
  ∀ n, (P6061065728176659795.a n : ℤ) = A038754 n

end A038754

/-! ## A038754.P5132747166517631033

`∑[3^∑[1-a(n-1)]]` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A038754.P5132747166517631033
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f2 j : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038754.P5132747166517631033

namespace A038754

/-- `∑[3^∑[1-a(n-1)]]` -/
def P5132747166517631033.Spec : Prop :=
  ∀ n, P5132747166517631033.a n = (A038754 n : ℚ)

end A038754

/-! ## A038754.P9807597030831352149

`a(n-1)+3^val(a(n-1), 3)` with `a(0)=1`
-/

namespace A038754.P9807597030831352149
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 3 ^ SequenceMachineLib.valuation (a (n - 1)) 3

end

end A038754.P9807597030831352149

namespace A038754

/-- `a(n-1)+3^val(a(n-1), 3)` -/
def P9807597030831352149.Spec : Prop :=
  ∀ n, (P9807597030831352149.a n : ℤ) = A038754 n

end A038754

/-! ## A038754.P15381540601437495617

`a(n-1-and(1, n+1))+a(n-1)` with `a(0)=1`
-/

namespace A038754.P15381540601437495617
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a ((n : ℤ) - 1 - (Nat.land 1 (n + 1) : ℤ)).toNat + a (n - 1)

end

end A038754.P15381540601437495617

namespace A038754

/-- `a(n-1-and(1, n+1))+a(n-1)` -/
def P15381540601437495617.Spec : Prop :=
  ∀ n, (P15381540601437495617.a n : ℤ) = A038754 n

end A038754

/-! ## A038754.P7708676249149583487

`a(n-2)+a(n-2)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A038754.P7708676249149583487
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + (a (n - 2) + a (n - 2))

end

end A038754.P7708676249149583487

namespace A038754

/-- `a(n-2)+a(n-2)+a(n-2)` -/
def P7708676249149583487.Spec : Prop :=
  ∀ n, (P7708676249149583487.a n : ℤ) = A038754 n

/-- Found by the tactic `generating_function`. -/
theorem P7708676249149583487.correct : P7708676249149583487.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A038754, Nat.add_sub_cancel, A038754.P7708676249149583487.a, A038754.P7116722868587840909.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A038754

/-! ## A038754.P2932868691917906889

`a(n-1)-((a(n-2)-a(n-1))%a(n-2)-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A038754.P2932868691917906889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) - (Int.tmod (a (n - 2) - a (n - 1)) (a (n - 2)) - a (n - 2))

end

end A038754.P2932868691917906889

namespace A038754

/-- `a(n-1)-((a(n-2)-a(n-1))%a(n-2)-a(n-2))` -/
def P2932868691917906889.Spec : Prop :=
  ∀ n, P2932868691917906889.a n = A038754 n

end A038754

/-! ## A038754.P11304936322869428737

`a(n-1)-(gcd(a(n-1), a(n-2))-a(n-2)-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A038754.P11304936322869428737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) - ((Int.gcd (a (n - 1)) (a (n - 2)) : ℤ) - a (n - 2) - a (n - 2))

end

end A038754.P11304936322869428737

namespace A038754

/-- `a(n-1)-(gcd(a(n-1), a(n-2))-a(n-2)-a(n-2))` -/
def P11304936322869428737.Spec : Prop :=
  ∀ n, P11304936322869428737.a n = A038754 n

end A038754

/-! ## A038754.P13753771888355976142

`A182522(n+1)`
-/

namespace A038754.P13753771888355976142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182522 (n + 1)

end

end A038754.P13753771888355976142

namespace A038754

/-- `A182522(n+1)` -/
def P13753771888355976142.Spec : Prop :=
  ∀ n, P13753771888355976142.a n = A038754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13753771888355976142.correct : P13753771888355976142.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038754] [A038754.P13753771888355976142.a, A038754.P7116722868587840909.a] [A182522, A182522.P14682687547002529594.a]

end A038754

/-! ## A038754.P14730623605962865416

`A062318(n+1)+1`
-/

namespace A038754.P14730623605962865416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062318 (n + 1) + 1

end

end A038754.P14730623605962865416

namespace A038754

/-- `A062318(n+1)+1` -/
def P14730623605962865416.Spec : Prop :=
  ∀ n, P14730623605962865416.a n = A038754 n

end A038754

/-!
# A038756: Earliest sequence where a(a(n))=3^n.

The programs for A038756, there is no canonical definition to state claims against.
-/

/-! ## A038756.P17881173504134212513

`A053585(lcm(n+2, A130505(n)))`
-/

namespace A038756.P17881173504134212513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053585 (Int.lcm (n + 2 : ℤ) (A130505 n))

end

end A038756.P17881173504134212513

/-! ## A038756.P4368649983509292856

`A054705((A054714(n+1)+1)^(n+1))`
-/

namespace A038756.P4368649983509292856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054705 ((A054714 (n + 1) + 1) ^ (n + 1)).toNat

end

end A038756.P4368649983509292856

/-!
# A038758: Number of ways of covering a 2n X 2n lattice by 2n^2 dominoes with exactly 4 horizontal (or vertical) dominoes.

The programs for A038758, the canonical program `A038758.P16049003428530873735` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038758 has offset 2).

The definition of A038758 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038758.P16049003428530873735

`ogf((16+169x+154x^2+21x^3)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038758

/-- `ogf((16+169x+154x^2+21x^3)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P16049003428530873735.Spec : Prop :=
  ∀ n, P16049003428530873735.a n = A038758 (n + 2)

theorem P16049003428530873735.correct : P16049003428530873735.Spec := by
  intro n
  simp only [A038758, Nat.add_sub_cancel]

end A038758

/-! ## A038758.P13417027966199607140

`1/24*(n+2)*(n+1)*(n+3)*(12*(n+2)^3-11*(n+2)-10)`
-/

namespace A038758.P13417027966199607140
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 24 * (n + 2 : ℚ) * (n + 1 : ℚ) * (n + 3 : ℚ) * ((12 * (n + 2) ^ 3 : ℤ) - (11 * (n + 2) : ℤ) - 10 : ℚ)

end

end A038758.P13417027966199607140

namespace A038758

/-- `1/24*(n+2)*(n+1)*(n+3)*(12*(n+2)^3-11*(n+2)-10)` -/
def P13417027966199607140.Spec : Prop :=
  ∀ n, P13417027966199607140.a n = (A038758 (n + 2) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13417027966199607140.correct : P13417027966199607140.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A038758, Nat.add_sub_cancel, A038758.P13417027966199607140.a, A038758.P16049003428530873735.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A038758

/-! ## A038758.P13246508667576235556

`A000332(n+4)+C(A007531(n+3), 2)`
-/

namespace A038758.P13246508667576235556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (n + 4) + (Nat.choose (A007531 (n + 3)).toNat 2 : ℤ)

end

end A038758.P13246508667576235556

namespace A038758

/-- `A000332(n+4)+C(A007531(n+3), 2)` -/
def P13246508667576235556.Spec : Prop :=
  ∀ n, P13246508667576235556.a n = A038758 (n + 2)

end A038758

/-!
# A038759: a(n) = ceiling(sqrt(n))*floor(sqrt(n)).

The programs for A038759, the canonical program `A038759.P4328138862900684480` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038759 has offset 0).

The definition of A038759 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil(sqrt(n))*floor(sqrt(n))` (program `A038759.P4328138862900684480`, by `A038759.P4328138862900684480.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A038759.P4328138862900684480

`ceil(sqrt(n))*floor(sqrt(n))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038759

/-- `ceil(sqrt(n))*floor(sqrt(n))` -/
def P4328138862900684480.Spec : Prop :=
  ∀ n, P4328138862900684480.a n = A038759 n

theorem P4328138862900684480.correct : P4328138862900684480.Spec := by
  intro n
  simp only [A038759]

end A038759

/-! ## A038759.P4767493740629117195

`n-A038760(n)`
-/

namespace A038759.P4767493740629117195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A038760 n

end

end A038759.P4767493740629117195

namespace A038759

/-- `n-A038760(n)` -/
def P4767493740629117195.Spec : Prop :=
  ∀ n, P4767493740629117195.a n = A038759 n

/-- Found by the tactic `unfold_references`. -/
theorem P4767493740629117195.correct : P4767493740629117195.Spec := by
  intro n
  simp only [A038759, Nat.add_sub_cancel, A038759.P4767493740629117195.a, A038759.P4328138862900684480.a, A038760, A038760.P7627672833818385301.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A038759

/-! ## A038759.P9632657300733059680

`A174803(n)-n`
-/

namespace A038759.P9632657300733059680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174803 n - (n : ℤ)

end

end A038759.P9632657300733059680

namespace A038759

/-- `A174803(n)-n` -/
def P9632657300733059680.Spec : Prop :=
  ∀ n, P9632657300733059680.a n = A038759 n

/-- Found by the tactic `unfold_references`. -/
theorem P9632657300733059680.correct : P9632657300733059680.Spec := by
  intro n
  simp only [A038759, Nat.add_sub_cancel, A038759.P9632657300733059680.a, A038759.P4328138862900684480.a, A174803, A174803.P17565562458744675628.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A038759

/-! ## A038759.P10354636476194021529

`∑[floor(A266298(n)*sqrt(n))]`
-/

namespace A038759.P10354636476194021529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A266298 n : ℝ) * Real.sqrt (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038759.P10354636476194021529

namespace A038759

/-- `∑[floor(A266298(n)*sqrt(n))]` -/
def P10354636476194021529.Spec : Prop :=
  ∀ n, P10354636476194021529.a n = A038759 n

end A038759

/-! ## A038759.P17830132445662982250

`sqrt(floor(sqrt(n))²*A048761(n))`
-/

namespace A038759.P17830132445662982250
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((Nat.sqrt n ^ 2 : ℤ) * A048761 n : ℝ)

end

end A038759.P17830132445662982250

namespace A038759

/-- `sqrt(floor(sqrt(n))²*A048761(n))` -/
def P17830132445662982250.Spec : Prop :=
  ∀ n, P17830132445662982250.a n = (A038759 n : ℝ)

end A038759

/-! ## A038759.P12064518417854463825

`A174804(n)/(abs(1-n)+1)`
-/

namespace A038759.P12064518417854463825
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174804 n : ℚ) / (|1 - (n : ℤ)| + 1 : ℚ)

end

end A038759.P12064518417854463825

namespace A038759

/-- `A174804(n)/(abs(1-n)+1)` -/
def P12064518417854463825.Spec : Prop :=
  ∀ n, P12064518417854463825.a n = (A038759 n : ℚ)

end A038759

/-! ## A038759.P2139807756072486665

`A002620(∑[A266298(n)])`
-/

namespace A038759.P2139807756072486665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266298 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A038759.P2139807756072486665

namespace A038759

/-- `A002620(∑[A266298(n)])` -/
def P2139807756072486665.Spec : Prop :=
  ∀ n, P2139807756072486665.a n = A038759 n

end A038759

/-! ## A038759.P16443512065216833599

`abs(A038760(n)+A001489(n))`
-/

namespace A038759.P16443512065216833599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A038760 n + A001489 n|

end

end A038759.P16443512065216833599

namespace A038759

/-- `abs(A038760(n)+A001489(n))` -/
def P16443512065216833599.Spec : Prop :=
  ∀ n, P16443512065216833599.a n = A038759 n

end A038759

/-! ## A038759.P3434066827289552721

`∑[A000196(n*A266298(n))]`
-/

namespace A038759.P3434066827289552721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 ((n : ℤ) * A266298 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038759.P3434066827289552721

namespace A038759

/-- `∑[A000196(n*A266298(n))]` -/
def P3434066827289552721.Spec : Prop :=
  ∀ n, P3434066827289552721.a n = A038759 n

end A038759

/-! ## A038759.P767694826826231576

`n-A196199(A037213(n)+n)`
-/

namespace A038759.P767694826826231576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A196199 (A037213 n + (n : ℤ)).toNat

end

end A038759.P767694826826231576

namespace A038759

/-- `n-A196199(A037213(n)+n)` -/
def P767694826826231576.Spec : Prop :=
  ∀ n, P767694826826231576.a n = A038759 n

end A038759

/-! ## A038759.P7228945596221682732

`n-A196199(n-A037213(n))`
-/

namespace A038759.P7228945596221682732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A196199 ((n : ℤ) - A037213 n).toNat

end

end A038759.P7228945596221682732

namespace A038759

/-- `n-A196199(n-A037213(n))` -/
def P7228945596221682732.Spec : Prop :=
  ∀ n, P7228945596221682732.a n = A038759 n

end A038759

/-! ## A038759.P10566587799796188869

`n-A196199(n*A267635(n))`
-/

namespace A038759.P10566587799796188869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A196199 ((n : ℤ) * A267635 n).toNat

end

end A038759.P10566587799796188869

namespace A038759

/-- `n-A196199(n*A267635(n))` -/
def P10566587799796188869.Spec : Prop :=
  ∀ n, P10566587799796188869.a n = A038759 n

end A038759

/-! ## A038759.P5900445857423679750

`A007606(n+1)-(A037213(n)+1+n)`
-/

namespace A038759.P5900445857423679750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007606 (n + 1) - (A037213 n + 1 + (n : ℤ))

end

end A038759.P5900445857423679750

namespace A038759

/-- `A007606(n+1)-(A037213(n)+1+n)` -/
def P5900445857423679750.Spec : Prop :=
  ∀ n, P5900445857423679750.a n = A038759 n

end A038759

/-! ## A038759.P82686260087009379

`A000196(n)+A000196(n)²-A037213(n)`
-/

namespace A038759.P82686260087009379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 n + (A000196 n ^ 2 - A037213 n)

end

end A038759.P82686260087009379

namespace A038759

/-- `A000196(n)+A000196(n)²-A037213(n)` -/
def P82686260087009379.Spec : Prop :=
  ∀ n, P82686260087009379.a n = A038759 n

end A038759

/-! ## A038759.P5793928750407659335

`A000196(n)*A003059(n+1)-A037213(n)`
-/

namespace A038759.P5793928750407659335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 n * A003059 (n + 1) - A037213 n

end

end A038759.P5793928750407659335

namespace A038759

/-- `A000196(n)*A003059(n+1)-A037213(n)` -/
def P5793928750407659335.Spec : Prop :=
  ∀ n, P5793928750407659335.a n = A038759 n

end A038759

/-! ## A038759.P17471134508992304117

`A003059(n+1)*A135034(n)-A135034(n)`
-/

namespace A038759.P17471134508992304117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003059 (n + 1) * A135034 n - A135034 n

end

end A038759.P17471134508992304117

namespace A038759

/-- `A003059(n+1)*A135034(n)-A135034(n)` -/
def P17471134508992304117.Spec : Prop :=
  ∀ n, P17471134508992304117.a n = A038759 n

end A038759

/-! ## A038759.P13398913837598868372

`A135034(n+1)*A135034(n)-A135034(n)`
-/

namespace A038759.P13398913837598868372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135034 (n + 1) * A135034 n - A135034 n

end

end A038759.P13398913837598868372

namespace A038759

/-- `A135034(n+1)*A135034(n)-A135034(n)` -/
def P13398913837598868372.Spec : Prop :=
  ∀ n, P13398913837598868372.a n = A038759 n

end A038759

/-! ## A038759.P7316638232900066952

`n-(2*n-lt[A057212(n+1), 1])*char[comp[n²]]`
-/

namespace A038759.P7316638232900066952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057212 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((2 * n : ℤ) - (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ)) * ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

end

end A038759.P7316638232900066952

namespace A038759

/-- `n-(2*n-lt[A057212(n+1), 1])*char[comp[n²]]` -/
def P7316638232900066952.Spec : Prop :=
  ∀ n, P7316638232900066952.a n = A038759 n

end A038759

/-! ## A038759.P13900292428157756511

`A002265(∑[A266298(n)]²)`
-/

namespace A038759.P13900292428157756511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266298 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2).toNat

end

end A038759.P13900292428157756511

namespace A038759

/-- `A002265(∑[A266298(n)]²)` -/
def P13900292428157756511.Spec : Prop :=
  ∀ n, P13900292428157756511.a n = A038759 n

end A038759

/-!
# A038760: a(n) = n - floor(sqrt(n)) * ceiling(sqrt(n)).

The programs for A038760, the canonical program `A038760.P7627672833818385301` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038760 has offset 0).

The definition of A038760 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n-floor(sqrt(n))*ceil(sqrt(n))` (program `A038760.P7627672833818385301`, by `A038760.P7627672833818385301.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A038760.P7627672833818385301

`n-floor(sqrt(n))*ceil(sqrt(n))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038760

/-- `n-floor(sqrt(n))*ceil(sqrt(n))` -/
def P7627672833818385301.Spec : Prop :=
  ∀ n, P7627672833818385301.a n = A038760 n

theorem P7627672833818385301.correct : P7627672833818385301.Spec := by
  intro n
  simp only [A038760]

end A038760

/-! ## A038760.P16045691166316173554

`A196199(n)%round(sqrt(n+1))`
-/

namespace A038760.P16045691166316173554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A196199 n) (SequenceMachineLib.roundAway (Real.sqrt (n + 1 : ℝ)))

end

end A038760.P16045691166316173554

namespace A038760

/-- `A196199(n)%round(sqrt(n+1))` -/
def P16045691166316173554.Spec : Prop :=
  ∀ n, P16045691166316173554.a n = A038760 n

end A038760

/-! ## A038760.P13921836195592755440

`A196199(A037213(n)+n)`
-/

namespace A038760.P13921836195592755440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196199 (A037213 n + (n : ℤ)).toNat

end

end A038760.P13921836195592755440

namespace A038760

/-- `A196199(A037213(n)+n)` -/
def P13921836195592755440.Spec : Prop :=
  ∀ n, P13921836195592755440.a n = A038760 n

end A038760

/-! ## A038760.P14320674973278117102

`A196199(n)*A267635(n)`
-/

namespace A038760.P14320674973278117102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196199 n * A267635 n

end

end A038760.P14320674973278117102

namespace A038760

/-- `A196199(n)*A267635(n)` -/
def P14320674973278117102.Spec : Prop :=
  ∀ n, P14320674973278117102.a n = A038760 n

end A038760

/-! ## A038760.P10434987852029464584

`ceil((A053186(n)-A068527(n))/2)`
-/

namespace A038760.P10434987852029464584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A053186 n - A068527 n : ℚ) / 2⌉

end

end A038760.P10434987852029464584

namespace A038760

/-- `ceil((A053186(n)-A068527(n))/2)` -/
def P10434987852029464584.Spec : Prop :=
  ∀ n, P10434987852029464584.a n = A038760 n

end A038760

/-! ## A038760.P7983092096614532827

`(A071797(n+1)-A028310(A068527(n)))/2`
-/

namespace A038760.P7983092096614532827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071797 (n + 1) - A028310 (A068527 n).toNat : ℚ) / 2

end

end A038760.P7983092096614532827

namespace A038760

/-- `(A071797(n+1)-A028310(A068527(n)))/2` -/
def P7983092096614532827.Spec : Prop :=
  ∀ n, P7983092096614532827.a n = (A038760 n : ℚ)

end A038760

/-! ## A038760.P1601516208155630548

`(A053186(n)-A000196(n))%A000196(n+1)`
-/

namespace A038760.P1601516208155630548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053186 n - A000196 n) (A000196 (n + 1))

end

end A038760.P1601516208155630548

namespace A038760

/-- `(A053186(n)-A000196(n))%A000196(n+1)` -/
def P1601516208155630548.Spec : Prop :=
  ∀ n, P1601516208155630548.a n = A038760 n

end A038760

/-! ## A038760.P8056345954442809643

`(2*n-lt[A057212(n+1), 1])*char[comp[n²]]`
-/

namespace A038760.P8056345954442809643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057212 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) - (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ)) * ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

end

end A038760.P8056345954442809643

namespace A038760

/-- `(2*n-lt[A057212(n+1), 1])*char[comp[n²]]` -/
def P8056345954442809643.Spec : Prop :=
  ∀ n, P8056345954442809643.a n = A038760 n

end A038760

/-! ## A038760.P16347397730415004413

`A010751(A174803(n))`
-/

namespace A038760.P16347397730415004413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010751 (A174803 n).toNat

end

end A038760.P16347397730415004413

namespace A038760

/-- `A010751(A174803(n))` -/
def P16347397730415004413.Spec : Prop :=
  ∀ n, P16347397730415004413.a n = A038760 n

end A038760

/-!
# A038761: a(n) = 6*a(n-1) - a(n-2), n >= 2, a(0)=1, a(1)=9.

The programs for A038761, the canonical program `A038761.P8696052964661000947` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038761 has offset 0).

The definition of A038761 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)-a(n-2)` (program `A038761.P8696052964661000947`, by `A038761.P8696052964661000947.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A038761.P779415217195650591

`ogf((1+3x)/(1-6x+x^2))`
-/

namespace A038761.P779415217195650591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -6, 1] n

end

end A038761.P779415217195650591

namespace A038761

/-- `ogf((1+3x)/(1-6x+x^2))` -/
def P779415217195650591.Spec : Prop :=
  ∀ n, P779415217195650591.a n = A038761 n

/-- Found by the tactic `generating_function`. -/
theorem P779415217195650591.correct : P779415217195650591.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A038761, Nat.add_sub_cancel, A038761.P779415217195650591.a, A038761.P8696052964661000947.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A038761

/-! ## A038761.P8696052964661000947

`6*a(n-1)-a(n-2)` with `a(0)=1, a(1)=9`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038761

/-- `6*a(n-1)-a(n-2)` -/
def P8696052964661000947.Spec : Prop :=
  ∀ n, P8696052964661000947.a n = A038761 n

theorem P8696052964661000947.correct : P8696052964661000947.Spec := by
  intro n
  simp only [A038761]

end A038761

/-! ## A038761.P5645926790315760107

`sqrt(2*A038762(n)²-14)/2`
-/

namespace A038761.P5645926790315760107
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (2 * A038762 n ^ 2 - 14 : ℝ) / 2

end

end A038761.P5645926790315760107

namespace A038761

/-- `sqrt(2*A038762(n)²-14)/2` -/
def P5645926790315760107.Spec : Prop :=
  ∀ n, P5645926790315760107.a n = (A038761 n : ℝ)

end A038761

/-! ## A038761.P5856267061188349354

`Δ[floor(a(n-1)/(3-sqrt(8)))]` with `a(0)=1, a(1)=2`
-/

namespace A038761.P5856267061188349354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  ⌊(f1 (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A038761.P5856267061188349354

namespace A038761

/-- `Δ[floor(a(n-1)/(3-sqrt(8)))]` -/
def P5856267061188349354.Spec : Prop :=
  ∀ n, P5856267061188349354.a n = A038761 n

end A038761

/-! ## A038761.P12216101687389595881

`or(1, floor(a(n-1)/(3-sqrt(8))))` with `a(0)=1, a(1)=9`
-/

namespace A038761.P12216101687389595881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9] fun n a =>
  Int.lor 1 ⌊(a (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ))⌋

end

end A038761.P12216101687389595881

namespace A038761

/-- `or(1, floor(a(n-1)/(3-sqrt(8))))` -/
def P12216101687389595881.Spec : Prop :=
  ∀ n, P12216101687389595881.a n = A038761 n

end A038761

/-! ## A038761.P8685237926916430028

`record[a(n-2)-a(n-1)-a(n-1)]` with `a(0)=1, a(1)=-2, a(2)=1`
-/

namespace A038761.P8685237926916430028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -2, 1] fun n f1 =>
  f1 (n - 2) - f1 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038761.P8685237926916430028

namespace A038761

/-- `record[a(n-2)-a(n-1)-a(n-1)]` -/
def P8685237926916430028.Spec : Prop :=
  ∀ n, P8685237926916430028.a n = A038761 n

end A038761

/-! ## A038761.P477238352060606883

`Δ[A038725(n)]`
-/

namespace A038761.P477238352060606883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038725 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A038761.P477238352060606883

namespace A038761

/-- `Δ[A038725(n)]` -/
def P477238352060606883.Spec : Prop :=
  ∀ n, P477238352060606883.a n = A038761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P477238352060606883.correct : P477238352060606883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038761] [A038761.P477238352060606883.f1, A038761.P477238352060606883.a, A038761.P8696052964661000947.a] [A038725, A038725.P11328021704514278055.a]

end A038761

/-! ## A038761.P6513289173734872075

`Δ[A108261(n)]`
-/

namespace A038761.P6513289173734872075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108261 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A038761.P6513289173734872075

namespace A038761

/-- `Δ[A108261(n)]` -/
def P6513289173734872075.Spec : Prop :=
  ∀ n, P6513289173734872075.a n = A038761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6513289173734872075.correct : P6513289173734872075.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038761] [A038761.P6513289173734872075.f1, A038761.P6513289173734872075.a, A038761.P8696052964661000947.a] [A108261, A108261.P12236067375405267424.a]

end A038761

/-! ## A038761.P9317813060290094972

`A048654(2*n)`
-/

namespace A038761.P9317813060290094972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048654 (2 * n)

end

end A038761.P9317813060290094972

namespace A038761

/-- `A048654(2*n)` -/
def P9317813060290094972.Spec : Prop :=
  ∀ n, P9317813060290094972.a n = A038761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9317813060290094972.correct : P9317813060290094972.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038761] [A038761.P9317813060290094972.a, A038761.P8696052964661000947.a] [A048654, A048654.P7288807868170625605.a]

end A038761

/-! ## A038761.P2802745559557752783

`A077442(2*n)`
-/

namespace A038761.P2802745559557752783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077442 (2 * n)

end

end A038761.P2802745559557752783

namespace A038761

/-- `A077442(2*n)` -/
def P2802745559557752783.Spec : Prop :=
  ∀ n, P2802745559557752783.a n = A038761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2802745559557752783.correct : P2802745559557752783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038761] [A038761.P2802745559557752783.a, A038761.P8696052964661000947.a] [A077442, A077442.P5365725196135431376.a]

end A038761

/-! ## A038761.P10155202218659544042

`Δ[A006452(2*n)]`
-/

namespace A038761.P10155202218659544042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006452 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A038761.P10155202218659544042

namespace A038761

/-- `Δ[A006452(2*n)]` -/
def P10155202218659544042.Spec : Prop :=
  ∀ n, P10155202218659544042.a n = A038761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10155202218659544042.correct : P10155202218659544042.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038761] [A038761.P10155202218659544042.f1, A038761.P10155202218659544042.a, A038761.P8696052964661000947.a] [A006452, A006452.P10442096349668342578.a]

end A038761

/-! ## A038761.P380119184619310506

`Δ[A216162(4*n)]`
-/

namespace A038761.P380119184619310506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216162 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A038761.P380119184619310506

namespace A038761

/-- `Δ[A216162(4*n)]` -/
def P380119184619310506.Spec : Prop :=
  ∀ n, P380119184619310506.a n = A038761 n

end A038761

/-! ## A038761.P12062838993268976272

`A082981(4*n+1)`
-/

namespace A038761.P12062838993268976272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082981 (4 * n + 1)

end

end A038761.P12062838993268976272

namespace A038761

/-- `A082981(4*n+1)` -/
def P12062838993268976272.Spec : Prop :=
  ∀ n, P12062838993268976272.a n = A038761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12062838993268976272.correct : P12062838993268976272.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038761] [A038761.P12062838993268976272.a, A038761.P8696052964661000947.a] [A082981, A082981.P10374681041219865112.a]

end A038761

/-! ## A038761.P8802606620094601059

`A266504(4*n+2)`
-/

namespace A038761.P8802606620094601059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266504 (4 * n + 2)

end

end A038761.P8802606620094601059

namespace A038761

/-- `A266504(4*n+2)` -/
def P8802606620094601059.Spec : Prop :=
  ∀ n, P8802606620094601059.a n = A038761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8802606620094601059.correct : P8802606620094601059.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038761] [A038761.P8802606620094601059.a, A038761.P8696052964661000947.a] [A266504, A266504.P10630628196492703254.a]

end A038761

/-! ## A038761.P15983108801262023570

`A266506(8*n+4)`
-/

namespace A038761.P15983108801262023570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266506 (8 * n + 4)

end

end A038761.P15983108801262023570

namespace A038761

/-- `A266506(8*n+4)` -/
def P15983108801262023570.Spec : Prop :=
  ∀ n, P15983108801262023570.a n = A038761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15983108801262023570.correct : P15983108801262023570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038761] [A038761.P15983108801262023570.a, A038761.P8696052964661000947.a] [A266506, A266506.P15237098175965439201.a]

end A038761

/-! ## A038761.P17831790243986547791

`2*A216134(2*n)+1`
-/

namespace A038761.P17831790243986547791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A216134 (2 * n) + 1

end

end A038761.P17831790243986547791

namespace A038761

/-- `2*A216134(2*n)+1` -/
def P17831790243986547791.Spec : Prop :=
  ∀ n, P17831790243986547791.a n = A038761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17831790243986547791.correct : P17831790243986547791.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038761] [A038761.P17831790243986547791.a, A038761.P8696052964661000947.a] [A216134, A216134.P4956538792221097694.a]

end A038761

/-! ## A038761.P5509497680529975515

`∑{#}[n, C(n, #)*A164545(#)]`
-/

namespace A038761.P5509497680529975515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A164545 k

end

end A038761.P5509497680529975515

namespace A038761

/-- `∑{#}[n, C(n, #)*A164545(#)]` -/
def P5509497680529975515.Spec : Prop :=
  ∀ n, P5509497680529975515.a n = A038761 n

end A038761

/-! ## A038761.P13667790323721507164

`A002315(n)+A001542(n)`
-/

namespace A038761.P13667790323721507164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002315 n + A001542 n

end

end A038761.P13667790323721507164

namespace A038761

/-- `A002315(n)+A001542(n)` -/
def P13667790323721507164.Spec : Prop :=
  ∀ n, P13667790323721507164.a n = A038761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13667790323721507164.correct : P13667790323721507164.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038761] [A038761.P13667790323721507164.a, A038761.P8696052964661000947.a] [A001542, A001542.P12377176778292333708.a, A002315, A002315.P5084403563182278193.a]

end A038761

/-! ## A038761.P9515693512924051983

`A054488(n)+A001109(n)`
-/

namespace A038761.P9515693512924051983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054488 n + A001109 n

end

end A038761.P9515693512924051983

namespace A038761

/-- `A054488(n)+A001109(n)` -/
def P9515693512924051983.Spec : Prop :=
  ∀ n, P9515693512924051983.a n = A038761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9515693512924051983.correct : P9515693512924051983.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038761] [A038761.P9515693512924051983.a, A038761.P8696052964661000947.a] [A001109, A001109.P14455961844001046772.a, A054488, A054488.P18292712458476479814.a]

end A038761

/-! ## A038761.P10906955072513973700

`A075848(n)+A001541(n)`
-/

namespace A038761.P10906955072513973700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075848 n + A001541 n

end

end A038761.P10906955072513973700

namespace A038761

/-- `A075848(n)+A001541(n)` -/
def P10906955072513973700.Spec : Prop :=
  ∀ n, P10906955072513973700.a n = A038761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10906955072513973700.correct : P10906955072513973700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038761] [A038761.P10906955072513973700.a, A038761.P8696052964661000947.a] [A001541, A001541.P3730671586373433410.a, A075848, A075848.P12689518413340884517.a]

end A038761

/-!
# A038762: a(n) = 6*a(n-1) - a(n-2) for n >= 2, with a(0)=3, a(1)=13.

The programs for A038762, the canonical program `A038762.P13220051109249100831` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038762 has offset 0).

The definition of A038762 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)-a(n-2)` (program `A038762.P13220051109249100831`, by `A038762.P13220051109249100831.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A038762.P7729372368950363518

`ogf((3-5x)/(1-6x+x^2))`
-/

namespace A038762.P7729372368950363518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -5] [1, -6, 1] n

end

end A038762.P7729372368950363518

namespace A038762

/-- `ogf((3-5x)/(1-6x+x^2))` -/
def P7729372368950363518.Spec : Prop :=
  ∀ n, P7729372368950363518.a n = A038762 n

/-- Found by the tactic `generating_function`. -/
theorem P7729372368950363518.correct : P7729372368950363518.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A038762, Nat.add_sub_cancel, A038762.P7729372368950363518.a, A038762.P13220051109249100831.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A038762

/-! ## A038762.P13220051109249100831

`6*a(n-1)-a(n-2)` with `a(0)=3, a(1)=13`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038762

/-- `6*a(n-1)-a(n-2)` -/
def P13220051109249100831.Spec : Prop :=
  ∀ n, P13220051109249100831.a n = A038762 n

theorem P13220051109249100831.correct : P13220051109249100831.Spec := by
  intro n
  simp only [A038762]

end A038762

/-! ## A038762.P10349698149170003798

`A077443(2*n+1)`
-/

namespace A038762.P10349698149170003798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077443 (2 * n + 1)

end

end A038762.P10349698149170003798

namespace A038762

/-- `A077443(2*n+1)` -/
def P10349698149170003798.Spec : Prop :=
  ∀ n, P10349698149170003798.a n = A038762 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10349698149170003798.correct : P10349698149170003798.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038762] [A038762.P10349698149170003798.a, A038762.P13220051109249100831.a] [A077443, A077443.P9244369192480918975.a, A124124, A124124.P2045263938805169186.a]

end A038762

/-! ## A038762.P9329616456067106755

`A038725(n)+A038725(n+1)`
-/

namespace A038762.P9329616456067106755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038725 n + A038725 (n + 1)

end

end A038762.P9329616456067106755

namespace A038762

/-- `A038725(n)+A038725(n+1)` -/
def P9329616456067106755.Spec : Prop :=
  ∀ n, P9329616456067106755.a n = A038762 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9329616456067106755.correct : P9329616456067106755.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038762] [A038762.P9329616456067106755.a, A038762.P13220051109249100831.a] [A038725, A038725.P11328021704514278055.a]

end A038762

/-! ## A038762.P10534532929421316661

`sqrt(2*A038761(n)²+7)`
-/

namespace A038762.P10534532929421316661
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (2 * A038761 n ^ 2 + 7 : ℝ)

end

end A038762.P10534532929421316661

namespace A038762

/-- `sqrt(2*A038761(n)²+7)` -/
def P10534532929421316661.Spec : Prop :=
  ∀ n, P10534532929421316661.a n = (A038762 n : ℝ)

end A038762

/-! ## A038762.P15596697534729707752

`floor(a(n-1)/(3-sqrt(8)))` with `a(0)=3, a(1)=13`
-/

namespace A038762.P15596697534729707752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 13] fun n a =>
  ⌊(a (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ))⌋

end

end A038762.P15596697534729707752

namespace A038762

/-- `floor(a(n-1)/(3-sqrt(8)))` -/
def P15596697534729707752.Spec : Prop :=
  ∀ n, P15596697534729707752.a n = A038762 n

end A038762

/-! ## A038762.P271877414995352433

`record[a(n-2)-a(n-1)-a(n-1)]` with `a(0)=3, a(1)=1, a(2)=3`
-/

namespace A038762.P271877414995352433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 1, 3] fun n f1 =>
  f1 (n - 2) - f1 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038762.P271877414995352433

namespace A038762

/-- `record[a(n-2)-a(n-1)-a(n-1)]` -/
def P271877414995352433.Spec : Prop :=
  ∀ n, P271877414995352433.a n = A038762 n

end A038762

/-! ## A038762.P14918973028335340136

`A135532(Δ[n²])`
-/

namespace A038762.P14918973028335340136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135532 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A038762.P14918973028335340136

namespace A038762

/-- `A135532(Δ[n²])` -/
def P14918973028335340136.Spec : Prop :=
  ∀ n, P14918973028335340136.a n = A038762 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14918973028335340136.correct : P14918973028335340136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038762] [A038762.P14918973028335340136.f1, A038762.P14918973028335340136.a, A038762.P13220051109249100831.a] [A135532, A135532.P12657360719891866015.a]

end A038762

/-! ## A038762.P5870533438600412261

`Δ[A353580(2*n)]`
-/

namespace A038762.P5870533438600412261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353580 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A038762.P5870533438600412261

namespace A038762

/-- `Δ[A353580(2*n)]` -/
def P5870533438600412261.Spec : Prop :=
  ∀ n, P5870533438600412261.a n = A038762 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5870533438600412261.correct : P5870533438600412261.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038762] [A038762.P5870533438600412261.f1, A038762.P5870533438600412261.a, A038762.P13220051109249100831.a] [A353580, A353580.P13641134155897178737.a]

end A038762

/-! ## A038762.P11820833653527294023

`Δ[A364319(2*n)]`
-/

namespace A038762.P11820833653527294023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364319 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A038762.P11820833653527294023

namespace A038762

/-- `Δ[A364319(2*n)]` -/
def P11820833653527294023.Spec : Prop :=
  ∀ n, P11820833653527294023.a n = A038762 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11820833653527294023.correct : P11820833653527294023.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038762] [A038762.P11820833653527294023.f1, A038762.P11820833653527294023.a, A038762.P13220051109249100831.a] [A364319, A364319.P2477563347350556282.a]

end A038762

/-! ## A038762.P14971872995254246761

`2*A108262(n)-3`
-/

namespace A038762.P14971872995254246761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A108262 n - 3

end

end A038762.P14971872995254246761

namespace A038762

/-- `2*A108262(n)-3` -/
def P14971872995254246761.Spec : Prop :=
  ∀ n, P14971872995254246761.a n = A038762 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14971872995254246761.correct : P14971872995254246761.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038762] [A038762.P14971872995254246761.a, A038762.P13220051109249100831.a] [A108262, A108262.P8542918929825115705.a]

end A038762

/-! ## A038762.P8758166557532174482

`A266505(4*n+2)`
-/

namespace A038762.P8758166557532174482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266505 (4 * n + 2)

end

end A038762.P8758166557532174482

namespace A038762

/-- `A266505(4*n+2)` -/
def P8758166557532174482.Spec : Prop :=
  ∀ n, P8758166557532174482.a n = A038762 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8758166557532174482.correct : P8758166557532174482.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038762] [A038762.P8758166557532174482.a, A038762.P13220051109249100831.a] [A266505, A266505.P4340666111786564972.a]

end A038762

/-! ## A038762.P9982915432456900654

`2*A212329(n+1)+3`
-/

namespace A038762.P9982915432456900654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A212329 (n + 1) + 3

end

end A038762.P9982915432456900654

namespace A038762

/-- `2*A212329(n+1)+3` -/
def P9982915432456900654.Spec : Prop :=
  ∀ n, P9982915432456900654.a n = A038762 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9982915432456900654.correct : P9982915432456900654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038762] [A038762.P9982915432456900654.a, A038762.P13220051109249100831.a] [A212329, A212329.P8497582968568519910.a]

end A038762

/-! ## A038762.P5982909462600008942

`2*A098790(2*n)+1`
-/

namespace A038762.P5982909462600008942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A098790 (2 * n) + 1

end

end A038762.P5982909462600008942

namespace A038762

/-- `2*A098790(2*n)+1` -/
def P5982909462600008942.Spec : Prop :=
  ∀ n, P5982909462600008942.a n = A038762 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5982909462600008942.correct : P5982909462600008942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038762] [A038762.P5982909462600008942.a, A038762.P13220051109249100831.a] [A098790, A098790.P1980326544701463307.a]

end A038762

/-! ## A038762.P4844289863809982761

`2*A124124(2*n+1)+1`
-/

namespace A038762.P4844289863809982761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A124124 (2 * n + 1) + 1

end

end A038762.P4844289863809982761

namespace A038762

/-- `2*A124124(2*n+1)+1` -/
def P4844289863809982761.Spec : Prop :=
  ∀ n, P4844289863809982761.a n = A038762 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4844289863809982761.correct : P4844289863809982761.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038762] [A038762.P4844289863809982761.a, A038762.P13220051109249100831.a] [A124124, A124124.P2045263938805169186.a]

end A038762

/-! ## A038762.P1196868407962915988

`2*A353580(2*n+1)-1`
-/

namespace A038762.P1196868407962915988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A353580 (2 * n + 1) - 1

end

end A038762.P1196868407962915988

namespace A038762

/-- `2*A353580(2*n+1)-1` -/
def P1196868407962915988.Spec : Prop :=
  ∀ n, P1196868407962915988.a n = A038762 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1196868407962915988.correct : P1196868407962915988.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038762] [A038762.P1196868407962915988.a, A038762.P13220051109249100831.a] [A353580, A353580.P13641134155897178737.a]

end A038762

/-! ## A038762.P9262807450100576433

`A266506(A004770(n+1))`
-/

namespace A038762.P9262807450100576433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266506 (A004770 (n + 1)).toNat

end

end A038762.P9262807450100576433

namespace A038762

/-- `A266506(A004770(n+1))` -/
def P9262807450100576433.Spec : Prop :=
  ∀ n, P9262807450100576433.a n = A038762 n

end A038762

/-! ## A038762.P10096674734394682028

`A075870(n+1)+A001541(n)`
-/

namespace A038762.P10096674734394682028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075870 (n + 1) + A001541 n

end

end A038762.P10096674734394682028

namespace A038762

/-- `A075870(n+1)+A001541(n)` -/
def P10096674734394682028.Spec : Prop :=
  ∀ n, P10096674734394682028.a n = A038762 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10096674734394682028.correct : P10096674734394682028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038762] [A038762.P10096674734394682028.a, A038762.P13220051109249100831.a] [A001541, A001541.P3730671586373433410.a, A075870, A075870.P348426227771511766.a]

end A038762

/-! ## A038762.P17996850953433407592

`A001541(n+1)-A005319(n)`
-/

namespace A038762.P17996850953433407592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001541 (n + 1) - A005319 n

end

end A038762.P17996850953433407592

namespace A038762

/-- `A001541(n+1)-A005319(n)` -/
def P17996850953433407592.Spec : Prop :=
  ∀ n, P17996850953433407592.a n = A038762 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17996850953433407592.correct : P17996850953433407592.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038762] [A038762.P17996850953433407592.a, A038762.P13220051109249100831.a] [A001541, A001541.P3730671586373433410.a, A005319, A005319.P15449255435461724459.a]

end A038762

/-! ## A038762.P4759414354930774265

`A003499(n)+A001333(2*n+1)`
-/

namespace A038762.P4759414354930774265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003499 n + A001333 (2 * n + 1)

end

end A038762.P4759414354930774265

namespace A038762

/-- `A003499(n)+A001333(2*n+1)` -/
def P4759414354930774265.Spec : Prop :=
  ∀ n, P4759414354930774265.a n = A038762 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4759414354930774265.correct : P4759414354930774265.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038762] [A038762.P4759414354930774265.a, A038762.P13220051109249100831.a] [A001333, A001333.P7655660048620087713.a, A003499, A003499.P14975825228902094244.a]

end A038762

/-!
# A038763: Triangular matrix arising in enumeration of catafusenes, read by rows.

The programs for A038763, the canonical program `A038763.P13227257834936339086` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038763 has offset 0).

The definition of A038763 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038763.P13227257834936339086

`T(n-1,k-1)*3+T(n-1,k)` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038763

/-- `T(n-1,k-1)*3+T(n-1,k)` -/
def P13227257834936339086.Spec : Prop :=
  ∀ n, (P13227257834936339086.a n : ℤ) = A038763 n

theorem P13227257834936339086.correct : P13227257834936339086.Spec := by
  intro n
  simp only [A038763]

end A038763

/-! ## A038763.P17202676931010058321

`A136158(C(row(n)+1, 2)+row(n)-col(n))`
-/

namespace A038763.P17202676931010058321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136158 ((Nat.choose (SequenceMachineLib.triRow n + 1) 2 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A038763.P17202676931010058321

namespace A038763

/-- `A136158(C(row(n)+1, 2)+row(n)-col(n))` -/
def P17202676931010058321.Spec : Prop :=
  ∀ n, P17202676931010058321.a n = A038763 n

end A038763

/-! ## A038763.P2386827516764578542

`4*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A038763.P2386827516764578542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  4 * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n)

end

end A038763.P2386827516764578542

namespace A038763

/-- `4*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` -/
def P2386827516764578542.Spec : Prop :=
  ∀ n, P2386827516764578542.a n = A038763 n

end A038763

/-! ## A038763.P7679074682235419460

`T(n-1,k)+T(n-1,k-1)+T(n-1,k-1)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A038763.P7679074682235419460
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpLeft a n

end

end A038763.P7679074682235419460

namespace A038763

/-- `T(n-1,k)+T(n-1,k-1)+T(n-1,k-1)+T(n-1,k-1)` -/
def P7679074682235419460.Spec : Prop :=
  ∀ n, (P7679074682235419460.a n : ℤ) = A038763 n

end A038763

/-! ## A038763.P9929354483075754293

`A193730(n)/A130321(n)`
-/

namespace A038763.P9929354483075754293
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193730 n : ℚ) / (A130321 n : ℚ)

end

end A038763.P9929354483075754293

namespace A038763

/-- `A193730(n)/A130321(n)` -/
def P9929354483075754293.Spec : Prop :=
  ∀ n, P9929354483075754293.a n = (A038763 n : ℚ)

end A038763

/-! ## A038763.P803110892873645736

`2*A193722(n)-A013610(n)`
-/

namespace A038763.P803110892873645736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A193722 n - A013610 n

end

end A038763.P803110892873645736

namespace A038763

/-- `2*A193722(n)-A013610(n)` -/
def P803110892873645736.Spec : Prop :=
  ∀ n, P803110892873645736.a n = A038763 n

end A038763

/-! ## A038763.P9239801652921403423

`A136158(row(n)*(row(n)+3)/2-col(n))`
-/

namespace A038763.P9239801652921403423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136158 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ))).toNat

end

end A038763.P9239801652921403423

namespace A038763

/-- `A136158(row(n)*(row(n)+3)/2-col(n))` -/
def P9239801652921403423.Spec : Prop :=
  ∀ n, P9239801652921403423.a n = A038763 n

end A038763

/-! ## A038763.P827913896574334225

`abs(A164948(A114327(n)+n))`
-/

namespace A038763.P827913896574334225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A164948 (A114327 n + (n : ℤ)).toNat|

end

end A038763.P827913896574334225

namespace A038763

/-- `abs(A164948(A114327(n)+n))` -/
def P827913896574334225.Spec : Prop :=
  ∀ n, P827913896574334225.a n = A038763 n

end A038763

/-! ## A038763.P8895425311551177998

`abs(A164948(A038722(n+1)-1))`
-/

namespace A038763.P8895425311551177998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A164948 (A038722 (n + 1) - 1).toNat|

end

end A038763.P8895425311551177998

namespace A038763

/-- `abs(A164948(A038722(n+1)-1))` -/
def P8895425311551177998.Spec : Prop :=
  ∀ n, P8895425311551177998.a n = A038763 n

end A038763

/-! ## A038763.P9705783287334732002

`A097807(n)*A164948(A061579(n))`
-/

namespace A038763.P9705783287334732002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A164948 (A061579 n).toNat

end

end A038763.P9705783287334732002

namespace A038763

/-- `A097807(n)*A164948(A061579(n))` -/
def P9705783287334732002.Spec : Prop :=
  ∀ n, P9705783287334732002.a n = A038763 n

end A038763

/-! ## A038763.P13648870890483111161

`gcd(A000038(n), A164948(A061579(n)))`
-/

namespace A038763.P13648870890483111161
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A164948 (A061579 n).toNat)

end

end A038763.P13648870890483111161

namespace A038763

/-- `gcd(A000038(n), A164948(A061579(n)))` -/
def P13648870890483111161.Spec : Prop :=
  ∀ n, (P13648870890483111161.a n : ℤ) = A038763 n

end A038763

/-! ## A038763.P3400111491985844963

`lcm(A020985(n), A164948(A061579(n)))`
-/

namespace A038763.P3400111491985844963
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A164948 (A061579 n).toNat)

end

end A038763.P3400111491985844963

namespace A038763

/-- `lcm(A020985(n), A164948(A061579(n)))` -/
def P3400111491985844963.Spec : Prop :=
  ∀ n, (P3400111491985844963.a n : ℤ) = A038763 n

end A038763

/-! ## A038763.P17206987030845002656

`abs(A164948(A023443(A038722(n+1))))`
-/

namespace A038763.P17206987030845002656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A164948 (A023443 (A038722 (n + 1)).toNat).toNat|

end

end A038763.P17206987030845002656

namespace A038763

/-- `abs(A164948(A023443(A038722(n+1))))` -/
def P17206987030845002656.Spec : Prop :=
  ∀ n, P17206987030845002656.a n = A038763 n

end A038763

/-!
# A038764: a(n) = (9*n^2 + 3*n + 2)/2.

The programs for A038764, the canonical program `A038764.P6106227716071050696` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038764 has offset 0).

The definition of A038764 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A038764.anchor (n : ℕ) : (A038764 n : ℚ) = (9 * n ^ 2 + 3 * n + 2 : ℚ) / 2` in `Proof.A038.A038764`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A038764.P1120331209707112370

`ogf((1+4x+4x^2)/(1-3x+3x^2-x^3))`
-/

namespace A038764.P1120331209707112370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 4] [1, -3, 3, -1] n

end

end A038764.P1120331209707112370

namespace A038764

/-- `ogf((1+4x+4x^2)/(1-3x+3x^2-x^3))` -/
def P1120331209707112370.Spec : Prop :=
  ∀ n, P1120331209707112370.a n = A038764 n

end A038764

/-! ## A038764.P14215064194449549955

`n*(9*n+3)/2+1`
-/

namespace A038764.P14215064194449549955
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (9 * n + 3) : ℚ) / 2 + 1

end

end A038764.P14215064194449549955

namespace A038764

/-- `n*(9*n+3)/2+1` -/
def P14215064194449549955.Spec : Prop :=
  ∀ n, P14215064194449549955.a n = (A038764 n : ℚ)

end A038764

/-! ## A038764.P6106227716071050696

`(9*n²+3*n+2)/2`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038764

/-- `(9*n²+3*n+2)/2` -/
def P6106227716071050696.Spec : Prop :=
  ∀ n, P6106227716071050696.a n = (A038764 n : ℚ)

end A038764

/-! ## A038764.P7026503092808475505

`a(n-1)+3*(3*n-1)` with `a(0)=1`
-/

namespace A038764.P7026503092808475505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 3 * ((3 * n : ℤ) - 1)

end

end A038764.P7026503092808475505

namespace A038764

/-- `a(n-1)+3*(3*n-1)` -/
def P7026503092808475505.Spec : Prop :=
  ∀ n, P7026503092808475505.a n = A038764 n

end A038764

/-! ## A038764.P12131453503968960802

`∑{#}[2, C(3*n, #)]`
-/

namespace A038764.P12131453503968960802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (3 * n) k

end

end A038764.P12131453503968960802

namespace A038764

/-- `∑{#}[2, C(3*n, #)]` -/
def P12131453503968960802.Spec : Prop :=
  ∀ n, (P12131453503968960802.a n : ℤ) = A038764 n

end A038764

/-! ## A038764.P6373700349510408265

`1+C(1+3*n, 2)`
-/

namespace A038764.P6373700349510408265
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.choose (1 + 3 * n) 2

end

end A038764.P6373700349510408265

namespace A038764

/-- `1+C(1+3*n, 2)` -/
def P6373700349510408265.Spec : Prop :=
  ∀ n, (P6373700349510408265.a n : ℤ) = A038764 n

end A038764

/-! ## A038764.P16808673984962275730

`∑[a(n-1)+9]` with `a(0)=1, a(1)=6`
-/

namespace A038764.P16808673984962275730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n f1 =>
  f1 (n - 1) + 9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038764.P16808673984962275730

namespace A038764

/-- `∑[a(n-1)+9]` -/
def P16808673984962275730.Spec : Prop :=
  ∀ n, (P16808673984962275730.a n : ℤ) = A038764 n

end A038764

/-! ## A038764.P16188329648338963269

`∑[ogf((1+4x+4x^2)/(1-2x+x^2))]`
-/

namespace A038764.P16188329648338963269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 4] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038764.P16188329648338963269

namespace A038764

/-- `∑[ogf((1+4x+4x^2)/(1-2x+x^2))]` -/
def P16188329648338963269.Spec : Prop :=
  ∀ n, P16188329648338963269.a n = A038764 n

end A038764

/-! ## A038764.P17086370021930476823

`4-∑[a(n-1)-9]` with `a(0)=3`
-/

namespace A038764.P17086370021930476823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) - 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038764.P17086370021930476823

namespace A038764

/-- `4-∑[a(n-1)-9]` -/
def P17086370021930476823.Spec : Prop :=
  ∀ n, P17086370021930476823.a n = A038764 n

end A038764

/-! ## A038764.P7329290822262959517

`a(n-1)+9*n-3` with `a(0)=1`
-/

namespace A038764.P7329290822262959517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (9 * n : ℤ) - 3

end

end A038764.P7329290822262959517

namespace A038764

/-- `a(n-1)+9*n-3` -/
def P7329290822262959517.Spec : Prop :=
  ∀ n, P7329290822262959517.a n = A038764 n

end A038764

/-! ## A038764.P9617441087786925293

`floor(9*n-(3-a(n-1)))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A038764.P9617441087786925293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (9 * n : ℤ) - (3 - a (n - 1))

end

end A038764.P9617441087786925293

namespace A038764

/-- `floor(9*n-(3-a(n-1)))` -/
def P9617441087786925293.Spec : Prop :=
  ∀ n, P9617441087786925293.a n = A038764 n

end A038764

/-! ## A038764.P15971660330546380517

`∑[A122709(n)]`
-/

namespace A038764.P15971660330546380517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122709 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038764.P15971660330546380517

namespace A038764

/-- `∑[A122709(n)]` -/
def P15971660330546380517.Spec : Prop :=
  ∀ n, P15971660330546380517.a n = A038764 n

end A038764

/-! ## A038764.P12624098605521615052

`ceil(A082040(n)/2)`
-/

namespace A038764.P12624098605521615052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A082040 n : ℚ) / 2⌉

end

end A038764.P12624098605521615052

namespace A038764

/-- `ceil(A082040(n)/2)` -/
def P12624098605521615052.Spec : Prop :=
  ∀ n, P12624098605521615052.a n = A038764 n

end A038764

/-! ## A038764.P14719984381955883658

`A086640(n+1)%A235332(n)`
-/

namespace A038764.P14719984381955883658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A086640 (n + 1)) (A235332 n)

end

end A038764.P14719984381955883658

namespace A038764

/-- `A086640(n+1)%A235332(n)` -/
def P14719984381955883658.Spec : Prop :=
  ∀ n, P14719984381955883658.a n = A038764 n

end A038764

/-! ## A038764.P5022171821986475472

`A386906(n+1)%A062123(n)`
-/

namespace A038764.P5022171821986475472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A386906 (n + 1)) (A062123 n)

end

end A038764.P5022171821986475472

namespace A038764

/-- `A386906(n+1)%A062123(n)` -/
def P5022171821986475472.Spec : Prop :=
  ∀ n, P5022171821986475472.a n = A038764 n

end A038764

/-! ## A038764.P15615285663380677095

`A185939(n+1)%A283394(n)`
-/

namespace A038764.P15615285663380677095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A185939 (n + 1)) (A283394 n)

end

end A038764.P15615285663380677095

namespace A038764

/-- `A185939(n+1)%A283394(n)` -/
def P15615285663380677095.Spec : Prop :=
  ∀ n, P15615285663380677095.a n = A038764 n

end A038764

/-! ## A038764.P6563587171882007031

`record[∑[n+1]-lcm(3, n)]`
-/

namespace A038764.P6563587171882007031
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (Nat.lcm 3 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038764.P6563587171882007031

namespace A038764

/-- `record[∑[n+1]-lcm(3, n)]` -/
def P6563587171882007031.Spec : Prop :=
  ∀ n, P6563587171882007031.a n = A038764 n

end A038764

/-! ## A038764.P7850503663624441365

`A000124(3*n)`
-/

namespace A038764.P7850503663624441365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (3 * n)

end

end A038764.P7850503663624441365

namespace A038764

/-- `A000124(3*n)` -/
def P7850503663624441365.Spec : Prop :=
  ∀ n, P7850503663624441365.a n = A038764 n

end A038764

/-! ## A038764.P11351857749394855811

`sqrt(A086601(3*n))`
-/

namespace A038764.P11351857749394855811
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A086601 (3 * n) : ℝ)

end

end A038764.P11351857749394855811

namespace A038764

/-- `sqrt(A086601(3*n))` -/
def P11351857749394855811.Spec : Prop :=
  ∀ n, P11351857749394855811.a n = (A038764 n : ℝ)

end A038764

/-! ## A038764.P7537502386389643433

`A342939(3*n+1)`
-/

namespace A038764.P7537502386389643433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342939 (3 * n + 1)

end

end A038764.P7537502386389643433

namespace A038764

/-- `A342939(3*n+1)` -/
def P7537502386389643433.Spec : Prop :=
  ∀ n, P7537502386389643433.a n = A038764 n

end A038764

/-!
# A038765: Next-to-last diagonal of A024462.

The programs for A038765, the canonical program `A038765.P10375169158108185938` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038765 has offset 0).

The definition of A038765 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038765.P8657747390987115174

`ogf((1-4x+4x^2)/(1-6x+9x^2))`
-/

namespace A038765.P8657747390987115174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 4] [1, -6, 9] n

end

end A038765.P8657747390987115174

namespace A038765

/-- `ogf((1-4x+4x^2)/(1-6x+9x^2))` -/
def P8657747390987115174.Spec : Prop :=
  ∀ n, P8657747390987115174.a n = A038765 n

/-- Found by the tactic `generating_function`. -/
theorem P8657747390987115174.correct : P8657747390987115174.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A038765, Nat.add_sub_cancel, A038765.P8657747390987115174.a, A038765.P10375169158108185938.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A038765

/-! ## A038765.P13493495250849275829

`ceil(1/9*3^n*(5+n))`
-/

namespace A038765.P13493495250849275829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(1 : ℚ) / 9 * (3 ^ n : ℚ) * (5 + n : ℚ)⌉

end

end A038765.P13493495250849275829

namespace A038765

/-- `ceil(1/9*3^n*(5+n))` -/
def P13493495250849275829.Spec : Prop :=
  ∀ n, P13493495250849275829.a n = A038765 n

end A038765

/-! ## A038765.P10375169158108185938

`6*a(n-1)-9*a(n-2)` with `a(0)=1, a(1)=2, a(2)=7`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038765

/-- `6*a(n-1)-9*a(n-2)` -/
def P10375169158108185938.Spec : Prop :=
  ∀ n, P10375169158108185938.a n = A038765 n

theorem P10375169158108185938.correct : P10375169158108185938.Spec := by
  intro n
  simp only [A038765]

end A038765

/-! ## A038765.P11047592917338578670

`(3/(n+4)+3)*a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A038765.P11047592917338578670
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (3 / (n + 4 : ℚ) + 3) * a (n - 1)

end

end A038765.P11047592917338578670

namespace A038765

/-- `(3/(n+4)+3)*a(n-1)` -/
def P11047592917338578670.Spec : Prop :=
  ∀ n, P11047592917338578670.a n = (A038765 n : ℚ)

end A038765

/-! ## A038765.P13176584619485181247

`3^(n-2)+3*a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A038765.P13176584619485181247
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ) + 3 * a (n - 1)

end

end A038765.P13176584619485181247

namespace A038765

/-- `3^(n-2)+3*a(n-1)` -/
def P13176584619485181247.Spec : Prop :=
  ∀ n, P13176584619485181247.a n = (A038765 n : ℚ)

end A038765

/-! ## A038765.P16504329111317946268

`A126184(n)-A140429(n)`
-/

namespace A038765.P16504329111317946268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126184 n - A140429 n

end

end A038765.P16504329111317946268

namespace A038765

/-- `A126184(n)-A140429(n)` -/
def P16504329111317946268.Spec : Prop :=
  ∀ n, P16504329111317946268.a n = A038765 n

end A038765

/-! ## A038765.P6676720847168797020

`∑{#}[n, A133494(#)*A133494(n-#)]`
-/

namespace A038765.P6676720847168797020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A133494 k * A133494 (n - k)

end

end A038765.P6676720847168797020

namespace A038765

/-- `∑{#}[n, A133494(#)*A133494(n-#)]` -/
def P6676720847168797020.Spec : Prop :=
  ∀ n, P6676720847168797020.a n = A038765 n

end A038765

/-! ## A038765.P8265404267709454233

`A027471(A028310(n))+A025192(n)`
-/

namespace A038765.P8265404267709454233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027471 (A028310 n).toNat + A025192 n

end

end A038765.P8265404267709454233

namespace A038765

/-- `A027471(A028310(n))+A025192(n)` -/
def P8265404267709454233.Spec : Prop :=
  ∀ n, P8265404267709454233.a n = A038765 n

end A038765

/-! ## A038765.P7403502806600741136

`A027471(A028310(n))+∑[A052156(n)]`
-/

namespace A038765.P7403502806600741136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052156 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027471 (A028310 n).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038765.P7403502806600741136

namespace A038765

/-- `A027471(A028310(n))+∑[A052156(n)]` -/
def P7403502806600741136.Spec : Prop :=
  ∀ n, P7403502806600741136.a n = A038765 n

end A038765

/-! ## A038765.P13412705445778756015

`A027471(n+1)+A120926(n+1)-A229277(n)`
-/

namespace A038765.P13412705445778756015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027471 (n + 1) + (A120926 (n + 1) - A229277 n)

end

end A038765.P13412705445778756015

namespace A038765

/-- `A027471(n+1)+A120926(n+1)-A229277(n)` -/
def P13412705445778756015.Spec : Prop :=
  ∀ n, P13412705445778756015.a n = A038765 n

end A038765

/-! ## A038765.P11854384853895025171

`A024462(∑[n+2]-1)`
-/

namespace A038765.P11854384853895025171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024462 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A038765.P11854384853895025171

namespace A038765

/-- `A024462(∑[n+2]-1)` -/
def P11854384853895025171.Spec : Prop :=
  ∀ n, P11854384853895025171.a n = A038765 n

end A038765

/-!
# A038767: Numbers k for which k-th primorial + square of (k+1)-th prime is also a prime.

The programs for A038767, there is no canonical definition to state claims against.
-/

/-! ## A038767.P2645425542223919064

`A000720(sqrt(A245694(n+1))-1)`
-/

namespace A038767.P2645425542223919064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (SequenceMachineLib.roundAway (Real.sqrt (A245694 (n + 1) : ℝ) - 1)).toNat

end

end A038767.P2645425542223919064

/-! ## A038767.P10013558409560851982

`A033270(sqrt(A245694(n+1)))`
-/

namespace A038767.P10013558409560851982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033270 (SequenceMachineLib.roundAway (Real.sqrt (A245694 (n + 1) : ℝ))).toNat

end

end A038767.P10013558409560851982

/-! ## A038767.P13128382745327012564

`A079067(sqrt(A245694(n+1)))`
-/

namespace A038767.P13128382745327012564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079067 (SequenceMachineLib.roundAway (Real.sqrt (A245694 (n + 1) : ℝ))).toNat

end

end A038767.P13128382745327012564

/-! ## A038767.P11936732486532233151

`A257541(sqrt(A245694(n+1)))`
-/

namespace A038767.P11936732486532233151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257541 (SequenceMachineLib.roundAway (Real.sqrt (A245694 (n + 1) : ℝ))).toNat

end

end A038767.P11936732486532233151

/-! ## A038767.P14262151929616967398

`A277322(sqrt(A245694(n+1)))`
-/

namespace A038767.P14262151929616967398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277322 (SequenceMachineLib.roundAway (Real.sqrt (A245694 (n + 1) : ℝ))).toNat

end

end A038767.P14262151929616967398

/-!
# A038768: Primes of the form A002110(k) + prime(k+1)^2.

The programs for A038768, there is no canonical definition to state claims against.
-/

/-! ## A038768.P7902238982904006282

`A038773(A038767(n+1))`
-/

namespace A038768.P7902238982904006282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038773 (A038767 (n + 1)).toNat

end

end A038768.P7902238982904006282

/-!
# A038769: Number of digits of n which are divisors of n.

The programs for A038769, there is no canonical definition to state claims against.
-/

/-! ## A038769.P5233174229343247582

`A055640(1+n)-A055639(n+1)`
-/

namespace A038769.P5233174229343247582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055640 (1 + n) - A055639 (n + 1)

end

end A038769.P5233174229343247582

/-! ## A038769.P9902611943584635496

`A055642(A004719(n+1))-A055639(n+1)`
-/

namespace A038769.P9902611943584635496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A004719 (n + 1)).toNat - A055639 (n + 1)

end

end A038769.P9902611943584635496

/-! ## A038769.P7443125284654993141

`A055640(n+1)-A055640(A347323(n+1))`
-/

namespace A038769.P7443125284654993141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055640 (n + 1) - A055640 (A347323 (n + 1)).toNat

end

end A038769.P7443125284654993141

/-! ## A038769.P10714931441612737209

`A098378(n+1)-A055639(n+1)`
-/

namespace A038769.P10714931441612737209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098378 (n + 1) - A055639 (n + 1)

end

end A038769.P10714931441612737209

/-! ## A038769.P18433213780958826901

`A098378(n+1)+A055639(n+1)*A057428(n)`
-/

namespace A038769.P18433213780958826901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098378 (n + 1) + A055639 (n + 1) * A057428 n

end

end A038769.P18433213780958826901

/-!
# A038770: Numbers divisible by at least one of their digits.

The programs for A038770, there is no canonical definition to state claims against.
-/

/-! ## A038770.P6370887206737656327

`comp[A038772(n+1)-1]+1`
-/

namespace A038770.P6370887206737656327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038772 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A038770.P6370887206737656327

/-! ## A038770.P17344464751748701233

`∪[A011531(n+1), A185186(n+1)]`
-/

namespace A038770.P17344464751748701233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011531 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185186 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A038770.P17344464751748701233

/-! ## A038770.P10517814664641940777

`∪[A185186(n+1), A263314(n+1)]`
-/

namespace A038770.P10517814664641940777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185186 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263314 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A038770.P10517814664641940777

/-! ## A038770.P12011466524519797394

`lt[0, A038769(n+1)]+1`
-/

namespace A038770.P12011466524519797394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038769 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A038770.P12011466524519797394

/-! ## A038770.P16570869686183960493

`lt[A121042(n+1), 10]+1`
-/

namespace A038770.P16570869686183960493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121042 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A038770.P16570869686183960493

/-! ## A038770.P13220782791917046870

`lt[0, 1/a(A038769(n))]` with `a(0)=-1, a(1)=4`
-/

namespace A038770.P13220782791917046870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℚ := SequenceMachineLib.rec [-1, 4] fun n f2 =>
  1 / f2 (A038769 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A038770.P13220782791917046870

/-! ## A038770.P8685363434147588692

`eq[1, A000030(a(A038769(n)))]` with `a(0)=2, a(1)=1`
-/

namespace A038770.P8685363434147588692
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f2 =>
  A000030 (f2 (A038769 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A038770.P8685363434147588692

/-! ## A038770.P12212170808251892161

`eq[1, A007602(a(A038769(n)))]` with `a(0)=2, a(1)=1`
-/

namespace A038770.P12212170808251892161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f2 =>
  A007602 (f2 (A038769 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A038770.P12212170808251892161

/-! ## A038770.P16668908160655305647

`eq[1, A034709(a(A038769(n)))]` with `a(0)=2, a(1)=1`
-/

namespace A038770.P16668908160655305647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f2 =>
  A034709 (f2 (A038769 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A038770.P16668908160655305647

/-! ## A038770.P10122232471094999211

`eq[1, A034837(a(A038769(n)))]` with `a(0)=2, a(1)=1`
-/

namespace A038770.P10122232471094999211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f2 =>
  A034837 (f2 (A038769 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A038770.P10122232471094999211

/-! ## A038770.P17410910445412234717

`eq[1, A034838(a(A038769(n)))]` with `a(0)=2, a(1)=1`
-/

namespace A038770.P17410910445412234717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f2 =>
  A034838 (f2 (A038769 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A038770.P17410910445412234717

/-!
# A038771: a(n) is the smallest composite number c such that A002110(n) + c is prime.

The programs for A038771, there is no canonical definition to state claims against.
-/

/-! ## A038771.P10868588864580351418

`A076281(A094024(n))+A001248(n+1)`
-/

namespace A038771.P10868588864580351418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076281 (A094024 n).toNat + A001248 (n + 1)

end

end A038771.P10868588864580351418

/-! ## A038771.P1676606557688259975

`A319626(A001248(n+1)*A376020(n+1))`
-/

namespace A038771.P1676606557688259975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319626 (A001248 (n + 1) * A376020 (n + 1)).toNat

end

end A038771.P1676606557688259975

/-! ## A038771.P12459130214774024631

`A179312(A001248(n+1)*A163327(2*(n+2)))`
-/

namespace A038771.P12459130214774024631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179312 (A001248 (n + 1) * A163327 (2 * (n + 2))).toNat

end

end A038771.P12459130214774024631

/-!
# A038772: Numbers not divisible by any of their digits.

The programs for A038772, there is no canonical definition to state claims against.
-/

/-! ## A038772.P2408934671444799000

`eq[0, A038769(n+1)]+1`
-/

namespace A038772.P2408934671444799000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038769 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A038772.P2408934671444799000

/-! ## A038772.P8618089940801674739

`eq[1, 1-a(A038769(n))]` with `a(0)=0, a(1)=2`
-/

namespace A038772.P8618089940801674739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f2 =>
  1 - f2 (A038769 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A038772.P8618089940801674739

/-! ## A038772.P2271186419158626749

`comp[A038770(1+n)-1]+1`
-/

namespace A038772.P2271186419158626749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038770 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A038772.P2271186419158626749

/-! ## A038772.P94222762413974028

`lt[A038769(A028310(n)), 1]`
-/

namespace A038772.P94222762413974028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038769 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A038772.P94222762413974028

/-! ## A038772.P15407714317793471313

`A153152(eq[0, A038769(n+1)])`
-/

namespace A038772.P15407714317793471313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038769 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A038772.P15407714317793471313

/-! ## A038772.P760982391144399012

`lt[A038769(A004277(n)-n), 1]`
-/

namespace A038772.P760982391144399012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038769 (A004277 n - (n : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A038772.P760982391144399012

/-! ## A038772.P8487622001509734351

`eq[0, A038769(A138153(n+1))]`
-/

namespace A038772.P8487622001509734351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038769 (A138153 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A038772.P8487622001509734351

/-! ## A038772.P16122665607914402719

`∪[A342844(n+1), A382237(n+1)]`
-/

namespace A038772.P16122665607914402719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342844 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382237 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A038772.P16122665607914402719

/-! ## A038772.P9127327370519114117

`∪[A342844(n+1), A382239(n+1)]`
-/

namespace A038772.P9127327370519114117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342844 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382239 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A038772.P9127327370519114117

/-! ## A038772.P11528980934078523738

`eq[0, A038769(A233583(n+1))]`
-/

namespace A038772.P11528980934078523738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038769 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A038772.P11528980934078523738

/-!
# A038773: a(n) is the smallest prime of the form Q + c, where Q is the n-th primorial and c is a composite >= prime(n+1)^2.

The programs for A038773, there is no canonical definition to state claims against.
-/

/-! ## A038773.P10401042111012941864

`A038771(1+n)+A002110(n+1)`
-/

namespace A038773.P10401042111012941864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038771 (1 + n) + A002110 (n + 1)

end

end A038773.P10401042111012941864

/-! ## A038773.P6823422580724397715

`A038771(n+1)+∏[A000040(n+1)]`
-/

namespace A038773.P6823422580724397715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038771 (n + 1) + ∏ j ∈ Finset.range (n + 1), f1 j

end

end A038773.P6823422580724397715

/-! ## A038773.P10742640515848714842

`A035345(n+1)+A038771(n+1)-A005235(n+1)`
-/

namespace A038773.P10742640515848714842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035345 (n + 1) + (A038771 (n + 1) - A005235 (n + 1))

end

end A038773.P10742640515848714842

/-!
# A038775: a(n) is the number of cycles of the permutation that converts forest(n) of depth-first planar planted binary trees into breadth-first representation.

The programs for A038775, there is no canonical definition to state claims against.
-/

/-! ## A038775.P2501633686582455693

`∑[dr(A124094(A002160(n)))]`
-/

namespace A038775.P2501633686582455693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A124094 (A002160 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038775.P2501633686582455693

/-! ## A038775.P5157989829371506244

`∑[dr(A151573(A218957(n)))]`
-/

namespace A038775.P5157989829371506244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A151573 (A218957 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038775.P5157989829371506244

/-! ## A038775.P8047192253785579091

`∑[dr(A326135(A000984(n)+2))]`
-/

namespace A038775.P8047192253785579091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A326135 (A000984 n + 2).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038775.P8047192253785579091

/-! ## A038775.P12864949512057449729

`A052955(n)+A001222(A207828(n))`
-/

namespace A038775.P12864949512057449729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 n + A001222 (A207828 n).toNat

end

end A038775.P12864949512057449729

/-! ## A038775.P6579248512903408209

`A133263(n)-A268341(A081348(n))`
-/

namespace A038775.P6579248512903408209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133263 n - A268341 (A081348 n).toNat

end

end A038775.P6579248512903408209

/-!
# A038776: The sequence a[1] to a[ cat[n] ] is the permutation that converts forest[n] of depth-first planar planted binary trees into breadth-first representation.

The programs for A038776, there is no canonical definition to state claims against.
-/

/-! ## A038776.P16181923373507577690

`fo[A070041(n+1)-1]+1`
-/

namespace A038776.P16181923373507577690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070041 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A038776.P16181923373507577690

/-!
# A038778: Circulant directed p^2-graphs up to rotations only, indexed by odd primes p.

The programs for A038778, there is no canonical definition to state claims against.
-/

/-! ## A038778.P16559676049424234755

`A056391(A065091(n+1)²)`
-/

namespace A038778.P16559676049424234755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056391 (A065091 (n + 1) ^ 2).toNat

end

end A038778.P16559676049424234755

/-!
# A038779: An intermediate sequence for nonisomorphic circulant directed p^2-graphs, indexed by odd primes p.

The programs for A038779, there is no canonical definition to state claims against.
-/

/-! ## A038779.P9336757452236063840

`A001868(A006093(n+2))`
-/

namespace A038779.P9336757452236063840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001868 (A006093 (n + 2)).toNat

end

end A038779.P9336757452236063840

/-! ## A038779.P5151587678960440066

`A106367(A039915(n+2))`
-/

namespace A038779.P5151587678960440066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106367 (A039915 (n + 2)).toNat

end

end A038779.P5151587678960440066

/-!
# A038780: An intermediate sequence for counting nonisomorphic circulant directed p^2-graphs, indexed by odd primes p.

The programs for A038780, there is no canonical definition to state claims against.
-/

/-! ## A038780.P13144888935040656831

`A049297(A000040(n+2))²`
-/

namespace A038780.P13144888935040656831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049297 (A000040 (n + 2)).toNat ^ 2

end

end A038780.P13144888935040656831

/-! ## A038780.P15952621306342746054

`A056391(p?[2*n+1])²`
-/

namespace A038780.P15952621306342746054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056391 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)) ^ 2

end

end A038780.P15952621306342746054

/-! ## A038780.P17881375457041066550

`A056391(A065091(n+1))²`
-/

namespace A038780.P17881375457041066550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056391 (A065091 (n + 1)).toNat ^ 2

end

end A038780.P17881375457041066550

/-! ## A038780.P4430797162004500753

`A000031(A006093(n+2))²`
-/

namespace A038780.P4430797162004500753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000031 (A006093 (n + 2)).toNat ^ 2

end

end A038780.P4430797162004500753

/-! ## A038780.P9993833804228969485

`A056391(A008578(n+3))²`
-/

namespace A038780.P9993833804228969485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056391 (A008578 (n + 3)).toNat ^ 2

end

end A038780.P9993833804228969485

/-!
# A038782: Circulant undirected p^2-graphs up to rotations only, indexed by odd primes p.

The programs for A038782, there is no canonical definition to state claims against.
-/

/-! ## A038782.P17921420567621713258

`A038790(n+1)+A038786(n+1)`
-/

namespace A038782.P17921420567621713258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038790 (n + 1) + A038786 (n + 1)

end

end A038782.P17921420567621713258

/-!
# A038783: An intermediate sequence for nonisomorphic circulant undirected p^2-graphs, indexed by odd primes p.

The programs for A038783, there is no canonical definition to state claims against.
-/

/-! ## A038783.P12440965244346572125

`A001868(record[A285982(n)])`
-/

namespace A038783.P12440965244346572125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285982 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001868 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A038783.P12440965244346572125

/-! ## A038783.P2359246513197607158

`A038791(n+2)+A038787(n+1)`
-/

namespace A038783.P2359246513197607158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038791 (n + 2) + A038787 (n + 1)

end

end A038783.P2359246513197607158

/-! ## A038783.P11211792730149214826

`A038787(n+1)+A038787(n+1)-A061848(n+3)`
-/

namespace A038783.P11211792730149214826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038787 (n + 1) + A038787 (n + 1) - A061848 (n + 3)

end

end A038783.P11211792730149214826

/-! ## A038783.P16403937149294141285

`A061848(n+3)+A038791(n+2)+A038791(n+2)`
-/

namespace A038783.P16403937149294141285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061848 (n + 3) + A038791 (n + 2) + A038791 (n + 2)

end

end A038783.P16403937149294141285

/-! ## A038783.P13429805687459696044

`A184277(A061066(n+2))`
-/

namespace A038783.P13429805687459696044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184277 (A061066 (n + 2)).toNat

end

end A038783.P13429805687459696044

/-!
# A038784: An intermediate sequence for nonisomorphic circulant undirected p^2-graphs, indexed by odd primes p.

The programs for A038784, there is no canonical definition to state claims against.
-/

/-! ## A038784.P3831343018396301014

`A000031(record[A285982(n)])²`
-/

namespace A038784.P3831343018396301014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285982 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000031 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat ^ 2

end

end A038784.P3831343018396301014

/-! ## A038784.P10469172734644874298

`A000031(A005097(1+n))²`
-/

namespace A038784.P10469172734644874298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000031 (A005097 (1 + n)).toNat ^ 2

end

end A038784.P10469172734644874298

/-! ## A038784.P15386952504587133583

`A000031(record[A349136(n+1)])²`
-/

namespace A038784.P15386952504587133583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349136 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000031 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat ^ 2

end

end A038784.P15386952504587133583

/-! ## A038784.P12122518462627844367

`A000031(record[A023022(n+2)])²`
-/

namespace A038784.P12122518462627844367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000031 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat ^ 2

end

end A038784.P12122518462627844367

/-! ## A038784.P3394273014286783503

`A000031(A006254(n+1)-1)²`
-/

namespace A038784.P3394273014286783503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000031 (A006254 (n + 1) - 1).toNat ^ 2

end

end A038784.P3394273014286783503

/-! ## A038784.P14426734483142878001

`A000031(A006093(n+2)/2)²`
-/

namespace A038784.P14426734483142878001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000031 (SequenceMachineLib.roundAway ((A006093 (n + 2) : ℚ) / 2)).toNat ^ 2

end

end A038784.P14426734483142878001

/-! ## A038784.P2336981504423086954

`A000031(record[A023022(n+3)])^2`
-/

namespace A038784.P2336981504423086954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000031 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat ^ 2

end

end A038784.P2336981504423086954

/-! ## A038784.P14734599824805894522

`A000031(eq[2, A000005(2*n+1)])²`
-/

namespace A038784.P14734599824805894522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000031 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) ^ 2

end

end A038784.P14734599824805894522

/-! ## A038784.P9168275876945456668

`record[A000031(A285982(2*n))*A000031(n+1)]`
-/

namespace A038784.P9168275876945456668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000031 (A285982 (2 * n)).toNat * A000031 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038784.P9168275876945456668

/-!
# A038786: Circulant self-complementary directed p^2-graphs up to rotations only, indexed by odd primes p.

The programs for A038786, there is no canonical definition to state claims against.
-/

/-! ## A038786.P12950927937448241342

`A038782(n+1)-A038790(n+1)`
-/

namespace A038786.P12950927937448241342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038782 (n + 1) - A038790 (n + 1)

end

end A038786.P12950927937448241342

/-!
# A038787: An intermediate sequence for nonisomorphic circulant self-complementary directed p^2-graphs, indexed by odd primes p.

The programs for A038787, there is no canonical definition to state claims against.
-/

/-! ## A038787.P17136544589669843642

`A038783(n+1)-A038791(n+2)`
-/

namespace A038787.P17136544589669843642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038783 (n + 1) - A038791 (n + 2)

end

end A038787.P17136544589669843642

/-! ## A038787.P17236552904064250850

`A061848(n+3)+A038791(n+2)`
-/

namespace A038787.P17236552904064250850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061848 (n + 3) + A038791 (n + 2)

end

end A038787.P17236552904064250850

/-! ## A038787.P1602896646180748533

`A001868(record[A285982(n)])-A038791(n+2)`
-/

namespace A038787.P1602896646180748533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285982 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001868 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - A038791 (n + 2)

end

end A038787.P1602896646180748533

/-! ## A038787.P5822863746733171286

`A001868(A005097(n+1))-A038791(n+2)`
-/

namespace A038787.P5822863746733171286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001868 (A005097 (n + 1)).toNat - A038791 (n + 2)

end

end A038787.P5822863746733171286

/-! ## A038787.P11011069730886829408

`A001868(A139791(n+1))-A038791(n+2)`
-/

namespace A038787.P11011069730886829408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001868 (A139791 (n + 1)).toNat - A038791 (n + 2)

end

end A038787.P11011069730886829408

/-! ## A038787.P12980975857845332799

`A001868(A130290(n+2))-A038791(n+2)`
-/

namespace A038787.P12980975857845332799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001868 (A130290 (n + 2)).toNat - A038791 (n + 2)

end

end A038787.P12980975857845332799

/-! ## A038787.P4875405494933039849

`A001868(record[A195508(n+1)])-A038791(n+2)`
-/

namespace A038787.P4875405494933039849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195508 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001868 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - A038791 (n + 2)

end

end A038787.P4875405494933039849

/-!
# A038788: Non-Cayley-isomorphic circulant self-complementary directed p^2-graphs, indexed by odd primes p.

The programs for A038788, there is no canonical definition to state claims against.
-/

/-! ## A038788.P6836696926268141685

`A000013(record[A285982(n)])²`
-/

namespace A038788.P6836696926268141685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285982 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000013 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat ^ 2

end

end A038788.P6836696926268141685

/-! ## A038788.P8355394321570457501

`A000013(A005097(1+n))²`
-/

namespace A038788.P8355394321570457501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000013 (A005097 (1 + n)).toNat ^ 2

end

end A038788.P8355394321570457501

/-! ## A038788.P10663556000587622666

`A000013(A130290(n+2))²`
-/

namespace A038788.P10663556000587622666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000013 (A130290 (n + 2)).toNat ^ 2

end

end A038788.P10663556000587622666

/-! ## A038788.P4634979561583358909

`A000013(A005097(n+1))^2`
-/

namespace A038788.P4634979561583358909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000013 (A005097 (n + 1)).toNat ^ 2

end

end A038788.P4634979561583358909

/-! ## A038788.P3441000004774090167

`A000013(record[A195508(n+1)])²`
-/

namespace A038788.P3441000004774090167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195508 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000013 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat ^ 2

end

end A038788.P3441000004774090167

/-! ## A038788.P13796603253673722142

`A000013(record[A285982(n+1)])^2`
-/

namespace A038788.P13796603253673722142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285982 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000013 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat ^ 2

end

end A038788.P13796603253673722142

/-! ## A038788.P17758129440530737533

`A000013(eq[1, A001222(2*n+1)])²`
-/

namespace A038788.P17758129440530737533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000013 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) ^ 2

end

end A038788.P17758129440530737533

/-! ## A038788.P1938712224739603822

`A000013(A004526(p?[A079945(n)]))²`
-/

namespace A038788.P1938712224739603822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079945 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000013 (A004526 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat).toNat ^ 2

end

end A038788.P1938712224739603822

/-! ## A038788.P1829759057685920259

`A000013(A004526(A065091(n+1)))²`
-/

namespace A038788.P1829759057685920259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000013 (A004526 (A065091 (n + 1)).toNat).toNat ^ 2

end

end A038788.P1829759057685920259

/-!
# A038790: Circulant p^2-tournaments up to rotations only, indexed by odd primes p.

The programs for A038790, there is no canonical definition to state claims against.
-/

/-! ## A038790.P16747156647559945810

`A038782(n+1)-A038786(n+1)`
-/

namespace A038790.P16747156647559945810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038782 (n + 1) - A038786 (n + 1)

end

end A038790.P16747156647559945810

/-!
# A038791: An intermediate sequence for nonisomorphic circulant p^2-tournaments, indexed by odd primes p.

The programs for A038791, there is no canonical definition to state claims against.
-/

/-! ## A038791.P13170754324849669564

`A238446(n+2)+1`
-/

namespace A038791.P13170754324849669564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238446 (n + 2) + 1

end

end A038791.P13170754324849669564

/-! ## A038791.P9608203291662241390

`A063776(abs(2-p?[abs(1-2*n)])+1)`
-/

namespace A038791.P9608203291662241390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (2 * n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063776 (|2 - f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)| + 1).toNat

end

end A038791.P9608203291662241390

/-! ## A038791.P10843941210107460095

`record[A063776(A225530(n))]`
-/

namespace A038791.P10843941210107460095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063776 (A225530 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038791.P10843941210107460095

/-! ## A038791.P7389068896172822033

`record[A063776(A000010(n+1))]`
-/

namespace A038791.P7389068896172822033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063776 (A000010 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038791.P7389068896172822033

/-! ## A038791.P13667541181049908458

`record[A063776(A002322(n+1))]`
-/

namespace A038791.P13667541181049908458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063776 (A002322 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A038791.P13667541181049908458

/-! ## A038791.P12876503810982992491

`A038787(n+1)-A061848(n+3)`
-/

namespace A038791.P12876503810982992491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038787 (n + 1) - A061848 (n + 3)

end

end A038791.P12876503810982992491

/-!
# A038792: Rectangular array defined by T(i,1) = T(1,j) = 1 for i >= 1 and j >= 1; T(i,j) = max(T(i-1,j) + T(i-1,j-1), T(i-1,j-1) + T(i,j-1)) for i >= 2, j >= 2, read by antidiagonals.

The programs for A038792, the canonical program `A038792.P3855738888166588949` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038792 has offset 1).

The definition of A038792 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `max(T(n-1,k)+T(n-2,k-1), T(n-2,k-1)+T(n-1,k-1))` (program `A038792.P3855738888166588949`, by `A038792.P3855738888166588949.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A038792.P3855738888166588949

`max(T(n-1,k)+T(n-2,k-1), T(n-2,k-1)+T(n-1,k-1))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038792

/-- `max(T(n-1,k)+T(n-2,k-1), T(n-2,k-1)+T(n-1,k-1))` -/
def P3855738888166588949.Spec : Prop :=
  ∀ n, (P3855738888166588949.a n : ℤ) = A038792 (n + 1)

theorem P3855738888166588949.correct : P3855738888166588949.Spec := by
  intro n
  simp only [A038792, Nat.add_sub_cancel]

end A038792

/-! ## A038792.P5695112886877186273

`max(T(n-1,k-1)+T(n-2,k-1), T(n-2,k-1)+T(n-1,k))` with `a(0)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A038792.P5695112886877186273
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  max (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2Left a n) (SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp a n)

end

end A038792.P5695112886877186273

namespace A038792

/-- `max(T(n-1,k-1)+T(n-2,k-1), T(n-2,k-1)+T(n-1,k))` -/
def P5695112886877186273.Spec : Prop :=
  ∀ n, (P5695112886877186273.a n : ℤ) = A038792 (n + 1)

end A038792

/-! ## A038792.P7405822367602557471

`T(n-2,k-1)+a(n-floor(sqrt(2*n+1)))` with `a(0)=1`
-/

namespace A038792.P7405822367602557471
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2Left a n + a (n - Nat.sqrt (2 * n + 1))

end

end A038792.P7405822367602557471

namespace A038792

/-- `T(n-2,k-1)+a(n-floor(sqrt(2*n+1)))` -/
def P7405822367602557471.Spec : Prop :=
  ∀ n, (P7405822367602557471.a n : ℤ) = A038792 (n + 1)

end A038792

/-! ## A038792.P10575679962778121096

`A294453(A057944(n)+A004197(n))`
-/

namespace A038792.P10575679962778121096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294453 (A057944 n + A004197 n).toNat

end

end A038792.P10575679962778121096

namespace A038792

/-- `A294453(A057944(n)+A004197(n))` -/
def P10575679962778121096.Spec : Prop :=
  ∀ n, P10575679962778121096.a n = A038792 (n + 1)

end A038792

/-! ## A038792.P13535606183595182047

`A099573(A093995(n+1)-A064789(n+1))`
-/

namespace A038792.P13535606183595182047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099573 (A093995 (n + 1) - A064789 (n + 1)).toNat

end

end A038792.P13535606183595182047

namespace A038792

/-- `A099573(A093995(n+1)-A064789(n+1))` -/
def P13535606183595182047.Spec : Prop :=
  ∀ n, P13535606183595182047.a n = A038792 (n + 1)

end A038792

/-! ## A038792.P795577031619278186

`A054450(A064789(n+1)-1)`
-/

namespace A038792.P795577031619278186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054450 (A064789 (n + 1) - 1).toNat

end

end A038792.P795577031619278186

namespace A038792

/-- `A054450(A064789(n+1)-1)` -/
def P795577031619278186.Spec : Prop :=
  ∀ n, P795577031619278186.a n = A038792 (n + 1)

end A038792

/-! ## A038792.P4610868684837766448

`A104726(A057944(n)+A003984(n))`
-/

namespace A038792.P4610868684837766448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104726 (A057944 n + A003984 n).toNat

end

end A038792.P4610868684837766448

namespace A038792

/-- `A104726(A057944(n)+A003984(n))` -/
def P4610868684837766448.Spec : Prop :=
  ∀ n, P4610868684837766448.a n = A038792 (n + 1)

end A038792

/-!
# A038793: T(n,n-3), array T as in A038792.

The programs for A038793, the canonical program `A038793.P18045273954338147926` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038793 has offset 3).

The definition of A038793 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A038793.P18045273954338147926

`∑[∑[1+a(n-1)]]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=1, a(4)=3`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038793

/-- `∑[∑[1+a(n-1)]]` -/
def P18045273954338147926.Spec : Prop :=
  ∀ n, (P18045273954338147926.a n : ℤ) = A038793 (n + 3)

theorem P18045273954338147926.correct : P18045273954338147926.Spec := by
  intro n
  simp only [A038793, Nat.add_sub_cancel]

end A038793

/-! ## A038793.P6567545944579205048

`∑[n-(1-a(n-1))]` with `a(0)=1, a(1)=3, a(2)=4, a(3)=5`
-/

namespace A038793.P6567545944579205048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 4, 5] fun n f1 =>
  (n : ℤ) - (1 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038793.P6567545944579205048

namespace A038793

/-- `∑[n-(1-a(n-1))]` -/
def P6567545944579205048.Spec : Prop :=
  ∀ n, P6567545944579205048.a n = A038793 (n + 3)

/-- Found by the tactic `offset_window_closers`. -/
theorem P6567545944579205048.correct : P6567545944579205048.Spec := by
  sequence_tactic Tactics.offset_window_closers [A038793] [A038793.P6567545944579205048.f1, A038793.P6567545944579205048.a, A038793.P18045273954338147926.f2, A038793.P18045273954338147926.f1, A038793.P18045273954338147926.a] []

end A038793

/-! ## A038793.P3124396366837663150

`a(n-1)+C(n, (2%n)!)+2` with `a(0)=1`
-/

namespace A038793.P3124396366837663150
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (Nat.choose n (Nat.factorial (2 % n)) + 2)

end

end A038793.P3124396366837663150

namespace A038793

/-- `a(n-1)+C(n, (2%n)!)+2` -/
def P3124396366837663150.Spec : Prop :=
  ∀ n, (P3124396366837663150.a n : ℤ) = A038793 (n + 3)

end A038793

/-! ## A038793.P2453272796543892585

`ceil(A180415(n+1)+atan(n))`
-/

namespace A038793.P2453272796543892585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A180415 (n + 1) : ℝ) + Real.arctan (n : ℝ)⌉

end

end A038793.P2453272796543892585

namespace A038793

/-- `ceil(A180415(n+1)+atan(n))` -/
def P2453272796543892585.Spec : Prop :=
  ∀ n, P2453272796543892585.a n = A038793 (n + 3)

end A038793

/-! ## A038793.P12207800769350713408

`A188554(n)+A157928(n)`
-/

namespace A038793.P12207800769350713408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188554 n + A157928 n

end

end A038793.P12207800769350713408

namespace A038793

/-- `A188554(n)+A157928(n)` -/
def P12207800769350713408.Spec : Prop :=
  ∀ n, P12207800769350713408.a n = A038793 (n + 3)

end A038793

/-! ## A038793.P6965188447564590438

`A180415(n+1)+A130130(n)`
-/

namespace A038793.P6965188447564590438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180415 (n + 1) + A130130 n

end

end A038793.P6965188447564590438

namespace A038793

/-- `A180415(n+1)+A130130(n)` -/
def P6965188447564590438.Spec : Prop :=
  ∀ n, P6965188447564590438.a n = A038793 (n + 3)

end A038793

/-! ## A038793.P328940744285115609

`A177787(n+1)-A212342(n)`
-/

namespace A038793.P328940744285115609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177787 (n + 1) - A212342 n

end

end A038793.P328940744285115609

namespace A038793

/-- `A177787(n+1)-A212342(n)` -/
def P328940744285115609.Spec : Prop :=
  ∀ n, P328940744285115609.a n = A038793 (n + 3)

end A038793

/-! ## A038793.P10354030522425714482

`A254667(n)+A180739(n+2)`
-/

namespace A038793.P10354030522425714482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254667 n + A180739 (n + 2)

end

end A038793.P10354030522425714482

namespace A038793

/-- `A254667(n)+A180739(n+2)` -/
def P10354030522425714482.Spec : Prop :=
  ∀ n, P10354030522425714482.a n = A038793 (n + 3)

end A038793

/-! ## A038793.P3203642920268080933

`A166830(n+1)-A140229(n+1)`
-/

namespace A038793.P3203642920268080933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166830 (n + 1) - A140229 (n + 1)

end

end A038793.P3203642920268080933

namespace A038793

/-- `A166830(n+1)-A140229(n+1)` -/
def P3203642920268080933.Spec : Prop :=
  ∀ n, P3203642920268080933.a n = A038793 (n + 3)

end A038793

/-! ## A038793.P9541727658528131703

`A016028(n+1)+∑[A016028(n+1)]-1`
-/

namespace A038793.P9541727658528131703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016028 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016028 (n + 1) + (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A038793.P9541727658528131703

namespace A038793

/-- `A016028(n+1)+∑[A016028(n+1)]-1` -/
def P9541727658528131703.Spec : Prop :=
  ∀ n, P9541727658528131703.a n = A038793 (n + 3)

end A038793

/-! ## A038793.P7536509287778735033

`Δ[A219680(n+1)]-n`
-/

namespace A038793.P7536509287778735033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219680 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (n : ℤ)

end

end A038793.P7536509287778735033

namespace A038793

/-- `Δ[A219680(n+1)]-n` -/
def P7536509287778735033.Spec : Prop :=
  ∀ n, P7536509287778735033.a n = A038793 (n + 3)

end A038793

/-! ## A038793.P11861858030143624260

`A267873(n+1)+C(n+1, 3)`
-/

namespace A038793.P11861858030143624260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267873 (n + 1) + (Nat.choose (n + 1) 3 : ℤ)

end

end A038793.P11861858030143624260

namespace A038793

/-- `A267873(n+1)+C(n+1, 3)` -/
def P11861858030143624260.Spec : Prop :=
  ∀ n, P11861858030143624260.a n = A038793 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11861858030143624260.correct : P11861858030143624260.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A038793] [A038793.P11861858030143624260.a, A038793.P18045273954338147926.f2, A038793.P18045273954338147926.f1, A038793.P18045273954338147926.a] [A267873, A267873.P2069803803661718450.a]

end A038793

/-! ## A038793.P18021611526790981375

`∑[A007318(∑[abs(1-n)]+1)+n]+n`
-/

namespace A038793.P18021611526790981375
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (∑ j ∈ Finset.range (n + 1), f2 j + 1).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A038793.P18021611526790981375

namespace A038793

/-- `∑[A007318(∑[abs(1-n)]+1)+n]+n` -/
def P18021611526790981375.Spec : Prop :=
  ∀ n, P18021611526790981375.a n = A038793 (n + 3)

end A038793

/-! ## A038793.P2874687003514882353

`∑[lt[A193844(n), 4]+2]-1`
-/

namespace A038793.P2874687003514882353
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193844 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A038793.P2874687003514882353

namespace A038793

/-- `∑[lt[A193844(n), 4]+2]-1` -/
def P2874687003514882353.Spec : Prop :=
  ∀ n, P2874687003514882353.a n = A038793 (n + 3)

end A038793

/-! ## A038793.P13142561148449264142

`A038792(A374004(n+1))`
-/

namespace A038793.P13142561148449264142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038792 (A374004 (n + 1)).toNat

end

end A038793.P13142561148449264142

namespace A038793

/-- `A038792(A374004(n+1))` -/
def P13142561148449264142.Spec : Prop :=
  ∀ n, P13142561148449264142.a n = A038793 (n + 3)

end A038793

/-!
# A038794: T(n,n-4), array T as in A038792.

The programs for A038794, the canonical program `A038794.P374928483560478805` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038794 has offset 4).

The definition of A038794 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 137 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A038794.P374928483560478805

`A038792(A374005(n+1))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A038794

/-- `A038792(A374005(n+1))` -/
def P374928483560478805.Spec : Prop :=
  ∀ n, P374928483560478805.a n = A038794 (n + 4)

theorem P374928483560478805.correct : P374928483560478805.Spec := by
  intro n
  simp only [A038794, Nat.add_sub_cancel]

end A038794

/-! ## A038794.P2291953061368433085

`A038792(Δ[A264443(n)])`
-/

namespace A038794.P2291953061368433085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038792 (f1 (n + 1) - f1 n).toNat

end

end A038794.P2291953061368433085

namespace A038794

/-- `A038792(Δ[A264443(n)])` -/
def P2291953061368433085.Spec : Prop :=
  ∀ n, P2291953061368433085.a n = A038794 (n + 4)

end A038794

/-!
# A038795: a(n) = T(n,n-5), array T as in A038792.

The programs for A038795, the canonical program `A038795.P6666702478537738480` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038795 has offset 5).

The definition of A038795 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A038795.P6666702478537738480

`ogf((1-4x^2+x^3+7x^4-2x^5-5x^6+2x^7+2x^8-x^9)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A038795

/-- `ogf((1-4x^2+x^3+7x^4-2x^5-5x^6+2x^7+2x^8-x^9)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P6666702478537738480.Spec : Prop :=
  ∀ n, P6666702478537738480.a n = A038795 (n + 5)

theorem P6666702478537738480.correct : P6666702478537738480.Spec := by
  intro n
  simp only [A038795, Nat.add_sub_cancel]

end A038795

/-! ## A038795.P10137855553083505291

`A038792(A374007(n+1))`
-/

namespace A038795.P10137855553083505291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038792 (A374007 (n + 1)).toNat

end

end A038795.P10137855553083505291

namespace A038795

/-- `A038792(A374007(n+1))` -/
def P10137855553083505291.Spec : Prop :=
  ∀ n, P10137855553083505291.a n = A038795 (n + 5)

end A038795

/-!
# A038796: T(n,n-6), array T as in A038792.

The programs for A038796, the canonical program `A038796.P9819375427311965228` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A038796 has offset 6).

The definition of A038796 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 135 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A038796.P9819375427311965228

`A038792(A374008(n+1))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A038796

/-- `A038792(A374008(n+1))` -/
def P9819375427311965228.Spec : Prop :=
  ∀ n, P9819375427311965228.a n = A038796 (n + 6)

theorem P9819375427311965228.correct : P9819375427311965228.Spec := by
  intro n
  simp only [A038796, Nat.add_sub_cancel]

end A038796

