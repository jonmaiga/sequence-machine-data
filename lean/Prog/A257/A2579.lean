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
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C006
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A257900: Expansion of 1/2 - (phi(-q)^2 + phi(-q^9)^2) / 4 in powers of q where phi() is a Ramanujan theta function.

The programs for A257900, the canonical program `A257900.P5839440756912760088` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257900 has offset 1).

The definition of A257900 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257900.P11998524843772668584

`((∑[n]²-n)%3+1)*A113652(n+1)`
-/

namespace A257900.P11998524843772668584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.tmod ((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ)) 3 + 1) * A113652 (n + 1)

end

end A257900.P11998524843772668584

namespace A257900

/-- `((∑[n]²-n)%3+1)*A113652(n+1)` -/
def P11998524843772668584.Spec : Prop :=
  ∀ n, P11998524843772668584.a n = A257900 (n + 1)

end A257900

/-! ## A257900.P5839440756912760088

`A107751(n)*A113652(n+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A257900

/-- `A107751(n)*A113652(n+1)` -/
def P5839440756912760088.Spec : Prop :=
  ∀ n, P5839440756912760088.a n = A257900 (n + 1)

theorem P5839440756912760088.correct : P5839440756912760088.Spec := by
  intro n
  simp only [A257900, Nat.add_sub_cancel]

end A257900

/-! ## A257900.P11453431905952845628

`A113652(1+n)*A177702(n)`
-/

namespace A257900.P11453431905952845628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113652 (1 + n) * A177702 n

end

end A257900.P11453431905952845628

namespace A257900

/-- `A113652(1+n)*A177702(n)` -/
def P11453431905952845628.Spec : Prop :=
  ∀ n, P11453431905952845628.a n = A257900 (n + 1)

end A257900

/-! ## A257900.P7936868213147740678

`Δ[A004773(n)]*A113652(n+1)`
-/

namespace A257900.P7936868213147740678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004773 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A113652 (n + 1)

end

end A257900.P7936868213147740678

namespace A257900

/-- `Δ[A004773(n)]*A113652(n+1)` -/
def P7936868213147740678.Spec : Prop :=
  ∀ n, P7936868213147740678.a n = A257900 (n + 1)

end A257900

/-! ## A257900.P9553866794536912985

`gcd(2, A007306(n))*A113652(n+1)`
-/

namespace A257900.P9553866794536912985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A007306 n) : ℤ) * A113652 (n + 1)

end

end A257900.P9553866794536912985

namespace A257900

/-- `gcd(2, A007306(n))*A113652(n+1)` -/
def P9553866794536912985.Spec : Prop :=
  ∀ n, P9553866794536912985.a n = A257900 (n + 1)

end A257900

/-! ## A257900.P1797816210095429617

`(2-A010892(n)²)*A113652(n+1)`
-/

namespace A257900.P1797816210095429617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A010892 n ^ 2) * A113652 (n + 1)

end

end A257900.P1797816210095429617

namespace A257900

/-- `(2-A010892(n)²)*A113652(n+1)` -/
def P1797816210095429617.Spec : Prop :=
  ∀ n, P1797816210095429617.a n = A257900 (n + 1)

end A257900

/-! ## A257900.P696697819418481361

`(Δ[A008620(n)]+1)*A113652(n+1)`
-/

namespace A257900.P696697819418481361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n + 1) * A113652 (n + 1)

end

end A257900.P696697819418481361

namespace A257900

/-- `(Δ[A008620(n)]+1)*A113652(n+1)` -/
def P696697819418481361.Spec : Prop :=
  ∀ n, P696697819418481361.a n = A257900 (n + 1)

end A257900

/-! ## A257900.P2273190188048449967

`A004277(Δ[A008620(n)])*A113652(n+1)`
-/

namespace A257900.P2273190188048449967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (f1 (n + 1) - f1 n).toNat * A113652 (n + 1)

end

end A257900.P2273190188048449967

namespace A257900

/-- `A004277(Δ[A008620(n)])*A113652(n+1)` -/
def P2273190188048449967.Spec : Prop :=
  ∀ n, P2273190188048449967.a n = A257900 (n + 1)

end A257900

/-!
# A257902: Sequence (d(n)) generated by Algorithm (in Comments) with a(1) = 0 and d(1) = 2.

The programs for A257902, there is no canonical definition to state claims against.
-/

/-! ## A257902.P9880836020565431937

`A000038(n)+Δ[A257885(A028310(n))]`
-/

namespace A257902.P9880836020565431937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257885 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n + (f1 (n + 1) - f1 n)

end

end A257902.P9880836020565431937

/-!
# A257903: Sequence (a(n)) generated by Algorithm (in Comments) with a(1) = 0 and d(1) = 3.

The programs for A257903, there is no canonical definition to state claims against.
-/

/-! ## A257903.P5926497323381858217

`∑[A257904(1+n)]-3`
-/

namespace A257903.P5926497323381858217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257904 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 3

end

end A257903.P5926497323381858217

/-! ## A257903.P12444489389677494172

`A257904(n+1)+a(n-1)` with `a(0)=0`
-/

namespace A257903.P12444489389677494172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A257904 (n + 1) + a (n - 1)

end

end A257903.P12444489389677494172

/-! ## A257903.P3016609425558261060

`∑[A057427(n)*A257904(n+1)]`
-/

namespace A257903.P3016609425558261060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A257904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257903.P3016609425558261060

/-! ## A257903.P8201296496549896279

`∑[A257904(1+n)%A000124(n)]`
-/

namespace A257903.P8201296496549896279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257904 (1 + n)) (A000124 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257903.P8201296496549896279

/-! ## A257903.P7436012735913712721

`∑[and(A057428(n), A257904(n+1))]`
-/

namespace A257903.P7436012735913712721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057428 n) (A257904 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257903.P7436012735913712721

/-! ## A257903.P11137126976893228232

`∑[A000040(n+1)%2*A257904(n+1)]`
-/

namespace A257903.P11137126976893228232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) 2 * A257904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257903.P11137126976893228232

/-! ## A257903.P16020892712955006729

`∑[A178334(A178334(n))*A257904(n+1)]`
-/

namespace A257903.P16020892712955006729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 (A178334 n).toNat * A257904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257903.P16020892712955006729

/-!
# A257904: Sequence (d(n)) generated by Algorithm (in Comments) with a(1) = 0 and d(1) = 2.

The programs for A257904, there is no canonical definition to state claims against.
-/

/-! ## A257904.P8264626007377340150

`A257915(n+1)-A305354(A001009(n+1))`
-/

namespace A257904.P8264626007377340150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257915 (n + 1) - A305354 (A001009 (n + 1)).toNat

end

end A257904.P8264626007377340150

/-! ## A257904.P3523598310676413244

`A057427(A251415(n+1))*A257915(n+1)-A346607(n+1)`
-/

namespace A257904.P3523598310676413244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A251415 (n + 1)).toNat * A257915 (n + 1) - A346607 (n + 1)

end

end A257904.P3523598310676413244

/-!
# A257905: Sequence (a(n)) generated by Rule 3 (in Comments) with a(1) = 0 and d(1) = 0.

The programs for A257905, there is no canonical definition to state claims against.
-/

/-! ## A257905.P8753965692852564474

`A258046(n+1)-1`
-/

namespace A257905.P8753965692852564474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258046 (n + 1) - 1

end

end A257905.P8753965692852564474

/-! ## A257905.P18249689082799444398

`∑[A258047(1+n)]`
-/

namespace A257905.P18249689082799444398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258047 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257905.P18249689082799444398

/-! ## A257905.P1046242048986815520

`A257985(1+n)-2`
-/

namespace A257905.P1046242048986815520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257985 (1 + n) - 2

end

end A257905.P1046242048986815520

/-! ## A257905.P12254643928007016781

`A258047(n+1)+a(A023443(n))` with `a(0)=0, a(1)=1`
-/

namespace A257905.P12254643928007016781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A258047 (n + 1) + a (A023443 n).toNat

end

end A257905.P12254643928007016781

/-! ## A257905.P14040835677220848891

`A023444(A257985(n+1))`
-/

namespace A257905.P14040835677220848891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A257985 (n + 1)).toNat

end

end A257905.P14040835677220848891

/-! ## A257905.P16410439926541525481

`A023443(A258046(n+1))`
-/

namespace A257905.P16410439926541525481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A258046 (n + 1)).toNat

end

end A257905.P16410439926541525481

/-! ## A257905.P11304668730267988545

`fo[A256283(n)-1]`
-/

namespace A257905.P11304668730267988545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256283 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A257905.P11304668730267988545

/-!
# A257906: Sequence (a(n)) generated by Rule 3 (in Comments) with a(1) = 0 and d(1) = 1.

The programs for A257906, there is no canonical definition to state claims against.
-/

/-! ## A257906.P15521348528341774501

`∑[A257907(1+n)]-1`
-/

namespace A257906.P15521348528341774501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257907 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A257906.P15521348528341774501

/-! ## A257906.P16670514536361603096

`∑[A057427(n)*A257907(n+1)]`
-/

namespace A257906.P16670514536361603096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A257907 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257906.P16670514536361603096

/-! ## A257906.P2026969128722961443

`∑[A257907(n+1)%A000132(n)]`
-/

namespace A257906.P2026969128722961443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257907 (n + 1)) (A000132 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257906.P2026969128722961443

/-! ## A257906.P7731474141502669794

`∑[A257907(1+n)%A005408(n)]`
-/

namespace A257906.P7731474141502669794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257907 (1 + n)) (A005408 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257906.P7731474141502669794

/-! ## A257906.P11826909932318554339

`∑[xor(A000007(n), A257907(n+1))]`
-/

namespace A257906.P11826909932318554339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000007 n) (A257907 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257906.P11826909932318554339

/-! ## A257906.P10478498372689195737

`∑[n/A028310(n)*A257907(n+1)]`
-/

namespace A257906.P10478498372689195737
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A028310 n : ℚ) * (A257907 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257906.P10478498372689195737

/-! ## A257906.P9938858275980918572

`∑[n^(A057428(n)+1)*A257907(n+1)]`
-/

namespace A257906.P9938858275980918572
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (A057428 n + 1 : ℤ) * (A257907 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257906.P9938858275980918572

/-! ## A257906.P1384502419404469012

`A199969(∑[A257907(n+1)])`
-/

namespace A257906.P1384502419404469012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257907 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199969 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A257906.P1384502419404469012

/-!
# A257907: After 1, the first differences of A257906 (its d-sequence).

The programs for A257907, there is no canonical definition to state claims against.
-/

/-! ## A257907.P15805046579124317320

`Δ[A257906(A028310(n))]+C(2, n+2)`
-/

namespace A257907.P15805046579124317320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257906 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (Nat.choose 2 (n + 2) : ℤ)

end

end A257907.P15805046579124317320

/-! ## A257907.P12781711445927280432

`A000007(n)+Δ[A257906(A028310(n))]`
-/

namespace A257907.P12781711445927280432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257906 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A257907.P12781711445927280432

/-! ## A257907.P9648628960900447782

`Δ[A257906(A028310(n))+A040000(n)]`
-/

namespace A257907.P9648628960900447782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257906 (A028310 n).toNat + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257907.P9648628960900447782

/-! ## A257907.P17720633262198411826

`Δ[A257906(A028310(n))]+A008458(n)%2`
-/

namespace A257907.P17720633262198411826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257906 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + Int.tmod (A008458 n) 2

end

end A257907.P17720633262198411826

/-! ## A257907.P14052903491056644502

`A257906(n+1)+A000007(n)-A257906(A028310(n))`
-/

namespace A257907.P14052903491056644502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257906 (n + 1) + (A000007 n - A257906 (A028310 n).toNat)

end

end A257907.P14052903491056644502

/-! ## A257907.P12089219231699794412

`Δ[A257906(A028310(n))+A057427(n)]`
-/

namespace A257907.P12089219231699794412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257906 (A028310 n).toNat + A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257907.P12089219231699794412

/-! ## A257907.P6264144390240611154

`Δ[A257906(A028310(n))-A057428(n)]`
-/

namespace A257907.P6264144390240611154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257906 (A028310 n).toNat - A057428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257907.P6264144390240611154

/-! ## A257907.P15658410269326539061

`Δ[A257906(A028310(n))+A159075(n+1)]`
-/

namespace A257907.P15658410269326539061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257906 (A028310 n).toNat + A159075 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257907.P15658410269326539061

/-! ## A257907.P572673777539680734

`A028310(A257906(n+1))-A257906(A028310(n))`
-/

namespace A257907.P572673777539680734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A257906 (n + 1)).toNat - A257906 (A028310 n).toNat

end

end A257907.P572673777539680734

/-!
# A257908: Sequence (a(n)) generated by Rule 3 (in Comments) with a(1) = 0 and d(1) = 2.

The programs for A257908, there is no canonical definition to state claims against.
-/

/-! ## A257908.P4963998332379624629

`A257983(1+n)-1`
-/

namespace A257908.P4963998332379624629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257983 (1 + n) - 1

end

end A257908.P4963998332379624629

/-! ## A257908.P2790133738407425053

`A257987(1+n)-2`
-/

namespace A257908.P2790133738407425053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257987 (1 + n) - 2

end

end A257908.P2790133738407425053

/-! ## A257908.P8130166466504600710

`∑[A257909(1+n)]-2`
-/

namespace A257908.P8130166466504600710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257909 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A257908.P8130166466504600710

/-! ## A257908.P15780101959751157061

`A257909(n+1)+a(n-1)` with `a(0)=0`
-/

namespace A257908.P15780101959751157061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A257909 (n + 1) + a (n - 1)

end

end A257908.P15780101959751157061

/-! ## A257908.P6104609499464323852

`∑[n*A257909(n+1)/A028310(n)]`
-/

namespace A257908.P6104609499464323852
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((A257909 (n + 1) : ℚ) / (A028310 n : ℚ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257908.P6104609499464323852

/-! ## A257908.P15874262457799666882

`A023443(A257983(n+1))`
-/

namespace A257908.P15874262457799666882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A257983 (n + 1)).toNat

end

end A257908.P15874262457799666882

/-! ## A257908.P13601941029635100250

`A023444(A257987(n+1))`
-/

namespace A257908.P13601941029635100250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A257987 (n + 1)).toNat

end

end A257908.P13601941029635100250

/-! ## A257908.P5769329104854061945

`∑[A257909(n+1)%A112417(n+2)]`
-/

namespace A257908.P5769329104854061945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257909 (n + 1)) (A112417 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257908.P5769329104854061945

/-!
# A257909: Sequence (d(n)) generated by Rule 3 (in Comments) with a(1) = 0 and d(1) = 2.

The programs for A257909, there is no canonical definition to state claims against.
-/

/-! ## A257909.P7441549997736578182

`A257987(n+1)-A057427(n)*A257987(A028310(n))`
-/

namespace A257909.P7441549997736578182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257987 (n + 1) - A057427 n * A257987 (A028310 n).toNat

end

end A257909.P7441549997736578182

/-! ## A257909.P1164743063404688886

`Δ[A057427(n)*A257987(A028310(n))]`
-/

namespace A257909.P1164743063404688886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A257987 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257909.P1164743063404688886

/-! ## A257909.P8540030950221260849

`Δ[A257987(A028310(n))%A000040(n+1)]`
-/

namespace A257909.P8540030950221260849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257987 (A028310 n).toNat) (A000040 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257909.P8540030950221260849

/-! ## A257909.P4020877331990150564

`Δ[A257987(A028310(n))%A001937(n)]`
-/

namespace A257909.P4020877331990150564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257987 (A028310 n).toNat) (A001937 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257909.P4020877331990150564

/-!
# A257910: Sequence (a(n)) generated by Rule 3 (in Comments) with a(1) = 0 and d(1) = 3.

The programs for A257910, there is no canonical definition to state claims against.
-/

/-! ## A257910.P2224331666186843858

`∑[A257980(n+1)]-3`
-/

namespace A257910.P2224331666186843858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 3

end

end A257910.P2224331666186843858

/-! ## A257910.P12656368359695513674

`∑[A257980(n+1)%A000124(n)]`
-/

namespace A257910.P12656368359695513674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257980 (n + 1)) (A000124 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257910.P12656368359695513674

/-! ## A257910.P9065844150137425406

`∑[and(A057428(n), A257980(n+1))]`
-/

namespace A257910.P9065844150137425406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057428 n) (A257980 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257910.P9065844150137425406

/-! ## A257910.P14202789943824727157

`∑[A165481(n)²*A257980(n+1)]`
-/

namespace A257910.P14202789943824727157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165481 n ^ 2 * A257980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257910.P14202789943824727157

/-! ## A257910.P13059606135212819566

`∑[A001222(A008578(n+1))*A257980(n+1)]`
-/

namespace A257910.P13059606135212819566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A008578 (n + 1)).toNat * A257980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257910.P13059606135212819566

/-! ## A257910.P7757950187585240465

`∑[A054008(A088175(n+1))*A257980(n+1)]`
-/

namespace A257910.P7757950187585240465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054008 (A088175 (n + 1)).toNat * A257980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257910.P7757950187585240465

/-! ## A257910.P1477610417242993724

`∑[A165481(n²)*A257980(n+1)]`
-/

namespace A257910.P1477610417242993724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165481 (n ^ 2) * A257980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257910.P1477610417242993724

/-!
# A257911: Sequence (a(n)) generated by Algorithm (in Comments) with a(1) = 2 and d(1) = 2.

The programs for A257911, there is no canonical definition to state claims against.
-/

/-! ## A257911.P9826420253259829091

`∑[A257912(1+n)]`
-/

namespace A257911.P9826420253259829091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257912 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257911.P9826420253259829091

/-! ## A257911.P16865882142164502932

`A257912(n+1)+a(n-1)` with `a(0)=2`
-/

namespace A257911.P16865882142164502932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A257912 (n + 1) + a (n - 1)

end

end A257911.P16865882142164502932

/-!
# A257912: Sequence (d(n)) generated by Algorithm (in Comments) with a(1) = 2 and d(1) = 2.

The programs for A257912, there is no canonical definition to state claims against.
-/

/-! ## A257912.P12546817371073254663

`Δ[A257911(A028310(n))%(2*(n+1))]`
-/

namespace A257912.P12546817371073254663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257911 (A028310 n).toNat) (2 * (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257912.P12546817371073254663

/-! ## A257912.P15641865613891209916

`A000038(n)+Δ[A257911(A028310(n))]`
-/

namespace A257912.P15641865613891209916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257911 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n + (f1 (n + 1) - f1 n)

end

end A257912.P15641865613891209916

/-! ## A257912.P1431232919081531046

`A257911(n+1)+A000038(n)-A257911(A028310(n))`
-/

namespace A257912.P1431232919081531046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257911 (n + 1) + (A000038 n - A257911 (A028310 n).toNat)

end

end A257912.P1431232919081531046

/-! ## A257912.P884814037801945132

`A257911(n+1)-A057427(n)*A257911(A028310(n))`
-/

namespace A257912.P884814037801945132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257911 (n + 1) - A057427 n * A257911 (A028310 n).toNat

end

end A257912.P884814037801945132

/-! ## A257912.P3612532306428741471

`Δ[A057427(n)*A257911(A028310(n))]`
-/

namespace A257912.P3612532306428741471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A257911 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257912.P3612532306428741471

/-! ## A257912.P1287881435052987087

`Δ[(1-A000007(n))*A257911(A028310(n))]`
-/

namespace A257912.P1287881435052987087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A000007 n) * A257911 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257912.P1287881435052987087

/-! ## A257912.P12996763976175425838

`Δ[A257911(A028310(n))-A000038(2*n)]`
-/

namespace A257912.P12996763976175425838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257911 (A028310 n).toNat - A000038 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257912.P12996763976175425838

/-! ## A257912.P360683388377156898

`Δ[A051904(n²+1)*A257911(A028310(n))]`
-/

namespace A257912.P360683388377156898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051904 (n ^ 2 + 1) * A257911 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257912.P360683388377156898

/-!
# A257915: Sequence (d(n)) generated by Rule 1 (in Comments) with a(1) = 0 and d(1) = 3.

The programs for A257915, there is no canonical definition to state claims against.
-/

/-! ## A257915.P6724819782352586959

`A305354(A001009(n+1))+A257904(n+1)`
-/

namespace A257915.P6724819782352586959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305354 (A001009 (n + 1)).toNat + A257904 (n + 1)

end

end A257915.P6724819782352586959

/-!
# A257916: a(n) is the largest x that is a member of a pair (x, y) of integers with x - y > 1 such that x^2 - y^2 is equal to the Fermat number 2^(2^n) + 1, or 0 if no such number exists.

The programs for A257916, there is no canonical definition to state claims against.
-/

/-! ## A257916.P17780609530454532269

`A257917(n)+A093179(n)%A070592(n)`
-/

namespace A257916.P17780609530454532269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257917 n + Int.tmod (A093179 n) (A070592 n)

end

end A257916.P17780609530454532269

/-!
# A257917: a(n) is the largest y that is a member of a pair (x, y) of integers with x - y > 1 such that x^2 - y^2 is equal to the Fermat number 2^(2^n) + 1, or 0 if no such number exists.

The programs for A257917, there is no canonical definition to state claims against.
-/

/-! ## A257917.P18241734474497262890

`(A070592(n)-A093179(n))/2`
-/

namespace A257917.P18241734474497262890
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070592 n - A093179 n : ℚ) / 2

end

end A257917.P18241734474497262890

/-! ## A257917.P14098701385686995235

`(A070592(n)-A257916(n))%A070592(n)`
-/

namespace A257917.P14098701385686995235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070592 n - A257916 n) (A070592 n)

end

end A257917.P14098701385686995235

/-! ## A257917.P784008515804074389

`(A070592(n)-A257916(n))*∑[A235046(n)]`
-/

namespace A257917.P784008515804074389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A070592 n - A257916 n) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A257917.P784008515804074389

/-!
# A257918: Sequence (d(n)) generated by Rule 1 (in Comments) with a(1) = 2 and d(1) = 2.

The programs for A257918, there is no canonical definition to state claims against.
-/

/-! ## A257918.P7239523643306438562

`Δ[A257882(A028310(n))%(2*n+1)]`
-/

namespace A257918.P7239523643306438562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257882 (A028310 n).toNat) (2 * n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257918.P7239523643306438562

/-! ## A257918.P16103829136891576948

`A000038(n)+Δ[A257882(A028310(n))]`
-/

namespace A257918.P16103829136891576948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257882 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n + (f1 (n + 1) - f1 n)

end

end A257918.P16103829136891576948

/-! ## A257918.P5661569705097676716

`Δ[A019431(2*n)*A257882(A028310(n))]`
-/

namespace A257918.P5661569705097676716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019431 (2 * n) * A257882 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257918.P5661569705097676716

/-! ## A257918.P3346057636505487538

`A257882(n+1)+A000038(n)-A257882(A028310(n))`
-/

namespace A257918.P3346057636505487538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257882 (n + 1) + (A000038 n - A257882 (A028310 n).toNat)

end

end A257918.P3346057636505487538

/-! ## A257918.P16311528237516010765

`A257882(n+1)-A057427(n)*A257882(A028310(n))`
-/

namespace A257918.P16311528237516010765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257882 (n + 1) - A057427 n * A257882 (A028310 n).toNat

end

end A257918.P16311528237516010765

/-! ## A257918.P1121892076941102248

`Δ[A057427(n)*A257882(A028310(n))]`
-/

namespace A257918.P1121892076941102248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A257882 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257918.P1121892076941102248

/-! ## A257918.P11583255754911121760

`A014197(2*n+1)+Δ[A257882(A028310(n))]`
-/

namespace A257918.P11583255754911121760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257882 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014197 (2 * n + 1) + (f1 (n + 1) - f1 n)

end

end A257918.P11583255754911121760

/-!
# A257919: The number of combinatorial equivalence classes of n-endomorphisms on a rank-3 semigroup.

The programs for A257919, the canonical program `A257919.P11294419175083133921` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257919 has offset 1).

The definition of A257919 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A257919.P11294419175083133921

`(3^(n+1)-1)*(12*(n+1)+17+9*(9^(n+1)-2*3^(n+1)))/16`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257919

/-- `(3^(n+1)-1)*(12*(n+1)+17+9*(9^(n+1)-2*3^(n+1)))/16` -/
def P11294419175083133921.Spec : Prop :=
  ∀ n, P11294419175083133921.a n = (A257919 (n + 1) : ℚ)

end A257919

/-!
# A257920: Expansion of phi(x) * psi(x^3) in powers of x where phi(), psi() are Ramanujan theta functions.

The programs for A257920, the canonical program `A257920.P5446588784630324172` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257920 has offset 0).

The definition of A257920 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A192013, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A257920.P16205414659292108471

`A129402(4*n+1)`
-/

namespace A257920.P16205414659292108471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129402 (4 * n + 1)

end

end A257920.P16205414659292108471

namespace A257920

/-- `A129402(4*n+1)` -/
def P16205414659292108471.Spec : Prop :=
  ∀ n, P16205414659292108471.a n = A257920 n

end A257920

/-! ## A257920.P13723738216774522399

`A134177(4*n+1)`
-/

namespace A257920.P13723738216774522399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134177 (4 * n + 1)

end

end A257920.P13723738216774522399

namespace A257920

/-- `A134177(4*n+1)` -/
def P13723738216774522399.Spec : Prop :=
  ∀ n, P13723738216774522399.a n = A257920 n

end A257920

/-! ## A257920.P11598542398852767716

`A000377(8*n+3)`
-/

namespace A257920.P11598542398852767716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000377 (8 * n + 3)

end

end A257920.P11598542398852767716

namespace A257920

/-- `A000377(8*n+3)` -/
def P11598542398852767716.Spec : Prop :=
  ∀ n, P11598542398852767716.a n = A257920 n

end A257920

/-! ## A257920.P5446588784630324172

`A192013(8*n+3)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A257920

/-- `A192013(8*n+3)` -/
def P5446588784630324172.Spec : Prop :=
  ∀ n, P5446588784630324172.a n = A257920 n

theorem P5446588784630324172.correct : P5446588784630324172.Spec := by
  intro n
  simp only [A257920]

end A257920

/-! ## A257920.P16814642800061021642

`A261119(2*n)`
-/

namespace A257920.P16814642800061021642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261119 (2 * n)

end

end A257920.P16814642800061021642

namespace A257920

/-- `A261119(2*n)` -/
def P16814642800061021642.Spec : Prop :=
  ∀ n, P16814642800061021642.a n = A257920 n

end A257920

/-! ## A257920.P14758309320304593035

`A257921(2*n)`
-/

namespace A257920.P14758309320304593035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257921 (2 * n)

end

end A257920.P14758309320304593035

namespace A257920

/-- `A257921(2*n)` -/
def P14758309320304593035.Spec : Prop :=
  ∀ n, P14758309320304593035.a n = A257920 n

end A257920

/-! ## A257920.P2997992783667515592

`A260308(3*n+1)`
-/

namespace A257920.P2997992783667515592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260308 (3 * n + 1)

end

end A257920.P2997992783667515592

namespace A257920

/-- `A260308(3*n+1)` -/
def P2997992783667515592.Spec : Prop :=
  ∀ n, P2997992783667515592.a n = A257920 n

end A257920

/-! ## A257920.P2436769747739691587

`A261118(6*n+2)`
-/

namespace A257920.P2436769747739691587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261118 (6 * n + 2)

end

end A257920.P2436769747739691587

namespace A257920

/-- `A261118(6*n+2)` -/
def P2436769747739691587.Spec : Prop :=
  ∀ n, P2436769747739691587.a n = A257920 n

end A257920

/-! ## A257920.P13515861265051492747

`A259668(A016933(n))`
-/

namespace A257920.P13515861265051492747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259668 (A016933 n).toNat

end

end A257920.P13515861265051492747

namespace A257920

/-- `A259668(A016933(n))` -/
def P13515861265051492747.Spec : Prop :=
  ∀ n, P13515861265051492747.a n = A257920 n

end A257920

/-! ## A257920.P6550520504222598940

`A128580(A017569(n))`
-/

namespace A257920.P6550520504222598940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128580 (A017569 n).toNat

end

end A257920.P6550520504222598940

namespace A257920

/-- `A128580(A017569(n))` -/
def P6550520504222598940.Spec : Prop :=
  ∀ n, P6550520504222598940.a n = A257920 n

end A257920

/-! ## A257920.P6946294718371068156

`A115660(A017137(2*n))`
-/

namespace A257920.P6946294718371068156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115660 (A017137 (2 * n)).toNat

end

end A257920.P6946294718371068156

namespace A257920

/-- `A115660(A017137(2*n))` -/
def P6946294718371068156.Spec : Prop :=
  ∀ n, P6946294718371068156.a n = A257920 n

end A257920

/-! ## A257920.P29856136190685747

`A128581(A098502(2*n+1))`
-/

namespace A257920.P29856136190685747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128581 (A098502 (2 * n + 1)).toNat

end

end A257920.P29856136190685747

namespace A257920

/-- `A128581(A098502(2*n+1))` -/
def P29856136190685747.Spec : Prop :=
  ∀ n, P29856136190685747.a n = A257920 n

end A257920

/-!
# A257921: Expansion of f(x^2, -x^4) * f(-x, -x^5)^2 / f(-x^12, -x^12) in powers of x where f(, ) is Ramanujan's general theta functions.

The programs for A257921, the canonical program `A257921.P8097478838852839712` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257921 has offset 0).

The definition of A257921 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A261119, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A257921.P8097478838852839712

`(-1)^n*A261119(n)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A257921

/-- `(-1)^n*A261119(n)` -/
def P8097478838852839712.Spec : Prop :=
  ∀ n, P8097478838852839712.a n = A257921 n

theorem P8097478838852839712.correct : P8097478838852839712.Spec := by
  intro n
  simp only [A257921]

end A257921

/-! ## A257921.P2695055811044992514

`A134177(2*n+1)`
-/

namespace A257921.P2695055811044992514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134177 (2 * n + 1)

end

end A257921.P2695055811044992514

namespace A257921

/-- `A134177(2*n+1)` -/
def P2695055811044992514.Spec : Prop :=
  ∀ n, P2695055811044992514.a n = A257921 n

end A257921

/-! ## A257921.P12685467570297793403

`-A128580(2*n+1)`
-/

namespace A257921.P12685467570297793403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A128580 (2 * n + 1)

end

end A257921.P12685467570297793403

namespace A257921

/-- `-A128580(2*n+1)` -/
def P12685467570297793403.Spec : Prop :=
  ∀ n, P12685467570297793403.a n = A257921 n

end A257921

/-! ## A257921.P3770232852516914386

`-A115660(4*n+3)`
-/

namespace A257921.P3770232852516914386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A115660 (4 * n + 3)

end

end A257921.P3770232852516914386

namespace A257921

/-- `-A115660(4*n+3)` -/
def P3770232852516914386.Spec : Prop :=
  ∀ n, P3770232852516914386.a n = A257921 n

end A257921

/-! ## A257921.P14523309617915371044

`A033999(n)*A129402(2*n+1)`
-/

namespace A257921.P14523309617915371044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A129402 (2 * n + 1)

end

end A257921.P14523309617915371044

namespace A257921

/-- `A033999(n)*A129402(2*n+1)` -/
def P14523309617915371044.Spec : Prop :=
  ∀ n, P14523309617915371044.a n = A257921 n

end A257921

/-! ## A257921.P14541891104026193995

`A033999(n+1)*A190615(2*n+1)`
-/

namespace A257921.P14541891104026193995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (n + 1) * A190615 (2 * n + 1)

end

end A257921.P14541891104026193995

namespace A257921

/-- `A033999(n+1)*A190615(2*n+1)` -/
def P14541891104026193995.Spec : Prop :=
  ∀ n, P14541891104026193995.a n = A257921 n

end A257921

/-! ## A257921.P3129951387854816686

`A057077(2*n)*A129402(2*n+1)`
-/

namespace A257921.P3129951387854816686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (2 * n) * A129402 (2 * n + 1)

end

end A257921.P3129951387854816686

namespace A257921

/-- `A057077(2*n)*A129402(2*n+1)` -/
def P3129951387854816686.Spec : Prop :=
  ∀ n, P3129951387854816686.a n = A257921 n

end A257921

/-! ## A257921.P4423689058115511075

`A087960(2*n)*A129402(2*n+1)`
-/

namespace A257921.P4423689058115511075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087960 (2 * n) * A129402 (2 * n + 1)

end

end A257921.P4423689058115511075

namespace A257921

/-- `A087960(2*n)*A129402(2*n+1)` -/
def P4423689058115511075.Spec : Prop :=
  ∀ n, P4423689058115511075.a n = A257921 n

end A257921

/-! ## A257921.P7176411650795341801

`abs(A128580(2*n+1))*A057077(2*n)`
-/

namespace A257921.P7176411650795341801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A128580 (2 * n + 1)| * A057077 (2 * n)

end

end A257921.P7176411650795341801

namespace A257921

/-- `abs(A128580(2*n+1))*A057077(2*n)` -/
def P7176411650795341801.Spec : Prop :=
  ∀ n, P7176411650795341801.a n = A257921 n

end A257921

/-! ## A257921.P11271759985532690562

`abs(A190615(2*n+1))*A057077(2*n)`
-/

namespace A257921.P11271759985532690562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A190615 (2 * n + 1)| * A057077 (2 * n)

end

end A257921.P11271759985532690562

namespace A257921

/-- `abs(A190615(2*n+1))*A057077(2*n)` -/
def P11271759985532690562.Spec : Prop :=
  ∀ n, P11271759985532690562.a n = A257921 n

end A257921

/-! ## A257921.P12905113130272617010

`A259668(2+3*n)`
-/

namespace A257921.P12905113130272617010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259668 (2 + 3 * n)

end

end A257921.P12905113130272617010

namespace A257921

/-- `A259668(2+3*n)` -/
def P12905113130272617010.Spec : Prop :=
  ∀ n, P12905113130272617010.a n = A257921 n

end A257921

/-! ## A257921.P17109985943047764294

`A128580(A016957(n))`
-/

namespace A257921.P17109985943047764294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128580 (A016957 n).toNat

end

end A257921.P17109985943047764294

namespace A257921

/-- `A128580(A016957(n))` -/
def P17109985943047764294.Spec : Prop :=
  ∀ n, P17109985943047764294.a n = A257921 n

end A257921

/-! ## A257921.P1868478098069391828

`A115660(A017137(n))`
-/

namespace A257921.P1868478098069391828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115660 (A017137 n).toNat

end

end A257921.P1868478098069391828

namespace A257921

/-- `A115660(A017137(n))` -/
def P1868478098069391828.Spec : Prop :=
  ∀ n, P1868478098069391828.a n = A257921 n

end A257921

/-! ## A257921.P12958761843737985090

`A128581(A017629(n))`
-/

namespace A257921.P12958761843737985090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128581 (A017629 n).toNat

end

end A257921.P12958761843737985090

namespace A257921

/-- `A128581(A017629(n))` -/
def P12958761843737985090.Spec : Prop :=
  ∀ n, P12958761843737985090.a n = A257921 n

end A257921

/-!
# A257924: Primes p with p-1, p+1, prime(p)-1 and prime(p)+1 all practical.

The programs for A257924, there is no canonical definition to state claims against.
-/

/-! ## A257924.P8986484723684618051

`∩[A210479(n+1), A000720(A210479(n+1))]`
-/

namespace A257924.P8986484723684618051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210479 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A210479 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257924.P8986484723684618051

/-!
# A257925: a(n) = (n^2 - n + 1)*(n^2 + n - 1).

The programs for A257925, the canonical program `A257925.P4485918623487295472` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257925 has offset 1).

The definition of A257925 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((n+1)²-(n+1)+1)*((n+1)²+n+1-1)` (program `A257925.P4485918623487295472`, by `A257925.P4485918623487295472.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A257925.P13565029965640218009

`ogf((1+10x+12x^2+2x^3-x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A257925.P13565029965640218009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10, 12, 2, -1] [1, -5, 10, -10, 5, -1] n

end

end A257925.P13565029965640218009

namespace A257925

/-- `ogf((1+10x+12x^2+2x^3-x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P13565029965640218009.Spec : Prop :=
  ∀ n, P13565029965640218009.a n = A257925 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13565029965640218009.correct : P13565029965640218009.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A257925, Nat.add_sub_cancel, A257925.P13565029965640218009.a, A257925.P4485918623487295472.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A257925

/-! ## A257925.P4485918623487295472

`((n+1)²-(n+1)+1)*((n+1)²+n+1-1)`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257925

/-- `((n+1)²-(n+1)+1)*((n+1)²+n+1-1)` -/
def P4485918623487295472.Spec : Prop :=
  ∀ n, P4485918623487295472.a n = A257925 (n + 1)

theorem P4485918623487295472.correct : P4485918623487295472.Spec := by
  intro n
  simp only [A257925, Nat.add_sub_cancel]

end A257925

/-! ## A257925.P7900478173609054794

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=15, a(2)=77, a(3)=247, a(4)=609`
-/

namespace A257925.P7900478173609054794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15, 77, 247, 609] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A257925.P7900478173609054794

namespace A257925

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P7900478173609054794.Spec : Prop :=
  ∀ n, P7900478173609054794.a n = A257925 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P7900478173609054794.correct : P7900478173609054794.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A257925, Nat.add_sub_cancel, A257925.P7900478173609054794.a, A257925.P4485918623487295472.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A257925, Nat.add_sub_cancel, A257925.P7900478173609054794.a, A257925.P4485918623487295472.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [h1, h2, h3, h4, h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A257925

/-! ## A257925.P15050964313440178956

`xor(n, -1)^4-n²`
-/

namespace A257925.P15050964313440178956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-1) ^ 4 - (n ^ 2 : ℤ)

end

end A257925.P15050964313440178956

namespace A257925

/-- `xor(n, -1)^4-n²` -/
def P15050964313440178956.Spec : Prop :=
  ∀ n, P15050964313440178956.a n = A257925 (n + 1)

end A257925

/-! ## A257925.P1766615501030009237

`record[(1-n)^4]-n²`
-/

namespace A257925.P1766615501030009237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n ^ 2 : ℤ)

end

end A257925.P1766615501030009237

namespace A257925

/-- `record[(1-n)^4]-n²` -/
def P1766615501030009237.Spec : Prop :=
  ∀ n, P1766615501030009237.a n = A257925 (n + 1)

end A257925

/-! ## A257925.P16201287384995724223

`xor(n, -1)²²-n²`
-/

namespace A257925.P16201287384995724223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.xor (n : ℤ) (-1) ^ 2) ^ 2 - (n ^ 2 : ℤ)

end

end A257925.P16201287384995724223

namespace A257925

/-- `xor(n, -1)²²-n²` -/
def P16201287384995724223.Spec : Prop :=
  ∀ n, P16201287384995724223.a n = A257925 (n + 1)

end A257925

/-! ## A257925.P13393527871813359745

`record[(n-1)²]²-n²`
-/

namespace A257925.P13393527871813359745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2 - (n ^ 2 : ℤ)

end

end A257925.P13393527871813359745

namespace A257925

/-- `record[(n-1)²]²-n²` -/
def P13393527871813359745.Spec : Prop :=
  ∀ n, P13393527871813359745.a n = A257925 (n + 1)

end A257925

/-! ## A257925.P7525322214235293050

`or(1, (n+1)²²-n²)`
-/

namespace A257925.P7525322214235293050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((((n + 1) ^ 2) ^ 2 : ℤ) - (n ^ 2 : ℤ))

end

end A257925.P7525322214235293050

namespace A257925

/-- `or(1, (n+1)²²-n²)` -/
def P7525322214235293050.Spec : Prop :=
  ∀ n, P7525322214235293050.a n = A257925 (n + 1)

end A257925

/-! ## A257925.P14395886385651776630

`∑[a(n-1)+2]²-n²` with `a(0)=1`
-/

namespace A257925.P14395886385651776630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n ^ 2 : ℤ)

end

end A257925.P14395886385651776630

namespace A257925

/-- `∑[a(n-1)+2]²-n²` -/
def P14395886385651776630.Spec : Prop :=
  ∀ n, P14395886385651776630.a n = A257925 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14395886385651776630.correct : P14395886385651776630.Spec := by
  sequence_tactic Tactics.keepers_merged [A257925] [A257925.P14395886385651776630.f1, A257925.P14395886385651776630.a, A257925.P4485918623487295472.a] []

end A257925

/-! ## A257925.P15296823562934061856

`lcm(∑[2*n]+1, (n+1)²+n)`
-/

namespace A257925.P15296823562934061856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (∑ j ∈ Finset.range (n + 1), f1 j + 1) ((n + 1) ^ 2 + n)

end

end A257925.P15296823562934061856

namespace A257925

/-- `lcm(∑[2*n]+1, (n+1)²+n)` -/
def P15296823562934061856.Spec : Prop :=
  ∀ n, (P15296823562934061856.a n : ℤ) = A257925 (n + 1)

end A257925

/-! ## A257925.P15566860134844468964

`(n+1)^4-∑[a(n-1)+2]` with `a(0)=0, a(1)=1`
-/

namespace A257925.P15566860134844468964
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A257925.P15566860134844468964

namespace A257925

/-- `(n+1)^4-∑[a(n-1)+2]` -/
def P15566860134844468964.Spec : Prop :=
  ∀ n, P15566860134844468964.a n = A257925 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15566860134844468964.correct : P15566860134844468964.Spec := by
  sequence_tactic Tactics.keepers_merged [A257925] [A257925.P15566860134844468964.f1, A257925.P15566860134844468964.a, A257925.P4485918623487295472.a] []

end A257925

/-! ## A257925.P341680281433919558

`floor((n+1)²²-a(n-1)/n²)` with `a(0)=1`
-/

namespace A257925.P341680281433919558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(((n + 1) ^ 2) ^ 2 : ℚ) - (a (n - 1) : ℚ) / (n ^ 2 : ℚ)⌋

end

end A257925.P341680281433919558

namespace A257925

/-- `floor((n+1)²²-a(n-1)/n²)` -/
def P341680281433919558.Spec : Prop :=
  ∀ n, P341680281433919558.a n = A257925 (n + 1)

end A257925

/-! ## A257925.P9778825810552780064

`Δ[A303916(n)+n²]`
-/

namespace A257925.P9778825810552780064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303916 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257925.P9778825810552780064

namespace A257925

/-- `Δ[A303916(n)+n²]` -/
def P9778825810552780064.Spec : Prop :=
  ∀ n, P9778825810552780064.a n = A257925 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9778825810552780064.correct : P9778825810552780064.Spec := by
  intro n
  simp only [A257925, Nat.add_sub_cancel, A257925.P9778825810552780064.f1, A257925.P9778825810552780064.a, A257925.P4485918623487295472.a, A303916, A303916.P3281210226866267214.a, A112851, A112851.P3509678247836955067.f1, A112851.P3509678247836955067.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A257925

/-! ## A257925.P7119757504330220557

`(n+1)²²-A000290(n)`
-/

namespace A257925.P7119757504330220557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2) ^ 2 : ℤ) - A000290 n

end

end A257925.P7119757504330220557

namespace A257925

/-- `(n+1)²²-A000290(n)` -/
def P7119757504330220557.Spec : Prop :=
  ∀ n, P7119757504330220557.a n = A257925 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7119757504330220557.correct : P7119757504330220557.Spec := by
  intro n
  simp only [A257925, Nat.add_sub_cancel, A257925.P7119757504330220557.a, A257925.P4485918623487295472.a, A000290, A000290.P12206242496348924484.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257925

/-! ## A257925.P2029542574106572076

`A047928(n+2)+2*n+1`
-/

namespace A257925.P2029542574106572076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047928 (n + 2) + (2 * n + 1 : ℤ)

end

end A257925.P2029542574106572076

namespace A257925

/-- `A047928(n+2)+2*n+1` -/
def P2029542574106572076.Spec : Prop :=
  ∀ n, P2029542574106572076.a n = A257925 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2029542574106572076.correct : P2029542574106572076.Spec := by
  intro n
  simp only [A257925, Nat.add_sub_cancel, A257925.P2029542574106572076.a, A257925.P4485918623487295472.a, A047928, A047928.P2133462667812654379.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257925

/-! ## A257925.P14035812629998684576

`2*∑[lcm(n, A000217(2*n+1))+1]-1`
-/

namespace A257925.P14035812629998684576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A000217 (2 * n + 1)) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ) - 1

end

end A257925.P14035812629998684576

namespace A257925

/-- `2*∑[lcm(n, A000217(2*n+1))+1]-1` -/
def P14035812629998684576.Spec : Prop :=
  ∀ n, P14035812629998684576.a n = A257925 (n + 1)

end A257925

/-! ## A257925.P4027616941330780197

`A105374(n)+A082113(n)`
-/

namespace A257925.P4027616941330780197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105374 n + A082113 n

end

end A257925.P4027616941330780197

namespace A257925

/-- `A105374(n)+A082113(n)` -/
def P4027616941330780197.Spec : Prop :=
  ∀ n, P4027616941330780197.a n = A257925 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4027616941330780197.correct : P4027616941330780197.Spec := by
  intro n
  simp only [A257925, Nat.add_sub_cancel, A257925.P4027616941330780197.a, A257925.P4485918623487295472.a, A082113, A082113.P7246514355658076769.a, A105374, A105374.P15227727533401661173.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257925

/-! ## A257925.P6939820396119218988

`A126274(n)+A085740(n)`
-/

namespace A257925.P6939820396119218988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126274 n + A085740 n

end

end A257925.P6939820396119218988

namespace A257925

/-- `A126274(n)+A085740(n)` -/
def P6939820396119218988.Spec : Prop :=
  ∀ n, P6939820396119218988.a n = A257925 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6939820396119218988.correct : P6939820396119218988.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257925] [A257925.P6939820396119218988.a, A257925.P4485918623487295472.a] [A085740, A085740.P12390223736004590739.a, A126274, A126274.P10511103189977053010.a]

end A257925

/-! ## A257925.P5361215847917243209

`A261893(n)+A085540(n)`
-/

namespace A257925.P5361215847917243209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261893 n + A085540 n

end

end A257925.P5361215847917243209

namespace A257925

/-- `A261893(n)+A085540(n)` -/
def P5361215847917243209.Spec : Prop :=
  ∀ n, P5361215847917243209.a n = A257925 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5361215847917243209.correct : P5361215847917243209.Spec := by
  intro n
  simp only [A257925, Nat.add_sub_cancel, A257925.P5361215847917243209.a, A257925.P4485918623487295472.a, A085540, A085540.P1594090999451982572.a, A261893, A261893.P3894214550865537964.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257925

/-! ## A257925.P17706787676803126427

`A204674(n)+A185065(n)`
-/

namespace A257925.P17706787676803126427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204674 n + A185065 n

end

end A257925.P17706787676803126427

namespace A257925

/-- `A204674(n)+A185065(n)` -/
def P17706787676803126427.Spec : Prop :=
  ∀ n, P17706787676803126427.a n = A257925 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17706787676803126427.correct : P17706787676803126427.Spec := by
  intro n
  simp only [A257925, Nat.add_sub_cancel, A257925.P17706787676803126427.a, A257925.P4485918623487295472.a, A185065, A185065.P13419024490524670823.a, A204674, A204674.P410369923834642929.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257925

/-!
# A257926: Least positive integer k such that prime(k*n)+2 = prime(i*n)*prime(j*n) for some 0 < i < j.

The programs for A257926, there is no canonical definition to state claims against.
-/

/-! ## A257926.P13055422429240887169

`floor(A223544(A002110(n+1)+1)/(n+1))+3`
-/

namespace A257926.P13055422429240887169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A223544 (A002110 (n + 1) + 1).toNat : ℚ) / (n + 1 : ℚ)⌋ + 3

end

end A257926.P13055422429240887169

/-!
# A257927: Array read by antidiagonals: M[i,j] = j-th decimal digit of (i+1)/(i-1) for i, j = 1,2,3,4,5,... or 0 if undefined.

The programs for A257927, there is no canonical definition to state claims against.
-/

/-! ## A257927.P3475543684943594864

`A265578(n+3)*A265604(A265608(n))`
-/

namespace A257927.P3475543684943594864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265578 (n + 3) * A265604 (A265608 n).toNat

end

end A257927.P3475543684943594864

/-! ## A257927.P4754246266845120396

`A265576(n+5)*A265604(A265608(n))`
-/

namespace A257927.P4754246266845120396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265576 (n + 5) * A265604 (A265608 n).toNat

end

end A257927.P4754246266845120396

/-! ## A257927.P50388232441220573

`A014963(A104249(n))*A265604(A265608(n))`
-/

namespace A257927.P50388232441220573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A104249 n).toNat * A265604 (A265608 n).toNat

end

end A257927.P50388232441220573

/-! ## A257927.P3148407594083809250

`A014963(A265611(n))*A265604(A265608(n))`
-/

namespace A257927.P3148407594083809250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A265611 n).toNat * A265604 (A265608 n).toNat

end

end A257927.P3148407594083809250

/-!
# A257931: Period 24 sequence [0, 1, 1, 0, -2, -1, 0, 1, 0, 0, -1, -1, 0, 1, 1, 0, 0, -1, 0, 1, 2, 0, -1, -1].

The programs for A257931, the canonical program `A257931.P15398628040805296260` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257931 has offset 0).

The definition of A257931 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A257931.P15398628040805296260

`ogf((x-x^4-x^6+x^9)/(1-x+x^2-x^4+x^5-x^6+x^8-x^9+x^10))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257931

/-- `ogf((x-x^4-x^6+x^9)/(1-x+x^2-x^4+x^5-x^6+x^8-x^9+x^10))` -/
def P15398628040805296260.Spec : Prop :=
  ∀ n, P15398628040805296260.a n = A257931 n

theorem P15398628040805296260.correct : P15398628040805296260.Spec := by
  intro n
  simp only [A257931]

end A257931

/-!
# A257932: Expansion of 1/(1-x-x^2-x^3+x^5+x^7).

The programs for A257932, the canonical program `A257932.P10409989291078517362` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257932 has offset 0).

The definition of A257932 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-x^2-x^3+x^5+x^7))` (program `A257932.P10409989291078517362`, by `A257932.P10409989291078517362.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A257932.P10409989291078517362

`ogf(1/(1-x-x^2-x^3+x^5+x^7))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257932

/-- `ogf(1/(1-x-x^2-x^3+x^5+x^7))` -/
def P10409989291078517362.Spec : Prop :=
  ∀ n, P10409989291078517362.a n = A257932 n

theorem P10409989291078517362.correct : P10409989291078517362.Spec := by
  intro n
  simp only [A257932]

end A257932

/-! ## A257932.P1210586149485258582

`a(n-1)+a(n-2)+a(n-3)-a(n-5)-a(n-7)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=7, a(5)=12, a(6)=22`
-/

namespace A257932.P1210586149485258582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 4, 7, 12, 22] fun n a =>
  a (n - 1) + a (n - 2) + a (n - 3) - a (n - 5) - a (n - 7)

end

end A257932.P1210586149485258582

namespace A257932

/-- `a(n-1)+a(n-2)+a(n-3)-a(n-5)-a(n-7)` -/
def P1210586149485258582.Spec : Prop :=
  ∀ n, P1210586149485258582.a n = A257932 n

/-- Found by the tactic `generating_function`. -/
theorem P1210586149485258582.correct : P1210586149485258582.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A257932, Nat.add_sub_cancel, A257932.P1210586149485258582.a, A257932.P10409989291078517362.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A257932

/-! ## A257932.P15669929121946854989

`A233522(2*n)`
-/

namespace A257932.P15669929121946854989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233522 (2 * n)

end

end A257932.P15669929121946854989

namespace A257932

/-- `A233522(2*n)` -/
def P15669929121946854989.Spec : Prop :=
  ∀ n, P15669929121946854989.a n = A257932 n

end A257932

/-! ## A257932.P10447027763107067686

`A017830(2*n+5)`
-/

namespace A257932.P10447027763107067686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017830 (2 * n + 5)

end

end A257932.P10447027763107067686

namespace A257932

/-- `A017830(2*n+5)` -/
def P10447027763107067686.Spec : Prop :=
  ∀ n, P10447027763107067686.a n = A257932 n

end A257932

/-! ## A257932.P1801738205108300204

`A193147(n)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A257932.P1801738205108300204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A193147 n + a (n - 2)

end

end A257932.P1801738205108300204

namespace A257932

/-- `A193147(n)+a(n-2)` -/
def P1801738205108300204.Spec : Prop :=
  ∀ n, P1801738205108300204.a n = A257932 n

end A257932

/-! ## A257932.P14008637836153109290

`A060945(n)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A257932.P14008637836153109290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  A060945 n + a (n - 3)

end

end A257932.P14008637836153109290

namespace A257932

/-- `A060945(n)+a(n-3)` -/
def P14008637836153109290.Spec : Prop :=
  ∀ n, P14008637836153109290.a n = A257932 n

end A257932

/-! ## A257932.P2276779781738015083

`∑[A003520(2*n+1)-A017818(2*n+1)]`
-/

namespace A257932.P2276779781738015083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003520 (2 * n + 1) - A017818 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257932.P2276779781738015083

namespace A257932

/-- `∑[A003520(2*n+1)-A017818(2*n+1)]` -/
def P2276779781738015083.Spec : Prop :=
  ∀ n, P2276779781738015083.a n = A257932 n

end A257932

/-! ## A257932.P7446136117019989764

`round(A247907(2*n)/ratio[A247907(2*n+1)])`
-/

namespace A257932.P7446136117019989764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247907 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A247907 (2 * n) : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ)))

end

end A257932.P7446136117019989764

namespace A257932

/-- `round(A247907(2*n)/ratio[A247907(2*n+1)])` -/
def P7446136117019989764.Spec : Prop :=
  ∀ n, P7446136117019989764.a n = A257932 n

end A257932

/-!
# A257933: Prime p such that sqrt(p+2) is semiprime (A001358).

The programs for A257933, the canonical program `A257933.P6574543039300154657` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257933 has offset 1).

The definition of A257933 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 447 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257933.P1688250852990160423

`record[A059772(A046315(1+n))]`
-/

namespace A257933.P1688250852990160423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059772 (A046315 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257933.P1688250852990160423

namespace A257933

/-- `record[A059772(A046315(1+n))]` -/
def P1688250852990160423.Spec : Prop :=
  ∀ n, P1688250852990160423.a n = A257933 (n + 1)

end A257933

/-! ## A257933.P14374625248423889930

`record[A059772(sqrt(A075730(1+n)))]`
-/

namespace A257933.P14374625248423889930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059772 (SequenceMachineLib.roundAway (Real.sqrt (A075730 (1 + n) : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257933.P14374625248423889930

namespace A257933

/-- `record[A059772(sqrt(A075730(1+n)))]` -/
def P14374625248423889930.Spec : Prop :=
  ∀ n, P14374625248423889930.a n = A257933 (n + 1)

end A257933

/-! ## A257933.P6574543039300154657

`record[A164314(sqrt(A075730(1+n)))]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A257933

/-- `record[A164314(sqrt(A075730(1+n)))]` -/
def P6574543039300154657.Spec : Prop :=
  ∀ n, P6574543039300154657.a n = A257933 (n + 1)

theorem P6574543039300154657.correct : P6574543039300154657.Spec := by
  intro n
  simp only [A257933, Nat.add_sub_cancel]

end A257933

/-! ## A257933.P11243101382597407143

`A059772(∩[A001358(n+1), A028870(n+1)])`
-/

namespace A257933.P11243101382597407143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028870 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059772 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A257933.P11243101382597407143

namespace A257933

/-- `A059772(∩[A001358(n+1), A028870(n+1)])` -/
def P11243101382597407143.Spec : Prop :=
  ∀ n, P11243101382597407143.a n = A257933 (n + 1)

end A257933

/-! ## A257933.P5964371460955858818

`A113425(∩[A001358(n+1), A028870(n+1)])`
-/

namespace A257933.P5964371460955858818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028870 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113425 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A257933.P5964371460955858818

namespace A257933

/-- `A113425(∩[A001358(n+1), A028870(n+1)])` -/
def P5964371460955858818.Spec : Prop :=
  ∀ n, P5964371460955858818.a n = A257933 (n + 1)

end A257933

/-! ## A257933.P14937583309559510575

`p?[A074985(n+1)-2]`
-/

namespace A257933.P14937583309559510575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074985 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A257933.P14937583309559510575

namespace A257933

/-- `p?[A074985(n+1)-2]` -/
def P14937583309559510575.Spec : Prop :=
  ∀ n, P14937583309559510575.a n = A257933 (n + 1)

end A257933

/-! ## A257933.P7774957335459863233

`p?[A001358(n+1)²-2]`
-/

namespace A257933.P7774957335459863233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1) ^ 2 - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A257933.P7774957335459863233

namespace A257933

/-- `p?[A001358(n+1)²-2]` -/
def P7774957335459863233.Spec : Prop :=
  ∀ n, P7774957335459863233.a n = A257933 (n + 1)

end A257933

/-! ## A257933.P12031573462203342200

`p?[A176540(n+1)²-2]`
-/

namespace A257933.P12031573462203342200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (n + 1) ^ 2 - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A257933.P12031573462203342200

namespace A257933

/-- `p?[A176540(n+1)²-2]` -/
def P12031573462203342200.Spec : Prop :=
  ∀ n, P12031573462203342200.a n = A257933 (n + 1)

end A257933

/-! ## A257933.P7924949975984534608

`p?[record[A179312(n+1)²-2]]`
-/

namespace A257933.P7924949975984534608
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179312 (n + 1) ^ 2 - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A257933.P7924949975984534608

namespace A257933

/-- `p?[record[A179312(n+1)²-2]]` -/
def P7924949975984534608.Spec : Prop :=
  ∀ n, P7924949975984534608.a n = A257933 (n + 1)

end A257933

/-! ## A257933.P4200299694351668418

`p?[record[A210615(n+1)²-2]]`
-/

namespace A257933.P4200299694351668418
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210615 (n + 1) ^ 2 - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A257933.P4200299694351668418

namespace A257933

/-- `p?[record[A210615(n+1)²-2]]` -/
def P4200299694351668418.Spec : Prop :=
  ∀ n, P4200299694351668418.a n = A257933 (n + 1)

end A257933

/-!
# A257934: Expansion of 1/(1-x-x^2-x^3-x^4+x^5+x^6+x^7).

The programs for A257934, the canonical program `A257934.P17870763221034290212` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257934 has offset 0).

The definition of A257934 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-x^2-x^3-x^4+x^5+x^6+x^7))` (program `A257934.P17870763221034290212`, by `A257934.P17870763221034290212.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A257934.P17870763221034290212

`ogf(1/(1-x-x^2-x^3-x^4+x^5+x^6+x^7))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257934

/-- `ogf(1/(1-x-x^2-x^3-x^4+x^5+x^6+x^7))` -/
def P17870763221034290212.Spec : Prop :=
  ∀ n, P17870763221034290212.a n = A257934 n

theorem P17870763221034290212.correct : P17870763221034290212.Spec := by
  intro n
  simp only [A257934]

end A257934

/-! ## A257934.P16171070780000376575

`∑[A283834(n)]`
-/

namespace A257934.P16171070780000376575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283834 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257934.P16171070780000376575

namespace A257934

/-- `∑[A283834(n)]` -/
def P16171070780000376575.Spec : Prop :=
  ∀ n, P16171070780000376575.a n = A257934 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16171070780000376575.correct : P16171070780000376575.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A257934, Nat.add_sub_cancel, A257934.P16171070780000376575.f1, A257934.P16171070780000376575.a, A257934.P17870763221034290212.a, A283834, A283834.P6566756163978164435.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -1, -1, -1, -1, 1, 1, 1] [1] [1, -1, -1, -1, -1, 1, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, 0, -1, -2, -3, -2, -1] [1] [1, 0, -1, -2, -3, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A257934

/-! ## A257934.P15340406107944310212

`A154949(n)-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A257934.P15340406107944310212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A154949 n - a (n - 2)

end

end A257934.P15340406107944310212

namespace A257934

/-- `A154949(n)-a(n-2)` -/
def P15340406107944310212.Spec : Prop :=
  ∀ n, P15340406107944310212.a n = A257934 n

end A257934

/-! ## A257934.P1070845851154731088

`∑[A075111(n+1)-a(n-1)]` with `a(0)=1`
-/

namespace A257934.P1070845851154731088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A075111 (n + 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257934.P1070845851154731088

namespace A257934

/-- `∑[A075111(n+1)-a(n-1)]` -/
def P1070845851154731088.Spec : Prop :=
  ∀ n, P1070845851154731088.a n = A257934 n

end A257934

/-! ## A257934.P16842959048938263524

`ceil(∑[A135491(n)/4])`
-/

namespace A257934.P16842959048938263524
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135491 n : ℚ) / 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A257934.P16842959048938263524

namespace A257934

/-- `ceil(∑[A135491(n)/4])` -/
def P16842959048938263524.Spec : Prop :=
  ∀ n, P16842959048938263524.a n = A257934 n

end A257934

/-! ## A257934.P5090032683737451974

`ceil(A008937(n+1)/2)`
-/

namespace A257934.P5090032683737451974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A008937 (n + 1) : ℚ) / 2⌉

end

end A257934.P5090032683737451974

namespace A257934

/-- `ceil(A008937(n+1)/2)` -/
def P5090032683737451974.Spec : Prop :=
  ∀ n, P5090032683737451974.a n = A257934 n

end A257934

/-! ## A257934.P1910214132879194415

`floor(A192804(n+3)/2)`
-/

namespace A257934.P1910214132879194415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A192804 (n + 3) : ℚ) / 2⌋

end

end A257934.P1910214132879194415

namespace A257934

/-- `floor(A192804(n+3)/2)` -/
def P1910214132879194415.Spec : Prop :=
  ∀ n, P1910214132879194415.a n = A257934 n

end A257934

/-! ## A257934.P3556095060601239992

`ceil(Δ[A062544(n)/2])`
-/

namespace A257934.P3556095060601239992
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062544 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A257934.P3556095060601239992

namespace A257934

/-- `ceil(Δ[A062544(n)/2])` -/
def P3556095060601239992.Spec : Prop :=
  ∀ n, P3556095060601239992.a n = A257934 n

end A257934

/-! ## A257934.P9938416366082650751

`floor(A288465(n+1)/4)`
-/

namespace A257934.P9938416366082650751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A288465 (n + 1) : ℚ) / 4⌋

end

end A257934.P9938416366082650751

namespace A257934

/-- `floor(A288465(n+1)/4)` -/
def P9938416366082650751.Spec : Prop :=
  ∀ n, P9938416366082650751.a n = A257934 n

end A257934

/-! ## A257934.P4687345938808261434

`ceil(A054668(n+2)/4)`
-/

namespace A257934.P4687345938808261434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A054668 (n + 2) : ℚ) / 4⌉

end

end A257934.P4687345938808261434

namespace A257934

/-- `ceil(A054668(n+2)/4)` -/
def P4687345938808261434.Spec : Prop :=
  ∀ n, P4687345938808261434.a n = A257934 n

end A257934

/-! ## A257934.P10184452999616924119

`round(A000213(n+3)/4)`
-/

namespace A257934.P10184452999616924119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000213 (n + 3) : ℚ) / 4)

end

end A257934.P10184452999616924119

namespace A257934

/-- `round(A000213(n+3)/4)` -/
def P10184452999616924119.Spec : Prop :=
  ∀ n, P10184452999616924119.a n = A257934 n

end A257934

/-! ## A257934.P4751872810718599970

`round(Δ[A027053(n+2)]/4)`
-/

namespace A257934.P4751872810718599970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027053 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((f1 (n + 1) - f1 n : ℚ) / 4)

end

end A257934.P4751872810718599970

namespace A257934

/-- `round(Δ[A027053(n+2)]/4)` -/
def P4751872810718599970.Spec : Prop :=
  ∀ n, P4751872810718599970.a n = A257934 n

end A257934

/-! ## A257934.P8301862565156592072

`ceil(∑[A106522(∑[n])/2])`
-/

namespace A257934.P8301862565156592072
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A106522 (∑ j ∈ Finset.range (n + 1), f2 j) : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A257934.P8301862565156592072

namespace A257934

/-- `ceil(∑[A106522(∑[n])/2])` -/
def P8301862565156592072.Spec : Prop :=
  ∀ n, P8301862565156592072.a n = A257934 n

end A257934

/-!
# A257935: Numerators of the inverse binomial transform of the Bernoulli numbers with B(1)=1.

The programs for A257935, there is no canonical definition to state claims against.
-/

/-! ## A257935.P3009754657831845361

`2*A027641(n)*A176591(n)/A027642(n)-A176328(n)`
-/

namespace A257935.P3009754657831845361
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A027641 n * A176591 n : ℚ) / (A027642 n : ℚ) - (A176328 n : ℚ)

end

end A257935.P3009754657831845361

/-! ## A257935.P16426436861864316152

`A027641(n)+A176289(n)*A176447(n)`
-/

namespace A257935.P16426436861864316152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027641 n + A176289 n * A176447 n

end

end A257935.P16426436861864316152

/-! ## A257935.P14216746971912226615

`A027641(n)+A176327(n)-A176328(n)`
-/

namespace A257935.P14216746971912226615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027641 n + (A176327 n - A176328 n)

end

end A257935.P14216746971912226615

/-! ## A257935.P2338491652061789056

`A164555(n)+n*A176447(A027642(n))`
-/

namespace A257935.P2338491652061789056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164555 n + (n : ℤ) * A176447 (A027642 n).toNat

end

end A257935.P2338491652061789056

/-! ## A257935.P6137836770967371940

`A176447(A164869(n))+A164555(n)`
-/

namespace A257935.P6137836770967371940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176447 (A164869 n).toNat + A164555 n

end

end A257935.P6137836770967371940

/-!
# A257936: Decimal expansion of 11/18.

The programs for A257936, the canonical program `A257936.P3457639825361247792` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257936 has offset 0).

The definition of A257936 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A257936.anchor (n : ℕ) : A257936 n = ((11 * 10 ^ (n + 1) / 18 % 10 : ℕ) : ℤ)` in `Proof.A257.A257936`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A257936.P3457639825361247792

`ogf((6-5x)/(1-x))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257936

/-- `ogf((6-5x)/(1-x))` -/
def P3457639825361247792.Spec : Prop :=
  ∀ n, P3457639825361247792.a n = A257936 n

theorem P3457639825361247792.correct : P3457639825361247792.Spec := by
  intro n
  simp only [A257936]

end A257936

/-!
# A257939: x-values in the solutions to x^2 + x = 5*y^2 + y.

The programs for A257939, the canonical program `A257939.P9408379655323665726` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257939 has offset 1).

The definition of A257939 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A257939.P4062573815745663448

`ogf((2x+114x^2+38x^3+6x^4)/(1-x-322x^2+322x^3+x^4-x^5))`
-/

namespace A257939.P4062573815745663448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 114, 38, 6] [1, -1, -322, 322, 1, -1] n

end

end A257939.P4062573815745663448

namespace A257939

/-- `ogf((2x+114x^2+38x^3+6x^4)/(1-x-322x^2+322x^3+x^4-x^5))` -/
def P4062573815745663448.Spec : Prop :=
  ∀ n, P4062573815745663448.a n = A257939 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4062573815745663448.correct : P4062573815745663448.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A257939, Nat.add_sub_cancel, A257939.P4062573815745663448.a, A257939.P9408379655323665726.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A257939

/-! ## A257939.P9408379655323665726

`322*a(n-2)-a(n-4)+160` with `a(0)=0, a(1)=2, a(2)=116, a(3)=798`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257939

/-- `322*a(n-2)-a(n-4)+160` -/
def P9408379655323665726.Spec : Prop :=
  ∀ n, P9408379655323665726.a n = A257939 (n + 1)

theorem P9408379655323665726.correct : P9408379655323665726.Spec := by
  intro n
  simp only [A257939, Nat.add_sub_cancel]

end A257939

/-! ## A257939.P9467909521201790716

`A077259(comp[or(2, n)])`
-/

namespace A257939.P9467909521201790716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077259 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A257939.P9467909521201790716

namespace A257939

/-- `A077259(comp[or(2, n)])` -/
def P9467909521201790716.Spec : Prop :=
  ∀ n, P9467909521201790716.a n = A257939 (n + 1)

end A257939

/-! ## A257939.P13754354885258780708

`floor(sqrt(5)*A257940(n+1))`
-/

namespace A257939.P13754354885258780708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (5 : ℝ) * (A257940 (n + 1) : ℝ)⌋

end

end A257939.P13754354885258780708

namespace A257939

/-- `floor(sqrt(5)*A257940(n+1))` -/
def P13754354885258780708.Spec : Prop :=
  ∀ n, P13754354885258780708.a n = A257939 (n + 1)

end A257939

/-! ## A257939.P5563108835418236217

`A004695(A087445(n+1))`
-/

namespace A257939.P5563108835418236217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004695 (A087445 (n + 1)).toNat

end

end A257939.P5563108835418236217

namespace A257939

/-- `A004695(A087445(n+1))` -/
def P5563108835418236217.Spec : Prop :=
  ∀ n, P5563108835418236217.a n = A257939 (n + 1)

end A257939

/-! ## A257939.P15047778772250523982

`A293014(A092899(n+1))`
-/

namespace A257939.P15047778772250523982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293014 (A092899 (n + 1)).toNat

end

end A257939.P15047778772250523982

namespace A257939

/-- `A293014(A092899(n+1))` -/
def P15047778772250523982.Spec : Prop :=
  ∀ n, P15047778772250523982.a n = A257939 (n + 1)

end A257939

/-!
# A257940: y-values in the solutions to x^2 + x = 5*y^2 + y.

The programs for A257940, the canonical program `A257940.P16923459079447526993` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257940 has offset 1).

The definition of A257940 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A257940.P15040975871457674726

`ogf((x+51x^2-17x^3-3x^4)/(1-x-322x^2+322x^3+x^4-x^5))`
-/

namespace A257940.P15040975871457674726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 51, -17, -3] [1, -1, -322, 322, 1, -1] n

end

end A257940.P15040975871457674726

namespace A257940

/-- `ogf((x+51x^2-17x^3-3x^4)/(1-x-322x^2+322x^3+x^4-x^5))` -/
def P15040975871457674726.Spec : Prop :=
  ∀ n, P15040975871457674726.a n = A257940 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15040975871457674726.correct : P15040975871457674726.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A257940, Nat.add_sub_cancel, A257940.P15040975871457674726.a, A257940.P16923459079447526993.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A257940

/-! ## A257940.P16923459079447526993

`322*a(n-2)-a(n-4)+32` with `a(0)=0, a(1)=1, a(2)=52, a(3)=357`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257940

/-- `322*a(n-2)-a(n-4)+32` -/
def P16923459079447526993.Spec : Prop :=
  ∀ n, P16923459079447526993.a n = A257940 (n + 1)

theorem P16923459079447526993.correct : P16923459079447526993.Spec := by
  intro n
  simp only [A257940, Nat.add_sub_cancel]

end A257940

/-! ## A257940.P10448169632129597717

`round(A257939(1+n)/sqrt(5))`
-/

namespace A257940.P10448169632129597717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A257939 (1 + n) : ℝ) / Real.sqrt (5 : ℝ))

end

end A257940.P10448169632129597717

namespace A257940

/-- `round(A257939(1+n)/sqrt(5))` -/
def P10448169632129597717.Spec : Prop :=
  ∀ n, P10448169632129597717.a n = A257940 (n + 1)

end A257940

/-! ## A257940.P9044327048871085472

`A059840(char[2*n]+3*n)/2`
-/

namespace A257940.P9044327048871085472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059840 ((if ∃ j, f1 j = n then 1 else 0) + 3 * n) : ℚ) / 2

end

end A257940.P9044327048871085472

namespace A257940

/-- `A059840(char[2*n]+3*n)/2` -/
def P9044327048871085472.Spec : Prop :=
  ∀ n, P9044327048871085472.a n = (A257940 (n + 1) : ℚ)

end A257940

/-! ## A257940.P7402110732723152951

`floor(A206351(floor((3*n+2)/2))/2)`
-/

namespace A257940.P7402110732723152951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A206351 ⌊(3 * n + 2 : ℚ) / 2⌋.toNat : ℚ) / 2⌋

end

end A257940.P7402110732723152951

namespace A257940

/-- `floor(A206351(floor((3*n+2)/2))/2)` -/
def P7402110732723152951.Spec : Prop :=
  ∀ n, P7402110732723152951.a n = A257940 (n + 1)

end A257940

/-! ## A257940.P8852337230630461147

`A343010(A042963(n+1))`
-/

namespace A257940.P8852337230630461147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343010 (A042963 (n + 1)).toNat

end

end A257940.P8852337230630461147

namespace A257940

/-- `A343010(A042963(n+1))` -/
def P8852337230630461147.Spec : Prop :=
  ∀ n, P8852337230630461147.a n = A257940 (n + 1)

end A257940

/-! ## A257940.P4166201888998272103

`A001654(A047238(n+1))/2`
-/

namespace A257940.P4166201888998272103
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001654 (A047238 (n + 1)).toNat : ℚ) / 2

end

end A257940.P4166201888998272103

namespace A257940

/-- `A001654(A047238(n+1))/2` -/
def P4166201888998272103.Spec : Prop :=
  ∀ n, P4166201888998272103.a n = (A257940 (n + 1) : ℚ)

end A257940

/-! ## A257940.P7360997992265053342

`A000045(xor(1, 3*n))*A001076(n)`
-/

namespace A257940.P7360997992265053342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.xor 1 (3 * n)) * A001076 n

end

end A257940.P7360997992265053342

namespace A257940

/-- `A000045(xor(1, 3*n))*A001076(n)` -/
def P7360997992265053342.Spec : Prop :=
  ∀ n, P7360997992265053342.a n = A257940 (n + 1)

end A257940

/-! ## A257940.P6816865073720344948

`A077262(2*n-n%2)/5`
-/

namespace A257940.P6816865073720344948
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077262 (2 * n - n % 2) : ℚ) / 5

end

end A257940.P6816865073720344948

namespace A257940

/-- `A077262(2*n-n%2)/5` -/
def P6816865073720344948.Spec : Prop :=
  ∀ n, P6816865073720344948.a n = (A257940 (n + 1) : ℚ)

end A257940

/-!
# A257942: a(n) = (n+1)*(n+2)/A014695(n+1), where A014695 is repeat (1, 2, 2, 1).

The programs for A257942, the canonical program `A257942.P10763141913606663310` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257942 has offset 0).

The definition of A257942 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A257942.P5434691472671493534

`ogf((1+9x^2-8x^3+9x^4+x^6)/(1-3x+6x^2-10x^3+12x^4-12x^5+10x^6-6x^7+3x^8-x^9))`
-/

namespace A257942.P5434691472671493534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 9, -8, 9, 0, 1] [1, -3, 6, -10, 12, -12, 10, -6, 3, -1] n

end

end A257942.P5434691472671493534

namespace A257942

/-- `ogf((1+9x^2-8x^3+9x^4+x^6)/(1-3x+6x^2-10x^3+12x^4-12x^5+10x^6-6x^7+3x^8-x^9))` -/
def P5434691472671493534.Spec : Prop :=
  ∀ n, P5434691472671493534.a n = A257942 n

end A257942

/-! ## A257942.P10763141913606663310

`(n+1)*(n+2)/(3/2+(-1)^((2*n+7+(-1)^n)/4)/2)`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257942

/-- `(n+1)*(n+2)/(3/2+(-1)^((2*n+7+(-1)^n)/4)/2)` -/
def P10763141913606663310.Spec : Prop :=
  ∀ n, P10763141913606663310.a n = (A257942 n : ℝ)

end A257942

/-! ## A257942.P14481693411459898800

`(n+1)*(n+2)/A014695(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A257942.P14481693411459898800
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (n + 2) : ℚ) / (A014695 (n + 1) : ℚ)

end

end A257942.P14481693411459898800

namespace A257942

/-- `(n+1)*(n+2)/A014695(n+1)` -/
def P14481693411459898800.Spec : Prop :=
  ∀ n, P14481693411459898800.a n = (A257942 n : ℚ)

end A257942

/-! ## A257942.P14265850988137162836

`and(2, n)!*∑[n+1]`
-/

namespace A257942.P14265850988137162836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.land 2 n) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A257942.P14265850988137162836

namespace A257942

/-- `and(2, n)!*∑[n+1]` -/
def P14265850988137162836.Spec : Prop :=
  ∀ n, (P14265850988137162836.a n : ℤ) = A257942 n

end A257942

/-! ## A257942.P13362446743254404540

`log2(and(2, n)+2)*∑[n+1]`
-/

namespace A257942.P13362446743254404540
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.land 2 n + 2 : ℝ) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)

end

end A257942.P13362446743254404540

namespace A257942

/-- `log2(and(2, n)+2)*∑[n+1]` -/
def P13362446743254404540.Spec : Prop :=
  ∀ n, P13362446743254404540.a n = (A257942 n : ℝ)

end A257942

/-! ## A257942.P14576807044100837499

`gcd(2, ∑[n+1])*∑[n+1]`
-/

namespace A257942.P14576807044100837499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A257942.P14576807044100837499

namespace A257942

/-- `gcd(2, ∑[n+1])*∑[n+1]` -/
def P14576807044100837499.Spec : Prop :=
  ∀ n, (P14576807044100837499.a n : ℤ) = A257942 n

end A257942

/-! ## A257942.P4233077093712953110

`(char[or(2, n)]+1)*∑[n+1]`
-/

namespace A257942.P4233077093712953110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0) + 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A257942.P4233077093712953110

namespace A257942

/-- `(char[or(2, n)]+1)*∑[n+1]` -/
def P4233077093712953110.Spec : Prop :=
  ∀ n, (P4233077093712953110.a n : ℤ) = A257942 n

end A257942

/-! ## A257942.P1023108795709470706

`gcd(∑[n+1]², ∑[n+2+n])`
-/

namespace A257942.P1023108795709470706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2) (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A257942.P1023108795709470706

namespace A257942

/-- `gcd(∑[n+1]², ∑[n+2+n])` -/
def P1023108795709470706.Spec : Prop :=
  ∀ n, (P1023108795709470706.a n : ℤ) = A257942 n

end A257942

/-! ## A257942.P18112031715072283458

`(2-∑[n+1]%2)*∑[n+1]`
-/

namespace A257942.P18112031715072283458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (((∑ j ∈ Finset.range (n + 1), f1 j) % 2 : ℕ) : ℤ)) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A257942.P18112031715072283458

namespace A257942

/-- `(2-∑[n+1]%2)*∑[n+1]` -/
def P18112031715072283458.Spec : Prop :=
  ∀ n, P18112031715072283458.a n = A257942 n

end A257942

/-! ## A257942.P6843365941366922973

`(2-and(1, ∑[n+1]))*∑[n+1]`
-/

namespace A257942.P6843365941366922973
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (Nat.land 1 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A257942.P6843365941366922973

namespace A257942

/-- `(2-and(1, ∑[n+1]))*∑[n+1]` -/
def P6843365941366922973.Spec : Prop :=
  ∀ n, P6843365941366922973.a n = A257942 n

end A257942

/-! ## A257942.P7075035600486577

`((∑[n]+n)%2+1)*∑[n+1]`
-/

namespace A257942.P7075035600486577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + n) % 2 + 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A257942.P7075035600486577

namespace A257942

/-- `((∑[n]+n)%2+1)*∑[n+1]` -/
def P7075035600486577.Spec : Prop :=
  ∀ n, (P7075035600486577.a n : ℤ) = A257942 n

end A257942

/-! ## A257942.P18379952209363939474

`lcm(∑[n]%2+1+n, ∑[n+1])`
-/

namespace A257942.P18379952209363939474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm ((∑ j ∈ Finset.range (n + 1), f1 j) % 2 + 1 + n) (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A257942.P18379952209363939474

namespace A257942

/-- `lcm(∑[n]%2+1+n, ∑[n+1])` -/
def P18379952209363939474.Spec : Prop :=
  ∀ n, (P18379952209363939474.a n : ℤ) = A257942 n

end A257942

/-! ## A257942.P16152594726097401784

`(n+1)*(n+2)/and(2, n+2)!`
-/

namespace A257942.P16152594726097401784
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((n + 2 : ℚ) / (Nat.factorial (Nat.land 2 (n + 2)) : ℚ))

end

end A257942.P16152594726097401784

namespace A257942

/-- `(n+1)*(n+2)/and(2, n+2)!` -/
def P16152594726097401784.Spec : Prop :=
  ∀ n, P16152594726097401784.a n = (A257942 n : ℚ)

end A257942

/-! ## A257942.P6463057981389922402

`∑[n+1]*A130658(n)`
-/

namespace A257942.P6463057981389922402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A130658 n

end

end A257942.P6463057981389922402

namespace A257942

/-- `∑[n+1]*A130658(n)` -/
def P6463057981389922402.Spec : Prop :=
  ∀ n, P6463057981389922402.a n = A257942 n

end A257942

/-! ## A257942.P7083564787755244902

`A062828(n+1)*A176743(n)`
-/

namespace A257942.P7083564787755244902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062828 (n + 1) * A176743 n

end

end A257942.P7083564787755244902

namespace A257942

/-- `A062828(n+1)*A176743(n)` -/
def P7083564787755244902.Spec : Prop :=
  ∀ n, P7083564787755244902.a n = A257942 n

end A257942

/-! ## A257942.P11402066835581437013

`lcm(A069834(n+1), A098181(n))`
-/

namespace A257942.P11402066835581437013
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A069834 (n + 1)) (A098181 n)

end

end A257942.P11402066835581437013

namespace A257942

/-- `lcm(A069834(n+1), A098181(n))` -/
def P11402066835581437013.Spec : Prop :=
  ∀ n, (P11402066835581437013.a n : ℤ) = A257942 n

end A257942

/-! ## A257942.P3515977955819300393

`A226089(n+1)+A160050(n+1)`
-/

namespace A257942.P3515977955819300393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226089 (n + 1) + A160050 (n + 1)

end

end A257942.P3515977955819300393

namespace A257942

/-- `A226089(n+1)+A160050(n+1)` -/
def P3515977955819300393.Spec : Prop :=
  ∀ n, P3515977955819300393.a n = A257942 n

end A257942

/-! ## A257942.P7133623740658410546

`A130658(n)+2*A160050(n+1)`
-/

namespace A257942.P7133623740658410546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130658 n + 2 * A160050 (n + 1)

end

end A257942.P7133623740658410546

namespace A257942

/-- `A130658(n)+2*A160050(n+1)` -/
def P7133623740658410546.Spec : Prop :=
  ∀ n, P7133623740658410546.a n = A257942 n

end A257942

/-! ## A257942.P14607278226405072820

`2*A226089(n+1)-A130658(n)`
-/

namespace A257942.P14607278226405072820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A226089 (n + 1) - A130658 n

end

end A257942.P14607278226405072820

namespace A257942

/-- `2*A226089(n+1)-A130658(n)` -/
def P14607278226405072820.Spec : Prop :=
  ∀ n, P14607278226405072820.a n = A257942 n

end A257942

/-! ## A257942.P16647433991271222119

`lcm(A089594(n+1), A389244(n+1))`
-/

namespace A257942.P16647433991271222119
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A089594 (n + 1)) (A389244 (n + 1))

end

end A257942.P16647433991271222119

namespace A257942

/-- `lcm(A089594(n+1), A389244(n+1))` -/
def P16647433991271222119.Spec : Prop :=
  ∀ n, (P16647433991271222119.a n : ℤ) = A257942 n

end A257942

/-!
# A257943: Array A read by upward antidiagonals in which the entry in row n and column k is defined by A(n,k) = (1 + 3^(n-1)*(2*k - 1))/2, n,k >= 1.

The programs for A257943, the canonical program `A257943.P11054008169613612010` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257943 has offset 1).

The definition of A257943 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A257943.P11054008169613612010

`(1+3^(row(n)-col(n))*(2*(col(n)+1)-1))/2`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257943

/-- `(1+3^(row(n)-col(n))*(2*(col(n)+1)-1))/2` -/
def P11054008169613612010.Spec : Prop :=
  ∀ n, P11054008169613612010.a n = (A257943 (n + 1) : ℚ)

end A257943

/-! ## A257943.P9990128767310597932

`A279724(A038722(1+n))`
-/

namespace A257943.P9990128767310597932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279724 (A038722 (1 + n)).toNat

end

end A257943.P9990128767310597932

namespace A257943

/-- `A279724(A038722(1+n))` -/
def P9990128767310597932.Spec : Prop :=
  ∀ n, P9990128767310597932.a n = A257943 (n + 1)

end A257943

/-! ## A257943.P593211749490600320

`A014682(A140303(n)*A158405(n+1)+1)`
-/

namespace A257943.P593211749490600320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A140303 n * A158405 (n + 1) + 1).toNat

end

end A257943.P593211749490600320

namespace A257943

/-- `A014682(A140303(n)*A158405(n+1)+1)` -/
def P593211749490600320.Spec : Prop :=
  ∀ n, P593211749490600320.a n = A257943 (n + 1)

end A257943

/-!
# A257949: The q-series expansion of an expression related to fermionic systems.

The programs for A257949, there is no canonical definition to state claims against.
-/

/-! ## A257949.P6489305058972948280

`A259825(∑{d}[A094083(n+1), #])`
-/

namespace A257949.P6489305058972948280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094083 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259825 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A257949.P6489305058972948280

/-! ## A257949.P14795965531691411063

`A000217(n^5-n^3)%A007283(n)`
-/

namespace A257949.P14795965531691411063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000217 (n ^ 5 - n ^ 3)) (A007283 n)

end

end A257949.P14795965531691411063

/-! ## A257949.P12421950985732570752

`A004012(gcd(2, ∏{p}[n, #])-A325669(2*n+1))`
-/

namespace A257949.P12421950985732570752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004012 ((Nat.gcd 2 (∏ p ∈ Nat.primeFactors (f1 n), p) : ℤ) - A325669 (2 * n + 1)).toNat

end

end A257949.P12421950985732570752

/-!
# A257950: Numbers n which are both happy (A007770) and bihappy (A257795) numbers.

The programs for A257950, there is no canonical definition to state claims against.
-/

/-! ## A257950.P15777365076479988451

`∩[A007770(n+1), A257795(n+1)]`
-/

namespace A257950.P15777365076479988451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257795 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257950.P15777365076479988451

/-! ## A257950.P4211572830162539306

`filter[A007770(n+1), A257810(#)]`
-/

namespace A257950.P4211572830162539306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007770 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A257810 (f1 j).toNat = 1) n)

end

end A257950.P4211572830162539306

/-!
# A257952: Number of ways to quarter a 2n X 2n chessboard.

The programs for A257952, there is no canonical definition to state claims against.
-/

/-! ## A257952.P6334758825783485941

`A006067(comp[2*(n+1)]+1)`
-/

namespace A257952.P6334758825783485941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006067 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A257952.P6334758825783485941

/-! ## A257952.P12226629961150071994

`∏{e}[A000079(n)², A006067(#)]`
-/

namespace A257952.P12226629961150071994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A006067 (Nat.factorization (f1 n).natAbs p)

end

end A257952.P12226629961150071994

/-!
# A257956: Row sums of A232642, when seen as a triangle read by rows.

The programs for A257956, the canonical program `A257956.P14711192361252430162` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257956 has offset 1).

The definition of A257956 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 228 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257956.P7440096232114311095

`ogf((1+3x+5x^2)/(1-3x-x^2+4x^3+2x^4))`
-/

namespace A257956.P7440096232114311095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 5] [1, -3, -1, 4, 2] n

end

end A257956.P7440096232114311095

namespace A257956

/-- `ogf((1+3x+5x^2)/(1-3x-x^2+4x^3+2x^4))` -/
def P7440096232114311095.Spec : Prop :=
  ∀ n, P7440096232114311095.a n = A257956 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7440096232114311095.correct : P7440096232114311095.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A257956, Nat.add_sub_cancel, A257956.P7440096232114311095.a, A257956.P14711192361252430162.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A257956

/-! ## A257956.P14711192361252430162

`3*a(n-1)+a(n-2)-4*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=6, a(2)=24, a(3)=74`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257956

/-- `3*a(n-1)+a(n-2)-4*a(n-3)-2*a(n-4)` -/
def P14711192361252430162.Spec : Prop :=
  ∀ n, P14711192361252430162.a n = A257956 (n + 1)

theorem P14711192361252430162.correct : P14711192361252430162.Spec := by
  intro n
  simp only [A257956, Nat.add_sub_cancel]

end A257956

/-!
# A257961: List of permutations of the intervals of numbers [0,F(n)) defined by x -> x*F(n-1) mod F(n), where F(n) is the n-th Fibonacci number A000045.

The programs for A257961, the canonical program `A257961.P6712114334569259527` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257961 has offset 0).

The definition of A257961 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257961.P6712114334569259527

`(A087172(n+1)*A194029(n+1))%A130312(n+1)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A257961

/-- `(A087172(n+1)*A194029(n+1))%A130312(n+1)` -/
def P6712114334569259527.Spec : Prop :=
  ∀ n, P6712114334569259527.a n = A257961 n

theorem P6712114334569259527.correct : P6712114334569259527.Spec := by
  intro n
  simp only [A257961]

end A257961

/-! ## A257961.P14856953645177158093

`A004396(A131898(n))%A134478(n)`
-/

namespace A257961.P14856953645177158093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004396 (A131898 n).toNat) (A134478 n)

end

end A257961.P14856953645177158093

namespace A257961

/-- `A004396(A131898(n))%A134478(n)` -/
def P14856953645177158093.Spec : Prop :=
  ∀ n, P14856953645177158093.a n = A257961 n

end A257961

/-! ## A257961.P11719060496769508639

`A118103(A073603(n+1))%A008619(n)`
-/

namespace A257961.P11719060496769508639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A118103 (A073603 (n + 1)).toNat) (A008619 n)

end

end A257961.P11719060496769508639

namespace A257961

/-- `A118103(A073603(n+1))%A008619(n)` -/
def P11719060496769508639.Spec : Prop :=
  ∀ n, P11719060496769508639.a n = A257961 n

end A257961

/-! ## A257961.P6756566944530826587

`and(A027892(n+1), A075120(A027892(n+1)))`
-/

namespace A257961.P6756566944530826587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A027892 (n + 1)) (A075120 (A027892 (n + 1)).toNat)

end

end A257961.P6756566944530826587

namespace A257961

/-- `and(A027892(n+1), A075120(A027892(n+1)))` -/
def P6756566944530826587.Spec : Prop :=
  ∀ n, P6756566944530826587.a n = A257961 n

end A257961

/-!
# A257962: List of successive permutations of the numbers [0,F(n)) achieved by writing the numbers in the Fibonacci/Zeckendorf radix in the form of an (n-2)-bit string, reversing that string, and extracting the numerical value according to Fibonacci/Zeckendorf radix.

The programs for A257962, the canonical program `A257962.P9780008655513323432` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257962 has offset 0).

The definition of A257962 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6775 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257962.P1525328838212742373

`A193564(A349238(2+n)+1)`
-/

namespace A257962.P1525328838212742373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193564 (A349238 (2 + n) + 1).toNat

end

end A257962.P1525328838212742373

namespace A257962

/-- `A193564(A349238(2+n)+1)` -/
def P1525328838212742373.Spec : Prop :=
  ∀ n, P1525328838212742373.a n = A257962 n

end A257962

/-! ## A257962.P9780008655513323432

`A019586(A345201(n+2))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A257962

/-- `A019586(A345201(n+2))` -/
def P9780008655513323432.Spec : Prop :=
  ∀ n, P9780008655513323432.a n = A257962 n

theorem P9780008655513323432.correct : P9780008655513323432.Spec := by
  intro n
  simp only [A257962]

end A257962

/-! ## A257962.P9093699061480388991

`A060144(A349238(n+2)+1)`
-/

namespace A257962.P9093699061480388991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060144 (A349238 (n + 2) + 1).toNat

end

end A257962.P9093699061480388991

namespace A257962

/-- `A060144(A349238(n+2)+1)` -/
def P9093699061480388991.Spec : Prop :=
  ∀ n, P9093699061480388991.a n = A257962 n

end A257962

/-! ## A257962.P2482919378114255926

`A066628(A343150(n+2))`
-/

namespace A257962.P2482919378114255926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066628 (A343150 (n + 2)).toNat

end

end A257962.P2482919378114255926

namespace A257962

/-- `A066628(A343150(n+2))` -/
def P2482919378114255926.Spec : Prop :=
  ∀ n, P2482919378114255926.a n = A257962 n

end A257962

/-! ## A257962.P10450601653686169797

`A019586(A187829(n+2))`
-/

namespace A257962.P10450601653686169797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019586 (A187829 (n + 2)).toNat

end

end A257962.P10450601653686169797

namespace A257962

/-- `A019586(A187829(n+2))` -/
def P10450601653686169797.Spec : Prop :=
  ∀ n, P10450601653686169797.a n = A257962 n

end A257962

/-!
# A257965: Numbers n such that n^3 = a^2 + b^2 and a^3 + b^3 is a square, for some positive integers a and b.

The programs for A257965, there is no canonical definition to state claims against.
-/

/-! ## A257965.P14329459257505493829

`A165775(A345894(n+1))`
-/

namespace A257965.P14329459257505493829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165775 (A345894 (n + 1)).toNat

end

end A257965.P14329459257505493829

/-! ## A257965.P13302836560156938496

`2*A340588(n+1)-A049084(A143600(n))`
-/

namespace A257965.P13302836560156938496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A340588 (n + 1) - A049084 (A143600 n).toNat

end

end A257965.P13302836560156938496

/-!
# A257967: Primes in the 11th-order Fibonacci numbers A127624.

The programs for A257967, there is no canonical definition to state claims against.
-/

/-! ## A257967.P9863291143217560657

`A127624(A257966(n+1))`
-/

namespace A257967.P9863291143217560657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127624 (A257966 (n + 1)).toNat

end

end A257967.P9863291143217560657

/-!
# A257969: Numbers m such that the sum of the digits (sod) of m, m^2, m^3, ..., m^9 are in arithmetic progression: sod(m^(k+1)) - sod(m^k) = f for k=1..8.

The programs for A257969, there is no canonical definition to state claims against.
-/

/-! ## A257969.P3831314036196123215

`A290553(n)-A076282(A001006(n))`
-/

namespace A257969.P3831314036196123215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290553 n - A076282 (A001006 n).toNat

end

end A257969.P3831314036196123215

/-!
# A257970: a(1) = 1, a(2) = 2, a(3) = 5; thereafter a(n) = 2 * Sum_{k=1..n-1} a(k).

The programs for A257970, the canonical program `A257970.P17846954330185068187` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257970 has offset 1).

The definition of A257970 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A257970.P13843088995442908505

`ogf((1-x-x^2+x^3)/(1-3x))`
-/

namespace A257970.P13843088995442908505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1, 1] [1, -3] n

end

end A257970.P13843088995442908505

namespace A257970

/-- `ogf((1-x-x^2+x^3)/(1-3x))` -/
def P13843088995442908505.Spec : Prop :=
  ∀ n, P13843088995442908505.a n = A257970 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13843088995442908505.correct : P13843088995442908505.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A257970, Nat.add_sub_cancel, A257970.P13843088995442908505.a, A257970.P17846954330185068187.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A257970

/-! ## A257970.P17846954330185068187

`3*a(n-1)` with `a(0)=1, a(1)=2, a(2)=5, a(3)=16`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257970

/-- `3*a(n-1)` -/
def P17846954330185068187.Spec : Prop :=
  ∀ n, (P17846954330185068187.a n : ℤ) = A257970 (n + 1)

theorem P17846954330185068187.correct : P17846954330185068187.Spec := by
  intro n
  simp only [A257970, Nat.add_sub_cancel]

end A257970

/-! ## A257970.P17273728468498451027

`round(16*3^(n-3))`
-/

namespace A257970.P17273728468498451027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (16 * (3 : ℚ) ^ ((n : ℤ) - 3 : ℤ))

end

end A257970.P17273728468498451027

namespace A257970

/-- `round(16*3^(n-3))` -/
def P17273728468498451027.Spec : Prop :=
  ∀ n, P17273728468498451027.a n = A257970 (n + 1)

end A257970

/-! ## A257970.P1615179869537763289

`∑{#}[n, A105696(#)*A105696(n-#)]`
-/

namespace A257970.P1615179869537763289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A105696 k * A105696 (n - k)

end

end A257970.P1615179869537763289

namespace A257970

/-- `∑{#}[n, A105696(#)*A105696(n-#)]` -/
def P1615179869537763289.Spec : Prop :=
  ∀ n, P1615179869537763289.a n = A257970 (n + 1)

end A257970

/-! ## A257970.P1542192386066642249

`A326339(A028310(n))+A025579(n+1)`
-/

namespace A257970.P1542192386066642249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326339 (A028310 n).toNat + A025579 (n + 1)

end

end A257970.P1542192386066642249

namespace A257970

/-- `A326339(A028310(n))+A025579(n+1)` -/
def P1542192386066642249.Spec : Prop :=
  ∀ n, P1542192386066642249.a n = A257970 (n + 1)

end A257970

/-! ## A257970.P13062456931758967640

`A326339(n+1)+A326339(A254667(n))`
-/

namespace A257970.P13062456931758967640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326339 (n + 1) + A326339 (A254667 n).toNat

end

end A257970.P13062456931758967640

namespace A257970

/-- `A326339(n+1)+A326339(A254667(n))` -/
def P13062456931758967640.Spec : Prop :=
  ∀ n, P13062456931758967640.a n = A257970 (n + 1)

end A257970

/-! ## A257970.P7884823359163211598

`abs(∏[-a(n-1)])-A118264(n)` with `a(0)=2, a(1)=1, a(2)=4, a(3)=3`
-/

namespace A257970.P7884823359163211598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 4, 3] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∏ j ∈ Finset.range (n + 1), f1 j| - A118264 n

end

end A257970.P7884823359163211598

namespace A257970

/-- `abs(∏[-a(n-1)])-A118264(n)` -/
def P7884823359163211598.Spec : Prop :=
  ∀ n, P7884823359163211598.a n = A257970 (n + 1)

end A257970

/-! ## A257970.P14597727498209735531

`∑[2*A118264(n)]-A118264(n)`
-/

namespace A257970.P14597727498209735531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A118264 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A118264 n

end

end A257970.P14597727498209735531

namespace A257970

/-- `∑[2*A118264(n)]-A118264(n)` -/
def P14597727498209735531.Spec : Prop :=
  ∀ n, P14597727498209735531.a n = A257970 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14597727498209735531.correct : P14597727498209735531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257970] [A257970.P14597727498209735531.f1, A257970.P14597727498209735531.a, A257970.P17846954330185068187.a] [A118264, A118264.P4927977373648560449.a]

end A257970

/-! ## A257970.P17549306099067737578

`ceil(A036546(n)/27)`
-/

namespace A257970.P17549306099067737578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A036546 n : ℚ) / 27⌉

end

end A257970.P17549306099067737578

namespace A257970

/-- `ceil(A036546(n)/27)` -/
def P17549306099067737578.Spec : Prop :=
  ∀ n, P17549306099067737578.a n = A257970 (n + 1)

end A257970

/-! ## A257970.P2765735207770019770

`ceil(A036547(n)/54)`
-/

namespace A257970.P2765735207770019770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A036547 n : ℚ) / 54⌉

end

end A257970.P2765735207770019770

namespace A257970

/-- `ceil(A036547(n)/54)` -/
def P2765735207770019770.Spec : Prop :=
  ∀ n, P2765735207770019770.a n = A257970 (n + 1)

end A257970

/-!
# A257971: First differences of A006921.

The programs for A257971, the canonical program `A257971.P6494718642675388464` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257971 has offset 0).

The definition of A257971 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 663 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257971.P6494718642675388464

`Δ[xor((2-n%2)*a(n-1), a(n-2))]` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257971

/-- `Δ[xor((2-n%2)*a(n-1), a(n-2))]` -/
def P6494718642675388464.Spec : Prop :=
  ∀ n, P6494718642675388464.a n = A257971 n

theorem P6494718642675388464.correct : P6494718642675388464.Spec := by
  intro n
  simp only [A257971]

end A257971

/-! ## A257971.P5907366388691902213

`Δ[A006921(n)]`
-/

namespace A257971.P5907366388691902213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006921 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257971.P5907366388691902213

namespace A257971

/-- `Δ[A006921(n)]` -/
def P5907366388691902213.Spec : Prop :=
  ∀ n, P5907366388691902213.a n = A257971 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P5907366388691902213.correct : P5907366388691902213.Spec := by
  sequence_tactic Tactics.offset_window_closers [A257971] [A257971.P5907366388691902213.f1, A257971.P5907366388691902213.a, A257971.P6494718642675388464.f1, A257971.P6494718642675388464.a] []

end A257971

/-! ## A257971.P9641712268616182704

`A006921(1+n)-A006921(n)`
-/

namespace A257971.P9641712268616182704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006921 (1 + n) - A006921 n

end

end A257971.P9641712268616182704

namespace A257971

/-- `A006921(1+n)-A006921(n)` -/
def P9641712268616182704.Spec : Prop :=
  ∀ n, P9641712268616182704.a n = A257971 n

/-- Found by the tactic `unfold_references`. -/
theorem P9641712268616182704.correct : P9641712268616182704.Spec := by
  intro n
  simp only [A257971, Nat.add_sub_cancel, A257971.P9641712268616182704.a, A257971.P6494718642675388464.f1, A257971.P6494718642675388464.a, A006921, A006921.P6812524187001863654.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257971

/-! ## A257971.P8632756875443445938

`Δ[A068915(A168081(n+1))]`
-/

namespace A257971.P8632756875443445938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068915 (A168081 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257971.P8632756875443445938

namespace A257971

/-- `Δ[A068915(A168081(n+1))]` -/
def P8632756875443445938.Spec : Prop :=
  ∀ n, P8632756875443445938.a n = A257971 n

end A257971

/-! ## A257971.P3450309653336233358

`Δ[A068915(A260022(n)-A168081(n))]`
-/

namespace A257971.P3450309653336233358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068915 (A260022 n - A168081 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257971.P3450309653336233358

namespace A257971

/-- `Δ[A068915(A260022(n)-A168081(n))]` -/
def P3450309653336233358.Spec : Prop :=
  ∀ n, P3450309653336233358.a n = A257971 n

end A257971

/-!
# A257974: Prime numbers that are not the sum of one or more consecutive triangular numbers.

The programs for A257974, the canonical program `A257974.P1745324832430553394` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257974 has offset 1).

The definition of A257974 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1320 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257974.P1745324832430553394

`p?[A050941(n+1)]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A257974

/-- `p?[A050941(n+1)]` -/
def P1745324832430553394.Spec : Prop :=
  ∀ n, P1745324832430553394.a n = A257974 (n + 1)

theorem P1745324832430553394.correct : P1745324832430553394.Spec := by
  intro n
  simp only [A257974, Nat.add_sub_cancel]

end A257974

/-! ## A257974.P16705822065564538868

`filter[A050941(1+n), A010051(#)]`
-/

namespace A257974.P16705822065564538868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A257974.P16705822065564538868

namespace A257974

/-- `filter[A050941(1+n), A010051(#)]` -/
def P16705822065564538868.Spec : Prop :=
  ∀ n, P16705822065564538868.a n = A257974 (n + 1)

end A257974

/-! ## A257974.P17878231601593625119

`filter[A050941(1+n), A302777(#)]`
-/

namespace A257974.P17878231601593625119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A302777 (f1 j).toNat = 1) n)

end

end A257974.P17878231601593625119

namespace A257974

/-- `filter[A050941(1+n), A302777(#)]` -/
def P17878231601593625119.Spec : Prop :=
  ∀ n, P17878231601593625119.a n = A257974 (n + 1)

end A257974

/-! ## A257974.P2196310581004045837

`filter[A050941(n+1), A323153(#)]`
-/

namespace A257974.P2196310581004045837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A257974.P2196310581004045837

namespace A257974

/-- `filter[A050941(n+1), A323153(#)]` -/
def P2196310581004045837.Spec : Prop :=
  ∀ n, P2196310581004045837.a n = A257974 (n + 1)

end A257974

/-! ## A257974.P13477303008182023108

`filter[A050941(n+1), A355937(#)]`
-/

namespace A257974.P13477303008182023108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355937 (f1 j).toNat = 1) n)

end

end A257974.P13477303008182023108

namespace A257974

/-- `filter[A050941(n+1), A355937(#)]` -/
def P13477303008182023108.Spec : Prop :=
  ∀ n, P13477303008182023108.a n = A257974 (n + 1)

end A257974

/-! ## A257974.P13362972754018769435

`∩[A000040(n+1), A050941(n+1)]`
-/

namespace A257974.P13362972754018769435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257974.P13362972754018769435

namespace A257974

/-- `∩[A000040(n+1), A050941(n+1)]` -/
def P13362972754018769435.Spec : Prop :=
  ∀ n, (P13362972754018769435.a n : ℤ) = A257974 (n + 1)

end A257974

/-! ## A257974.P3301088468131124524

`∩[A000430(n+1), A050941(n+1)]`
-/

namespace A257974.P3301088468131124524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257974.P3301088468131124524

namespace A257974

/-- `∩[A000430(n+1), A050941(n+1)]` -/
def P3301088468131124524.Spec : Prop :=
  ∀ n, (P3301088468131124524.a n : ℤ) = A257974 (n + 1)

end A257974

/-! ## A257974.P1180744460693963995

`∩[A008578(n+1), A050941(n+1)]`
-/

namespace A257974.P1180744460693963995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257974.P1180744460693963995

namespace A257974

/-- `∩[A008578(n+1), A050941(n+1)]` -/
def P1180744460693963995.Spec : Prop :=
  ∀ n, (P1180744460693963995.a n : ℤ) = A257974 (n + 1)

end A257974

/-! ## A257974.P2790581113144008515

`∩[A009087(n+1), A050941(n+1)]`
-/

namespace A257974.P2790581113144008515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257974.P2790581113144008515

namespace A257974

/-- `∩[A009087(n+1), A050941(n+1)]` -/
def P2790581113144008515.Spec : Prop :=
  ∀ n, (P2790581113144008515.a n : ℤ) = A257974 (n + 1)

end A257974

/-! ## A257974.P4131662205538715525

`∩[A033946(n+1), A050941(n+1)]`
-/

namespace A257974.P4131662205538715525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257974.P4131662205538715525

namespace A257974

/-- `∩[A033946(n+1), A050941(n+1)]` -/
def P4131662205538715525.Spec : Prop :=
  ∀ n, (P4131662205538715525.a n : ℤ) = A257974 (n + 1)

end A257974

/-! ## A257974.P15145531877515202534

`∩[A045344(n+1), A050941(n+1)]`
-/

namespace A257974.P15145531877515202534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257974.P15145531877515202534

namespace A257974

/-- `∩[A045344(n+1), A050941(n+1)]` -/
def P15145531877515202534.Spec : Prop :=
  ∀ n, (P15145531877515202534.a n : ℤ) = A257974 (n + 1)

end A257974

/-! ## A257974.P5715975225125632955

`∩[A046022(n+1), A050941(n+1)]`
-/

namespace A257974.P5715975225125632955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257974.P5715975225125632955

namespace A257974

/-- `∩[A046022(n+1), A050941(n+1)]` -/
def P5715975225125632955.Spec : Prop :=
  ∀ n, (P5715975225125632955.a n : ℤ) = A257974 (n + 1)

end A257974

/-! ## A257974.P7557888804622807490

`∩[A050376(n+1), A050941(n+1)]`
-/

namespace A257974.P7557888804622807490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050376 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257974.P7557888804622807490

namespace A257974

/-- `∩[A050376(n+1), A050941(n+1)]` -/
def P7557888804622807490.Spec : Prop :=
  ∀ n, (P7557888804622807490.a n : ℤ) = A257974 (n + 1)

end A257974

/-! ## A257974.P7817082528271093370

`∩[A050941(n+1), A053813(n+1)]`
-/

namespace A257974.P7817082528271093370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257974.P7817082528271093370

namespace A257974

/-- `∩[A050941(n+1), A053813(n+1)]` -/
def P7817082528271093370.Spec : Prop :=
  ∀ n, (P7817082528271093370.a n : ℤ) = A257974 (n + 1)

end A257974

/-! ## A257974.P15581552024922371037

`∩[A050941(n+1), A062972(n+1)]`
-/

namespace A257974.P15581552024922371037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062972 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257974.P15581552024922371037

namespace A257974

/-- `∩[A050941(n+1), A062972(n+1)]` -/
def P15581552024922371037.Spec : Prop :=
  ∀ n, (P15581552024922371037.a n : ℤ) = A257974 (n + 1)

end A257974

/-! ## A257974.P2680360023617255677

`∩[A050941(n+1), A066050(n+1)]`
-/

namespace A257974.P2680360023617255677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257974.P2680360023617255677

namespace A257974

/-- `∩[A050941(n+1), A066050(n+1)]` -/
def P2680360023617255677.Spec : Prop :=
  ∀ n, (P2680360023617255677.a n : ℤ) = A257974 (n + 1)

end A257974

/-! ## A257974.P12215194158458701382

`∩[A050941(n+1), A067126(n+1)]`
-/

namespace A257974.P12215194158458701382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257974.P12215194158458701382

namespace A257974

/-- `∩[A050941(n+1), A067126(n+1)]` -/
def P12215194158458701382.Spec : Prop :=
  ∀ n, (P12215194158458701382.a n : ℤ) = A257974 (n + 1)

end A257974

/-! ## A257974.P16334831869059848599

`∩[A050941(n+1), A084400(n+1)]`
-/

namespace A257974.P16334831869059848599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084400 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257974.P16334831869059848599

namespace A257974

/-- `∩[A050941(n+1), A084400(n+1)]` -/
def P16334831869059848599.Spec : Prop :=
  ∀ n, (P16334831869059848599.a n : ℤ) = A257974 (n + 1)

end A257974

/-! ## A257974.P17555963438129834926

`∩[A050941(n+1), A089237(n+1)]`
-/

namespace A257974.P17555963438129834926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089237 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257974.P17555963438129834926

namespace A257974

/-- `∩[A050941(n+1), A089237(n+1)]` -/
def P17555963438129834926.Spec : Prop :=
  ∀ n, (P17555963438129834926.a n : ℤ) = A257974 (n + 1)

end A257974

/-! ## A257974.P15498955025185831595

`∩[A050941(n+1), A116974(n+1)]`
-/

namespace A257974.P15498955025185831595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050941 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257974.P15498955025185831595

namespace A257974

/-- `∩[A050941(n+1), A116974(n+1)]` -/
def P15498955025185831595.Spec : Prop :=
  ∀ n, (P15498955025185831595.a n : ℤ) = A257974 (n + 1)

end A257974

/-!
# A257977: Largest k such that there are at least k numbers b_i, 1 <= b_i <= n, each having gcd(b_i,n) >= k.

The programs for A257977, there is no canonical definition to state claims against.
-/

/-! ## A257977.P7337189163019981729

`A058318(∑{d}[A095118(n+1), #])`
-/

namespace A257977.P7337189163019981729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095118 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058318 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A257977.P7337189163019981729

/-! ## A257977.P15528183647645748281

`A210568(∑{d}[A095118(n+1), #])-1`
-/

namespace A257977.P15528183647645748281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095118 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210568 (∑ d ∈ Nat.divisors (f1 n).natAbs, d) - 1

end

end A257977.P15528183647645748281

/-! ## A257977.P4485641545134529418

`A070966(A058013(3*n+1)*A070966(n+1))`
-/

namespace A257977.P4485641545134529418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070966 (A058013 (3 * n + 1) * A070966 (n + 1)).toNat

end

end A257977.P4485641545134529418

/-!
# A257979: Smallest prime p for which exactly n primes k with k < p exist such that F_p-(p/k) == 0 (mod p), where F_i = A000045(i) and (a/b) denotes the Legendre symbol, or 0 if no such p exists.

The programs for A257979, there is no canonical definition to state claims against.
-/

/-! ## A257979.P5804966362545649153

`A221858(A210875(n+2)+n)`
-/

namespace A257979.P5804966362545649153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221858 (A210875 (n + 2) + (n : ℤ)).toNat

end

end A257979.P5804966362545649153

/-! ## A257979.P14577183880737555224

`A000040(A386482(n+1)+A002372(n+1))`
-/

namespace A257979.P14577183880737555224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A386482 (n + 1) + A002372 (n + 1)).toNat

end

end A257979.P14577183880737555224

/-!
# A257981: Sequence (a(n)) generated by Rule 3 (in Comments) with a(1) = 1 and d(1) = 1.

The programs for A257981, there is no canonical definition to state claims against.
-/

/-! ## A257981.P5810779954473110144

`∑[A257982(1+n)]`
-/

namespace A257981.P5810779954473110144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257982 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257981.P5810779954473110144

/-! ## A257981.P13897918527749712818

`A257986(1+n)-1`
-/

namespace A257981.P13897918527749712818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257986 (1 + n) - 1

end

end A257981.P13897918527749712818

/-! ## A257981.P12308522985976739725

`A257982(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A257981.P12308522985976739725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A257982 (n + 1) + a (n - 1)

end

end A257981.P12308522985976739725

/-! ## A257981.P7348096870883529244

`A023443(A257986(n+1))`
-/

namespace A257981.P7348096870883529244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A257986 (n + 1)).toNat

end

end A257981.P7348096870883529244

/-! ## A257981.P1175681744828446649

`A023444(A257986(n+1)+1)`
-/

namespace A257981.P1175681744828446649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A257986 (n + 1) + 1).toNat

end

end A257981.P1175681744828446649

/-! ## A257981.P17781289999060930070

`A257943(C(A257986(n+1), 2))`
-/

namespace A257981.P17781289999060930070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257943 (Nat.choose (A257986 (n + 1)).toNat 2)

end

end A257981.P17781289999060930070

/-!
# A257982: Sequence (d(n)) generated by Rule 3 (in Comments) with a(1) = 1 and d(1) = 1.

The programs for A257982, there is no canonical definition to state claims against.
-/

/-! ## A257982.P17628988347510866679

`Δ[A257981(A028310(n))%(n+1)²]`
-/

namespace A257982.P17628988347510866679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257981 (A028310 n).toNat) ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257982.P17628988347510866679

/-! ## A257982.P8570700934172217742

`A000007(n)+Δ[A257981(A028310(n))]`
-/

namespace A257982.P8570700934172217742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257981 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A257982.P8570700934172217742

/-! ## A257982.P10394650441545917739

`Δ[A257981(A028310(n))+A040000(n)]`
-/

namespace A257982.P10394650441545917739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257981 (A028310 n).toNat + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257982.P10394650441545917739

/-! ## A257982.P7071762551504048040

`Δ[A257981(A028310(n))+A040001(2*n)]`
-/

namespace A257982.P7071762551504048040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257981 (A028310 n).toNat + A040001 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257982.P7071762551504048040

/-! ## A257982.P7306877466058839180

`A257981(n+1)+A000007(n)-A257981(A028310(n))`
-/

namespace A257982.P7306877466058839180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257981 (n + 1) + (A000007 n - A257981 (A028310 n).toNat)

end

end A257982.P7306877466058839180

/-! ## A257982.P2406307531779056701

`A257981(n+1)+A057428(n)*A257981(A028310(n))`
-/

namespace A257982.P2406307531779056701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257981 (n + 1) + A057428 n * A257981 (A028310 n).toNat

end

end A257982.P2406307531779056701

/-! ## A257982.P914656319870201824

`A054977(n)*A257981(n+1)-A257981(A028310(n))`
-/

namespace A257982.P914656319870201824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n * A257981 (n + 1) - A257981 (A028310 n).toNat

end

end A257982.P914656319870201824

/-! ## A257982.P6703579416046596063

`A257981(n+1)-A057427(n)*A257981(A028310(n))`
-/

namespace A257982.P6703579416046596063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257981 (n + 1) - A057427 n * A257981 (A028310 n).toNat

end

end A257982.P6703579416046596063

/-! ## A257982.P17237650614266631302

`Δ[A257981(A028310(n))+A057427(n)]`
-/

namespace A257982.P17237650614266631302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257981 (A028310 n).toNat + A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257982.P17237650614266631302

/-! ## A257982.P5054900810284010611

`Δ[A257981(A028310(n))-A054977(n)]`
-/

namespace A257982.P5054900810284010611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257981 (A028310 n).toNat - A054977 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257982.P5054900810284010611

/-! ## A257982.P11048105900798004806

`Δ[A257981(A028310(n))-A057428(n)]`
-/

namespace A257982.P11048105900798004806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257981 (A028310 n).toNat - A057428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257982.P11048105900798004806

/-!
# A257983: Sequence (a(n)) generated by Rule 3 (in Comments) with a(1) = 1 and d(1) = 2.

The programs for A257983, there is no canonical definition to state claims against.
-/

/-! ## A257983.P15086282997915947284

`A257908(1+n)+1`
-/

namespace A257983.P15086282997915947284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257908 (1 + n) + 1

end

end A257983.P15086282997915947284

/-! ## A257983.P14885956692652502868

`A257987(1+n)-1`
-/

namespace A257983.P14885956692652502868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257987 (1 + n) - 1

end

end A257983.P14885956692652502868

/-! ## A257983.P11158864018456915555

`∑[A257909(1+n)]-1`
-/

namespace A257983.P11158864018456915555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257909 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A257983.P11158864018456915555

/-! ## A257983.P1320785860391075310

`A257909(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A257983.P1320785860391075310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A257909 (n + 1) + a (n - 1)

end

end A257983.P1320785860391075310

/-! ## A257983.P5347029445052857670

`∑[A257909(round(sqrt(n²+1))+1)]`
-/

namespace A257983.P5347029445052857670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257909 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ)) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257983.P5347029445052857670

/-! ## A257983.P18036907859280290939

`abs(∑[A257909(1-(n-2*n))])-1`
-/

namespace A257983.P18036907859280290939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257909 (1 - ((n : ℤ) - (2 * n : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j| - 1

end

end A257983.P18036907859280290939

/-! ## A257983.P16907287160362450722

`A023443(A257987(n+1))`
-/

namespace A257983.P16907287160362450722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A257987 (n + 1)).toNat

end

end A257983.P16907287160362450722

/-! ## A257983.P15419822219226353713

`A023444(A257987(n+1)+1)`
-/

namespace A257983.P15419822219226353713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A257987 (n + 1) + 1).toNat

end

end A257983.P15419822219226353713

/-!
# A257984: Nonhomogeneous Beatty sequence: ceiling((n - 1/2)*Pi).

The programs for A257984, the canonical program `A257984.P11345395512467925832` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257984 has offset 1).

The definition of A257984 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil((n+1-1/2)*π)` (program `A257984.P302422403587753729`, by `A257984.P302422403587753729.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A257984.P11345395512467925832

`ceil((n+1/2)*π)`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257984

/-- `ceil((n+1/2)*π)` -/
def P11345395512467925832.Spec : Prop :=
  ∀ n, P11345395512467925832.a n = A257984 (n + 1)

theorem P11345395512467925832.correct : P11345395512467925832.Spec := by
  intro n
  simp only [A257984, Nat.add_sub_cancel]

end A257984

/-! ## A257984.P302422403587753729

`ceil((n+1-1/2)*π)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A257984.P302422403587753729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n + 1 : ℚ) - (1 : ℚ) / 2 : ℝ) * Real.pi⌉

end

end A257984.P302422403587753729

namespace A257984

/-- `ceil((n+1-1/2)*π)` -/
def P302422403587753729.Spec : Prop :=
  ∀ n, P302422403587753729.a n = A257984 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P302422403587753729.correct : P302422403587753729.Spec := by
  intro n
  simp only [A257984, Nat.add_sub_cancel, A257984.P302422403587753729.a, A257984.P11345395512467925832.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A257984

/-! ## A257984.P13345780166661759143

`lt[tan(n), tan(12)]`
-/

namespace A257984.P13345780166661759143
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.tan (n : ℝ)

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.tan (12 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A257984.P13345780166661759143

namespace A257984

/-- `lt[tan(n), tan(12)]` -/
def P13345780166661759143.Spec : Prop :=
  ∀ n, (P13345780166661759143.a n : ℤ) = A257984 (n + 1)

end A257984

/-! ## A257984.P1057492943004777985

`fp[round(n/π)]`
-/

namespace A257984.P1057492943004777985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℝ) / Real.pi)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A257984.P1057492943004777985

namespace A257984

/-- `fp[round(n/π)]` -/
def P1057492943004777985.Spec : Prop :=
  ∀ n, (P1057492943004777985.a n : ℤ) = A257984 (n + 1)

end A257984

/-! ## A257984.P5881987137019903435

`∑[runs[ceil(cos(n))]]`
-/

namespace A257984.P5881987137019903435
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cos (n : ℝ)⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257984.P5881987137019903435

namespace A257984

/-- `∑[runs[ceil(cos(n))]]` -/
def P5881987137019903435.Spec : Prop :=
  ∀ n, (P5881987137019903435.a n : ℤ) = A257984 (n + 1)

end A257984

/-! ## A257984.P17454350936609840824

`∑[runs[round(n/π)]]`
-/

namespace A257984.P17454350936609840824
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℝ) / Real.pi)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257984.P17454350936609840824

namespace A257984

/-- `∑[runs[round(n/π)]]` -/
def P17454350936609840824.Spec : Prop :=
  ∀ n, (P17454350936609840824.a n : ℤ) = A257984 (n + 1)

end A257984

/-! ## A257984.P12140223230695146247

`comp[n-floor(sin(2*n))]`
-/

namespace A257984.P12140223230695146247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ⌊Real.sin (2 * n : ℝ)⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A257984.P12140223230695146247

namespace A257984

/-- `comp[n-floor(sin(2*n))]` -/
def P12140223230695146247.Spec : Prop :=
  ∀ n, (P12140223230695146247.a n : ℤ) = A257984 (n + 1)

end A257984

/-! ## A257984.P8995382674532043240

`comp[ceil(n-sin(2*n))]`
-/

namespace A257984.P8995382674532043240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) - Real.sin (2 * n : ℝ)⌉

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A257984.P8995382674532043240

namespace A257984

/-- `comp[ceil(n-sin(2*n))]` -/
def P8995382674532043240.Spec : Prop :=
  ∀ n, (P8995382674532043240.a n : ℤ) = A257984 (n + 1)

end A257984

/-! ## A257984.P13605375723225158733

`comp[floor(sin(2*n))²+n]`
-/

namespace A257984.P13605375723225158733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sin (2 * n : ℝ)⌋ ^ 2 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A257984.P13605375723225158733

namespace A257984

/-- `comp[floor(sin(2*n))²+n]` -/
def P13605375723225158733.Spec : Prop :=
  ∀ n, (P13605375723225158733.a n : ℤ) = A257984 (n + 1)

end A257984

/-! ## A257984.P13584150261361097714

`floor((4*n+2)*atan(1))+1`
-/

namespace A257984.P13584150261361097714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(4 * n + 2 : ℝ) * Real.arctan (1 : ℝ)⌋ + 1

end

end A257984.P13584150261361097714

namespace A257984

/-- `floor((4*n+2)*atan(1))+1` -/
def P13584150261361097714.Spec : Prop :=
  ∀ n, P13584150261361097714.a n = A257984 (n + 1)

end A257984

/-! ## A257984.P5700950829685817821

`A062389(n+1)+1`
-/

namespace A257984.P5700950829685817821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062389 (n + 1) + 1

end

end A257984.P5700950829685817821

namespace A257984

/-- `A062389(n+1)+1` -/
def P5700950829685817821.Spec : Prop :=
  ∀ n, P5700950829685817821.a n = A257984 (n + 1)

end A257984

/-! ## A257984.P4548330253320891376

`A246388(n)-A327139(n+1)`
-/

namespace A257984.P4548330253320891376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246388 n - A327139 (n + 1)

end

end A257984.P4548330253320891376

namespace A257984

/-- `A246388(n)-A327139(n+1)` -/
def P4548330253320891376.Spec : Prop :=
  ∀ n, P4548330253320891376.a n = A257984 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4548330253320891376.correct : P4548330253320891376.Spec := by
  intro n
  simp only [A257984, Nat.add_sub_cancel, A257984.P4548330253320891376.a, A257984.P11345395512467925832.a, A246388, A246388.P8549268326510551473.f1, A246388.P8549268326510551473.a, A327139, A327139.P10035799158716083822.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257984

/-! ## A257984.P2439484247750432779

`∪[A246393(n), A246394(n)]+1`
-/

namespace A257984.P2439484247750432779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246393 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246394 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A257984.P2439484247750432779

namespace A257984

/-- `∪[A246393(n), A246394(n)]+1` -/
def P2439484247750432779.Spec : Prop :=
  ∀ n, (P2439484247750432779.a n : ℤ) = A257984 (n + 1)

end A257984

/-! ## A257984.P16836584371112051608

`A140758(Δ[n²])+1`
-/

namespace A257984.P16836584371112051608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140758 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A257984.P16836584371112051608

namespace A257984

/-- `A140758(Δ[n²])+1` -/
def P16836584371112051608.Spec : Prop :=
  ∀ n, P16836584371112051608.a n = A257984 (n + 1)

end A257984

/-! ## A257984.P3634841288860085472

`(A132222(2*n+1)+1)/2`
-/

namespace A257984.P3634841288860085472
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132222 (2 * n + 1) + 1 : ℚ) / 2

end

end A257984.P3634841288860085472

namespace A257984

/-- `(A132222(2*n+1)+1)/2` -/
def P3634841288860085472.Spec : Prop :=
  ∀ n, P3634841288860085472.a n = (A257984 (n + 1) : ℚ)

end A257984

/-! ## A257984.P3139400283299631797

`∩[A026316(n+1), A140758(n)]+1`
-/

namespace A257984.P3139400283299631797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026316 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140758 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A257984.P3139400283299631797

namespace A257984

/-- `∩[A026316(n+1), A140758(n)]+1` -/
def P3139400283299631797.Spec : Prop :=
  ∀ n, (P3139400283299631797.a n : ℤ) = A257984 (n + 1)

end A257984

/-! ## A257984.P5362248093930611787

`∩[A327422(n+1), A140758(n)]+1`
-/

namespace A257984.P5362248093930611787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327422 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140758 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A257984.P5362248093930611787

namespace A257984

/-- `∩[A327422(n+1), A140758(n)]+1` -/
def P5362248093930611787.Spec : Prop :=
  ∀ n, (P5362248093930611787.a n : ℤ) = A257984 (n + 1)

end A257984

/-! ## A257984.P13982694919487724933

`A132222(2*n+1)-A140758(2*n+1)`
-/

namespace A257984.P13982694919487724933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132222 (2 * n + 1) - A140758 (2 * n + 1)

end

end A257984.P13982694919487724933

namespace A257984

/-- `A132222(2*n+1)-A140758(2*n+1)` -/
def P13982694919487724933.Spec : Prop :=
  ∀ n, P13982694919487724933.a n = A257984 (n + 1)

end A257984

/-! ## A257984.P12009342515081269699

`∩[A054386(n+1), A140758(n)]+1`
-/

namespace A257984.P12009342515081269699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054386 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140758 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A257984.P12009342515081269699

namespace A257984

/-- `∩[A054386(n+1), A140758(n)]+1` -/
def P12009342515081269699.Spec : Prop :=
  ∀ n, (P12009342515081269699.a n : ℤ) = A257984 (n + 1)

end A257984

/-! ## A257984.P10824196242997658326

`lt[ratio[cos(n-1)], 0]`
-/

namespace A257984.P10824196242997658326
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos ((n : ℤ) - 1 : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) / f2 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℝ)) n

end

end A257984.P10824196242997658326

namespace A257984

/-- `lt[ratio[cos(n-1)], 0]` -/
def P10824196242997658326.Spec : Prop :=
  ∀ n, (P10824196242997658326.a n : ℤ) = A257984 (n + 1)

end A257984

/-!
# A257985: Sequence (a(n)) generated by Rule 3 (in Comments) with a(1) = 2 and d(1) = 0.

The programs for A257985, there is no canonical definition to state claims against.
-/

/-! ## A257985.P8171063533475229453

`A258046(1+n)+1`
-/

namespace A257985.P8171063533475229453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258046 (1 + n) + 1

end

end A257985.P8171063533475229453

/-! ## A257985.P12333041879277557011

`A257905(1+n)+2`
-/

namespace A257985.P12333041879277557011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257905 (1 + n) + 2

end

end A257985.P12333041879277557011

/-! ## A257985.P6476218273992308819

`∑[A258047(1+n)]+2`
-/

namespace A257985.P6476218273992308819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258047 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A257985.P6476218273992308819

/-! ## A257985.P4413029399715000063

`A258047(n+1)+a(n-1)` with `a(0)=2`
-/

namespace A257985.P4413029399715000063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A258047 (n + 1) + a (n - 1)

end

end A257985.P4413029399715000063

/-! ## A257985.P12484639796995866926

`A020725(A258046(n+1))`
-/

namespace A257985.P12484639796995866926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A258046 (n + 1)).toNat

end

end A257985.P12484639796995866926

/-! ## A257985.P1305896264092331692

`1-Δ[a(n-1)-A258046(A065033(2*n))]` with `a(0)=2`
-/

namespace A257985.P1305896264092331692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) - A258046 (A065033 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A257985.P1305896264092331692

/-! ## A257985.P11443136532581545306

`A258046(A256283(A258046(A258046(A256283(n)))))`
-/

namespace A257985.P11443136532581545306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258046 (A256283 (A258046 (A258046 (A256283 n).toNat).toNat).toNat).toNat

end

end A257985.P11443136532581545306

/-! ## A257985.P16790260574832300047

`fo[A256283(n)-1]+2`
-/

namespace A257985.P16790260574832300047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256283 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A257985.P16790260574832300047

/-!
# A257986: Sequence (a(n)) generated by Rule 3 (in Comments) with a(1) = 2 and d(1) = 1.

The programs for A257986, there is no canonical definition to state claims against.
-/

/-! ## A257986.P1136809840078179425

`A257981(1+n)+1`
-/

namespace A257986.P1136809840078179425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257981 (1 + n) + 1

end

end A257986.P1136809840078179425

/-! ## A257986.P957095618235436981

`1+∑[A257982(n+1)]`
-/

namespace A257986.P957095618235436981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257982 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257986.P957095618235436981

/-! ## A257986.P16515014307386251035

`∑[A257982(A028310(n)+1)]`
-/

namespace A257986.P16515014307386251035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257982 (A028310 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257986.P16515014307386251035

/-! ## A257986.P8420744210366502611

`A257982(n+1)+a(A023443(n))` with `a(0)=2`
-/

namespace A257986.P8420744210366502611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A257982 (n + 1) + a (A023443 n).toNat

end

end A257986.P8420744210366502611

/-! ## A257986.P4472677529934196938

`∑[A257982(A254667(n+1))]`
-/

namespace A257986.P4472677529934196938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257982 (A254667 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257986.P4472677529934196938

/-! ## A257986.P3695122002425293053

`A020725(A257981(n+1))`
-/

namespace A257986.P3695122002425293053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A257981 (n + 1)).toNat

end

end A257986.P3695122002425293053

/-! ## A257986.P1327968388471485099

`∑[A257982(A233583(n+2))]`
-/

namespace A257986.P1327968388471485099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257982 (A233583 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257986.P1327968388471485099

/-!
# A257987: Sequence (a(n)) generated by Rule 3 (in Comments) with a(1) = 2 and d(1) = 2.

The programs for A257987, there is no canonical definition to state claims against.
-/

/-! ## A257987.P10053546168812492833

`∑[A257909(1+n)]`
-/

namespace A257987.P10053546168812492833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257909 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257987.P10053546168812492833

/-! ## A257987.P9610824592886656144

`A257983(1+n)+1`
-/

namespace A257987.P9610824592886656144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257983 (1 + n) + 1

end

end A257987.P9610824592886656144

/-! ## A257987.P9694164701416217313

`A257908(1+n)+2`
-/

namespace A257987.P9694164701416217313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257908 (1 + n) + 2

end

end A257987.P9694164701416217313

/-! ## A257987.P677267638446389742

`A257909(n+1)+a(n-1)` with `a(0)=2`
-/

namespace A257987.P677267638446389742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A257909 (n + 1) + a (n - 1)

end

end A257987.P677267638446389742

/-! ## A257987.P4950656656399379408

`A020725(A257983(n+1))`
-/

namespace A257987.P4950656656399379408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A257983 (n + 1)).toNat

end

end A257987.P4950656656399379408

/-!
# A257988: Number of parts that are larger than the number of 1's in the partition having Heinz number n.

The programs for A257988, the canonical program `A257988.P13257456134514670777` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257988 has offset 1).

The definition of A257988 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 250 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257988.P6673535852907935476

`val(A181811(n+1), A337376(A160467(n+1)))`
-/

namespace A257988.P6673535852907935476
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A181811 (n + 1)).toNat (A337376 (A160467 (n + 1)).toNat).toNat

end

end A257988.P6673535852907935476

namespace A257988

/-- `val(A181811(n+1), A337376(A160467(n+1)))` -/
def P6673535852907935476.Spec : Prop :=
  ∀ n, (P6673535852907935476.a n : ℤ) = A257988 (n + 1)

end A257988

/-! ## A257988.P13257456134514670777

`val(A108951(n+1), A000040(val(n+1, 2)+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A257988

/-- `val(A108951(n+1), A000040(val(n+1, 2)+1))` -/
def P13257456134514670777.Spec : Prop :=
  ∀ n, (P13257456134514670777.a n : ℤ) = A257988 (n + 1)

theorem P13257456134514670777.correct : P13257456134514670777.Spec := by
  intro n
  simp only [A257988, Nat.add_sub_cancel]

end A257988

/-! ## A257988.P2493843221657898502

`val(A108951(n+1), A002110(val(n+1, 2)+1))`
-/

namespace A257988.P2493843221657898502
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A108951 (n + 1)).toNat (A002110 (SequenceMachineLib.valuation (n + 1) 2 + 1)).toNat

end

end A257988.P2493843221657898502

namespace A257988

/-- `val(A108951(n+1), A002110(val(n+1, 2)+1))` -/
def P2493843221657898502.Spec : Prop :=
  ∀ n, (P2493843221657898502.a n : ℤ) = A257988 (n + 1)

end A257988

/-! ## A257988.P5852195255834496859

`val(A108951(n+1), A000040(A001511(n+1)))`
-/

namespace A257988.P5852195255834496859
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A108951 (n + 1)).toNat (A000040 (A001511 (n + 1)).toNat).toNat

end

end A257988.P5852195255834496859

namespace A257988

/-- `val(A108951(n+1), A000040(A001511(n+1)))` -/
def P5852195255834496859.Spec : Prop :=
  ∀ n, (P5852195255834496859.a n : ℤ) = A257988 (n + 1)

end A257988

/-! ## A257988.P2031224764813990693

`val(A108951(n+1), A019565(A038712(n+1)))`
-/

namespace A257988.P2031224764813990693
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A108951 (n + 1)).toNat (A019565 (A038712 (n + 1)).toNat).toNat

end

end A257988.P2031224764813990693

namespace A257988

/-- `val(A108951(n+1), A019565(A038712(n+1)))` -/
def P2031224764813990693.Spec : Prop :=
  ∀ n, (P2031224764813990693.a n : ℤ) = A257988 (n + 1)

end A257988

/-! ## A257988.P14160353280319345442

`val(A108951(n+1), A283477(A006519(n+1)))`
-/

namespace A257988.P14160353280319345442
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A108951 (n + 1)).toNat (A283477 (A006519 (n + 1)).toNat).toNat

end

end A257988.P14160353280319345442

namespace A257988

/-- `val(A108951(n+1), A283477(A006519(n+1)))` -/
def P14160353280319345442.Spec : Prop :=
  ∀ n, (P14160353280319345442.a n : ℤ) = A257988 (n + 1)

end A257988

/-! ## A257988.P3485492800036445690

`val(A108951(n+1), A020639(A005940(3*n+4)))`
-/

namespace A257988.P3485492800036445690
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A108951 (n + 1)).toNat (A020639 (A005940 (3 * n + 4)).toNat).toNat

end

end A257988.P3485492800036445690

namespace A257988

/-- `val(A108951(n+1), A020639(A005940(3*n+4)))` -/
def P3485492800036445690.Spec : Prop :=
  ∀ n, (P3485492800036445690.a n : ℤ) = A257988 (n + 1)

end A257988

/-!
# A257990: The side-length of the Durfee square of the partition having Heinz number n.

The programs for A257990, the canonical program `A257990.P207201933363288377` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257990 has offset 1).

The definition of A257990 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257990.P207201933363288377

`1+a(A325133(n+1)-1)` with `a(0)=0`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A257990

/-- `1+a(A325133(n+1)-1)` -/
def P207201933363288377.Spec : Prop :=
  ∀ n, (P207201933363288377.a n : ℤ) = A257990 (n + 1)

theorem P207201933363288377.correct : P207201933363288377.Spec := by
  intro n
  simp only [A257990, Nat.add_sub_cancel]

end A257990

/-! ## A257990.P16967006942515399710

`a(A023443(A325133(n+1)))+1` with `a(0)=0`
-/

namespace A257990.P16967006942515399710
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (A023443 (A325133 (n + 1)).toNat).toNat + 1

end

end A257990.P16967006942515399710

namespace A257990

/-- `a(A023443(A325133(n+1)))+1` -/
def P16967006942515399710.Spec : Prop :=
  ∀ n, (P16967006942515399710.a n : ℤ) = A257990 (n + 1)

end A257990

/-! ## A257990.P1918032848428005313

`A001221(A052126(A052126(2*3*(n+1))))`
-/

namespace A257990.P1918032848428005313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A052126 (A052126 (2 * (3 * (n + 1)))).toNat).toNat

end

end A257990.P1918032848428005313

namespace A257990

/-- `A001221(A052126(A052126(2*3*(n+1))))` -/
def P1918032848428005313.Spec : Prop :=
  ∀ n, P1918032848428005313.a n = A257990 (n + 1)

end A257990

/-! ## A257990.P13799522124040244433

`A347523(∑[n+1])+A214566(A325133(n+1))`
-/

namespace A257990.P13799522124040244433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347523 (∑ j ∈ Finset.range (n + 1), f1 j) + A214566 (A325133 (n + 1)).toNat

end

end A257990.P13799522124040244433

namespace A257990

/-- `A347523(∑[n+1])+A214566(A325133(n+1))` -/
def P13799522124040244433.Spec : Prop :=
  ∀ n, P13799522124040244433.a n = A257990 (n + 1)

end A257990

/-! ## A257990.P6959045575633244931

`A214566(A325133(n+1))+A001221(A137688(n))`
-/

namespace A257990.P6959045575633244931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214566 (A325133 (n + 1)).toNat + A001221 (A137688 n).toNat

end

end A257990.P6959045575633244931

namespace A257990

/-- `A214566(A325133(n+1))+A001221(A137688(n))` -/
def P6959045575633244931.Spec : Prop :=
  ∀ n, P6959045575633244931.a n = A257990 (n + 1)

end A257990

/-! ## A257990.P15113875962148857584

`A020639(A325133(n+1)!)%(n+1)`
-/

namespace A257990.P15113875962148857584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020639 (Nat.factorial (A325133 (n + 1)).toNat)) (n + 1 : ℤ)

end

end A257990.P15113875962148857584

namespace A257990

/-- `A020639(A325133(n+1)!)%(n+1)` -/
def P15113875962148857584.Spec : Prop :=
  ∀ n, P15113875962148857584.a n = A257990 (n + 1)

end A257990

/-! ## A257990.P12385993441389344635

`A020639(A325133(n+1)!)-A000007(n)`
-/

namespace A257990.P12385993441389344635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Nat.factorial (A325133 (n + 1)).toNat) - A000007 n

end

end A257990.P12385993441389344635

namespace A257990

/-- `A020639(A325133(n+1)!)-A000007(n)` -/
def P12385993441389344635.Spec : Prop :=
  ∀ n, P12385993441389344635.a n = A257990 (n + 1)

end A257990

/-! ## A257990.P3908829051485409705

`A214566(A087039(2*(n+1))²)`
-/

namespace A257990.P3908829051485409705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214566 (A087039 (2 * (n + 1)) ^ 2).toNat

end

end A257990.P3908829051485409705

namespace A257990

/-- `A214566(A087039(2*(n+1))²)` -/
def P3908829051485409705.Spec : Prop :=
  ∀ n, P3908829051485409705.a n = A257990 (n + 1)

end A257990

/-! ## A257990.P1923944569022796496

`A324884(A087039(A051755(n+2))!)`
-/

namespace A257990.P1923944569022796496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324884 (Nat.factorial (A087039 (A051755 (n + 2)).toNat).toNat)

end

end A257990.P1923944569022796496

namespace A257990

/-- `A324884(A087039(A051755(n+2))!)` -/
def P1923944569022796496.Spec : Prop :=
  ∀ n, P1923944569022796496.a n = A257990 (n + 1)

end A257990

/-! ## A257990.P193641033491302151

`A001221(A087039(n+1)*A319862(n))`
-/

namespace A257990.P193641033491302151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A087039 (n + 1) * A319862 n).toNat

end

end A257990.P193641033491302151

namespace A257990

/-- `A001221(A087039(n+1)*A319862(n))` -/
def P193641033491302151.Spec : Prop :=
  ∀ n, P193641033491302151.a n = A257990 (n + 1)

end A257990

/-! ## A257990.P1799003137125274331

`A214566(A325133(n+1))+A001221(A025475(n+1))`
-/

namespace A257990.P1799003137125274331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214566 (A325133 (n + 1)).toNat + A001221 (A025475 (n + 1)).toNat

end

end A257990.P1799003137125274331

namespace A257990

/-- `A214566(A325133(n+1))+A001221(A025475(n+1))` -/
def P1799003137125274331.Spec : Prop :=
  ∀ n, P1799003137125274331.a n = A257990 (n + 1)

end A257990

/-! ## A257990.P11209873071098075497

`A178334(A104515(n+1))+A178334(n)`
-/

namespace A257990.P11209873071098075497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 (A104515 (n + 1)).toNat + A178334 n

end

end A257990.P11209873071098075497

namespace A257990

/-- `A178334(A104515(n+1))+A178334(n)` -/
def P11209873071098075497.Spec : Prop :=
  ∀ n, P11209873071098075497.a n = A257990 (n + 1)

end A257990

/-!
# A257991: Number of odd parts in the partition having Heinz number n.

The programs for A257991, the canonical program `A257991.P9003885035180655311` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257991 has offset 1).

The definition of A257991 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257991.P5255965531657741017

`A257992(n+1)+A195017(n+1)`
-/

namespace A257991.P5255965531657741017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257992 (n + 1) + A195017 (n + 1)

end

end A257991.P5255965531657741017

namespace A257991

/-- `A257992(n+1)+A195017(n+1)` -/
def P5255965531657741017.Spec : Prop :=
  ∀ n, P5255965531657741017.a n = A257991 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5255965531657741017.correct : P5255965531657741017.Spec := by
  intro n
  simp only [A257991, Nat.add_sub_cancel, A257991.P5255965531657741017.a, A257991.P9003885035180655311.f1, A257991.P9003885035180655311.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A014963, A014963.P5975177236000282614.a, A195017, A195017.P4756106499516500291.f1, A195017.P4756106499516500291.a, A257992, A257992.P7480273034983026953.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A055615, A055615.P8993130195977213181.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A257991

/-! ## A257991.P6292903602372463701

`∑{e}[A247503(1+n), #]`
-/

namespace A257991.P6292903602372463701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247503 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A257991.P6292903602372463701

namespace A257991

/-- `∑{e}[A247503(1+n), #]` -/
def P6292903602372463701.Spec : Prop :=
  ∀ n, (P6292903602372463701.a n : ℤ) = A257991 (n + 1)

end A257991

/-! ## A257991.P9549011029361331709

`∑{e}[A319521(1+n), #]`
-/

namespace A257991.P9549011029361331709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319521 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A257991.P9549011029361331709

namespace A257991

/-- `∑{e}[A319521(1+n), #]` -/
def P9549011029361331709.Spec : Prop :=
  ∀ n, (P9549011029361331709.a n : ℤ) = A257991 (n + 1)

end A257991

/-! ## A257991.P13543380577786885559

`∑{e}[n+1, #]-A257992(n+1)`
-/

namespace A257991.P13543380577786885559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) - A257992 (n + 1)

end

end A257991.P13543380577786885559

namespace A257991

/-- `∑{e}[n+1, #]-A257992(n+1)` -/
def P13543380577786885559.Spec : Prop :=
  ∀ n, P13543380577786885559.a n = A257991 (n + 1)

end A257991

/-! ## A257991.P2891683548243723825

`∑{e}[(n+1)/A248101(n+1), #]`
-/

namespace A257991.P2891683548243723825
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A248101 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p

end

end A257991.P2891683548243723825

namespace A257991

/-- `∑{e}[(n+1)/A248101(n+1), #]` -/
def P2891683548243723825.Spec : Prop :=
  ∀ n, (P2891683548243723825.a n : ℤ) = A257991 (n + 1)

end A257991

/-! ## A257991.P14157697736997599390

`A001222(A247503(1+n))`
-/

namespace A257991.P14157697736997599390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A247503 (1 + n)).toNat

end

end A257991.P14157697736997599390

namespace A257991

/-- `A001222(A247503(1+n))` -/
def P14157697736997599390.Spec : Prop :=
  ∀ n, P14157697736997599390.a n = A257991 (n + 1)

end A257991

/-! ## A257991.P2015358004255938498

`A001222(n+1)-A257992(n+1)`
-/

namespace A257991.P2015358004255938498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A257992 (n + 1)

end

end A257991.P2015358004255938498

namespace A257991

/-- `A001222(n+1)-A257992(n+1)` -/
def P2015358004255938498.Spec : Prop :=
  ∀ n, P2015358004255938498.a n = A257991 (n + 1)

end A257991

/-! ## A257991.P9003885035180655311

`∑{d}[n+1, and(1, A000720(A014963(#)))]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A257991

/-- `∑{d}[n+1, and(1, A000720(A014963(#)))]` -/
def P9003885035180655311.Spec : Prop :=
  ∀ n, P9003885035180655311.a n = A257991 (n + 1)

theorem P9003885035180655311.correct : P9003885035180655311.Spec := by
  intro n
  simp only [A257991, Nat.add_sub_cancel]

end A257991

/-! ## A257991.P6096461291412797981

`(A195017(n+1)+A001222(n+1))/2`
-/

namespace A257991.P6096461291412797981
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A195017 (n + 1) + A001222 (n + 1) : ℚ) / 2

end

end A257991.P6096461291412797981

namespace A257991

/-- `(A195017(n+1)+A001222(n+1))/2` -/
def P6096461291412797981.Spec : Prop :=
  ∀ n, P6096461291412797981.a n = (A257991 (n + 1) : ℚ)

end A257991

/-! ## A257991.P10437203672941544097

`A001222(n+1)-A001222(A248101(n+1))`
-/

namespace A257991.P10437203672941544097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A001222 (A248101 (n + 1)).toNat

end

end A257991.P10437203672941544097

namespace A257991

/-- `A001222(n+1)-A001222(A248101(n+1))` -/
def P10437203672941544097.Spec : Prop :=
  ∀ n, P10437203672941544097.a n = A257991 (n + 1)

end A257991

/-! ## A257991.P3774592354556391244

`A001222(n+1)-A001222(A319522(n+1))`
-/

namespace A257991.P3774592354556391244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A001222 (A319522 (n + 1)).toNat

end

end A257991.P3774592354556391244

namespace A257991

/-- `A001222(n+1)-A001222(A319522(n+1))` -/
def P3774592354556391244.Spec : Prop :=
  ∀ n, P3774592354556391244.a n = A257991 (n + 1)

end A257991

/-! ## A257991.P15806619970354451828

`A073093(A007421(n+1)*A247503(n+1))-A007421(n+1)`
-/

namespace A257991.P15806619970354451828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073093 (A007421 (n + 1) * A247503 (n + 1)).toNat - A007421 (n + 1)

end

end A257991.P15806619970354451828

namespace A257991

/-- `A073093(A007421(n+1)*A247503(n+1))-A007421(n+1)` -/
def P15806619970354451828.Spec : Prop :=
  ∀ n, P15806619970354451828.a n = A257991 (n + 1)

end A257991

/-! ## A257991.P5205028552340329543

`A073093(2*A247503(n+1))-2`
-/

namespace A257991.P5205028552340329543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073093 (2 * A247503 (n + 1)).toNat - 2

end

end A257991.P5205028552340329543

namespace A257991

/-- `A073093(2*A247503(n+1))-2` -/
def P5205028552340329543.Spec : Prop :=
  ∀ n, P5205028552340329543.a n = A257991 (n + 1)

end A257991

/-! ## A257991.P13812380540777254595

`A257992(A061898(n+1))`
-/

namespace A257991.P13812380540777254595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257992 (A061898 (n + 1)).toNat

end

end A257991.P13812380540777254595

namespace A257991

/-- `A257992(A061898(n+1))` -/
def P13812380540777254595.Spec : Prop :=
  ∀ n, P13812380540777254595.a n = A257991 (n + 1)

end A257991

/-! ## A257991.P12576450906970102438

`A257992(A003961(n+1))`
-/

namespace A257991.P12576450906970102438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257992 (A003961 (n + 1)).toNat

end

end A257991.P12576450906970102438

namespace A257991

/-- `A257992(A003961(n+1))` -/
def P12576450906970102438.Spec : Prop :=
  ∀ n, P12576450906970102438.a n = A257991 (n + 1)

end A257991

/-!
# A257992: Number of even parts in the partition having Heinz number n.

The programs for A257992, the canonical program `A257992.P7480273034983026953` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257992 has offset 1).

The definition of A257992 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A257991, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A257992.P7480273034983026953

`A257991(n+1)-A195017(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A257992

/-- `A257991(n+1)-A195017(n+1)` -/
def P7480273034983026953.Spec : Prop :=
  ∀ n, P7480273034983026953.a n = A257992 (n + 1)

theorem P7480273034983026953.correct : P7480273034983026953.Spec := by
  intro n
  simp only [A257992, Nat.add_sub_cancel]

end A257992

/-! ## A257992.P6808898119192556220

`val(A371285(1+n), 3)`
-/

namespace A257992.P6808898119192556220
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A371285 (1 + n)).toNat 3

end

end A257992.P6808898119192556220

namespace A257992

/-- `val(A371285(1+n), 3)` -/
def P6808898119192556220.Spec : Prop :=
  ∀ n, (P6808898119192556220.a n : ℤ) = A257992 (n + 1)

end A257992

/-! ## A257992.P10959252428803202927

`∑{e}[A248101(1+n), #]`
-/

namespace A257992.P10959252428803202927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248101 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A257992.P10959252428803202927

namespace A257992

/-- `∑{e}[A248101(1+n), #]` -/
def P10959252428803202927.Spec : Prop :=
  ∀ n, (P10959252428803202927.a n : ℤ) = A257992 (n + 1)

end A257992

/-! ## A257992.P4612794036544398153

`∑{e}[A319522(n+1), #]`
-/

namespace A257992.P4612794036544398153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319522 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A257992.P4612794036544398153

namespace A257992

/-- `∑{e}[A319522(n+1), #]` -/
def P4612794036544398153.Spec : Prop :=
  ∀ n, (P4612794036544398153.a n : ℤ) = A257992 (n + 1)

end A257992

/-! ## A257992.P11690797304094892888

`∑{e}[n+1, #]-A257991(n+1)`
-/

namespace A257992.P11690797304094892888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) - A257991 (n + 1)

end

end A257992.P11690797304094892888

namespace A257992

/-- `∑{e}[n+1, #]-A257991(n+1)` -/
def P11690797304094892888.Spec : Prop :=
  ∀ n, P11690797304094892888.a n = A257992 (n + 1)

end A257992

/-! ## A257992.P15376025832933590465

`A001222(A248101(n+1))`
-/

namespace A257992.P15376025832933590465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A248101 (n + 1)).toNat

end

end A257992.P15376025832933590465

namespace A257992

/-- `A001222(A248101(n+1))` -/
def P15376025832933590465.Spec : Prop :=
  ∀ n, P15376025832933590465.a n = A257992 (n + 1)

end A257992

/-! ## A257992.P3342269418079430904

`A257991(A064989(n+1))`
-/

namespace A257992.P3342269418079430904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257991 (A064989 (n + 1)).toNat

end

end A257992.P3342269418079430904

namespace A257992

/-- `A257991(A064989(n+1))` -/
def P3342269418079430904.Spec : Prop :=
  ∀ n, P3342269418079430904.a n = A257992 (n + 1)

end A257992

/-! ## A257992.P14262373692572386717

`A001222(n+1)-A257991(n+1)`
-/

namespace A257992.P14262373692572386717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A257991 (n + 1)

end

end A257992.P14262373692572386717

namespace A257992

/-- `A001222(n+1)-A257991(n+1)` -/
def P14262373692572386717.Spec : Prop :=
  ∀ n, P14262373692572386717.a n = A257992 (n + 1)

end A257992

/-! ## A257992.P800282459372135836

`(A001222(n+1)-A195017(n+1))/2`
-/

namespace A257992.P800282459372135836
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001222 (n + 1) - A195017 (n + 1) : ℚ) / 2

end

end A257992.P800282459372135836

namespace A257992

/-- `(A001222(n+1)-A195017(n+1))/2` -/
def P800282459372135836.Spec : Prop :=
  ∀ n, P800282459372135836.a n = (A257992 (n + 1) : ℚ)

end A257992

/-! ## A257992.P10321894473248892812

`val(A165825(n%A248101(n+1)+1), 4)`
-/

namespace A257992.P10321894473248892812
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A165825 (Int.tmod (n : ℤ) (A248101 (n + 1)) + 1).toNat).toNat 4

end

end A257992.P10321894473248892812

namespace A257992

/-- `val(A165825(n%A248101(n+1)+1), 4)` -/
def P10321894473248892812.Spec : Prop :=
  ∀ n, (P10321894473248892812.a n : ℤ) = A257992 (n + 1)

end A257992

/-! ## A257992.P16356326341653596801

`A001222(n+1)-A001222(A247503(n+1))`
-/

namespace A257992.P16356326341653596801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A001222 (A247503 (n + 1)).toNat

end

end A257992.P16356326341653596801

namespace A257992

/-- `A001222(n+1)-A001222(A247503(n+1))` -/
def P16356326341653596801.Spec : Prop :=
  ∀ n, P16356326341653596801.a n = A257992 (n + 1)

end A257992

/-! ## A257992.P508400394933981816

`A001222(n+1)-A001222(A319521(n+1))`
-/

namespace A257992.P508400394933981816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A001222 (A319521 (n + 1)).toNat

end

end A257992.P508400394933981816

namespace A257992

/-- `A001222(n+1)-A001222(A319521(n+1))` -/
def P508400394933981816.Spec : Prop :=
  ∀ n, P508400394933981816.a n = A257992 (n + 1)

end A257992

/-! ## A257992.P12587022719228720885

`A073093(n+1)-A073093(A247503(n+1))`
-/

namespace A257992.P12587022719228720885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073093 (n + 1) - A073093 (A247503 (n + 1)).toNat

end

end A257992.P12587022719228720885

namespace A257992

/-- `A073093(n+1)-A073093(A247503(n+1))` -/
def P12587022719228720885.Spec : Prop :=
  ∀ n, P12587022719228720885.a n = A257992 (n + 1)

end A257992

/-! ## A257992.P18404713452792361165

`A379306(n+1)+A379310(n+1)-A257991(n+1)`
-/

namespace A257992.P18404713452792361165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379306 (n + 1) + (A379310 (n + 1) - A257991 (n + 1))

end

end A257992.P18404713452792361165

namespace A257992

/-- `A379306(n+1)+A379310(n+1)-A257991(n+1)` -/
def P18404713452792361165.Spec : Prop :=
  ∀ n, P18404713452792361165.a n = A257992 (n + 1)

end A257992

/-! ## A257992.P18424585436512867282

`A065339(A108548(n+1))`
-/

namespace A257992.P18424585436512867282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065339 (A108548 (n + 1)).toNat

end

end A257992.P18424585436512867282

namespace A257992

/-- `A065339(A108548(n+1))` -/
def P18424585436512867282.Spec : Prop :=
  ∀ n, P18424585436512867282.a n = A257992 (n + 1)

end A257992

/-! ## A257992.P15901663650776488017

`A257991(A061898(n+1))`
-/

namespace A257992.P15901663650776488017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257991 (A061898 (n + 1)).toNat

end

end A257992.P15901663650776488017

namespace A257992

/-- `A257991(A061898(n+1))` -/
def P15901663650776488017.Spec : Prop :=
  ∀ n, P15901663650776488017.a n = A257992 (n + 1)

end A257992

/-! ## A257992.P10498652665417483208

`A257991(A003961(n+1))`
-/

namespace A257992.P10498652665417483208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257991 (A003961 (n + 1)).toNat

end

end A257992.P10498652665417483208

namespace A257992

/-- `A257991(A003961(n+1))` -/
def P10498652665417483208.Spec : Prop :=
  ∀ n, P10498652665417483208.a n = A257992 (n + 1)

end A257992

/-!
# A257993: Least gap in the partition having Heinz number n; index of the least prime not dividing n.

The programs for A257993, the canonical program `A257993.P18260690725132556195` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257993 has offset 1).

The definition of A257993 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A257993.P4875891948761463308

`1+A276084(n+1)`
-/

namespace A257993.P4875891948761463308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A276084 (n + 1)

end

end A257993.P4875891948761463308

namespace A257993

/-- `1+A276084(n+1)` -/
def P4875891948761463308.Spec : Prop :=
  ∀ n, P4875891948761463308.a n = A257993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4875891948761463308.correct : P4875891948761463308.Spec := by
  intro n
  simp only [A257993, Nat.add_sub_cancel, A257993.P4875891948761463308.a, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A257993

/-! ## A257993.P18260690725132556195

`A000720(A053669(n+1))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A257993

/-- `A000720(A053669(n+1))` -/
def P18260690725132556195.Spec : Prop :=
  ∀ n, P18260690725132556195.a n = A257993 (n + 1)

theorem P18260690725132556195.correct : P18260690725132556195.Spec := by
  intro n
  simp only [A257993, Nat.add_sub_cancel]

end A257993

/-! ## A257993.P9413399014493027609

`A000005(n+1)-A392758(n+1)`
-/

namespace A257993.P9413399014493027609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A392758 (n + 1)

end

end A257993.P9413399014493027609

namespace A257993

/-- `A000005(n+1)-A392758(n+1)` -/
def P9413399014493027609.Spec : Prop :=
  ∀ n, P9413399014493027609.a n = A257993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9413399014493027609.correct : P9413399014493027609.Spec := by
  intro n
  simp only [A257993, Nat.add_sub_cancel, A257993.P9413399014493027609.a, A257993.P18260690725132556195.a, A000005, A000005.P16091521709108585461.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A392758, A392758.P7232150328249216539.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A257993

/-! ## A257993.P2258852182191039944

`A055396(A276086(n+1))`
-/

namespace A257993.P2258852182191039944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A276086 (n + 1)).toNat

end

end A257993.P2258852182191039944

namespace A257993

/-- `A055396(A276086(n+1))` -/
def P2258852182191039944.Spec : Prop :=
  ∀ n, P2258852182191039944.a n = A257993 (n + 1)

end A257993

/-! ## A257993.P7358750108294385870

`A322584(∏{p}[n+1, #])`
-/

namespace A257993.P7358750108294385870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322584 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A257993.P7358750108294385870

namespace A257993

/-- `A322584(∏{p}[n+1, #])` -/
def P7358750108294385870.Spec : Prop :=
  ∀ n, P7358750108294385870.a n = A257993 (n + 1)

end A257993

/-! ## A257993.P5752052516092446023

`A138012(A053590(n+1))`
-/

namespace A257993.P5752052516092446023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138012 (A053590 (n + 1)).toNat

end

end A257993.P5752052516092446023

namespace A257993

/-- `A138012(A053590(n+1))` -/
def P5752052516092446023.Spec : Prop :=
  ∀ n, P5752052516092446023.a n = A257993 (n + 1)

end A257993

/-! ## A257993.P2583393300119453605

`A055399(A381805(n+1))`
-/

namespace A257993.P2583393300119453605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055399 (A381805 (n + 1)).toNat

end

end A257993.P2583393300119453605

namespace A257993

/-- `A055399(A381805(n+1))` -/
def P2583393300119453605.Spec : Prop :=
  ∀ n, P2583393300119453605.a n = A257993 (n + 1)

end A257993

/-! ## A257993.P17204416454767932664

`A328570(n-A328842(n+1))`
-/

namespace A257993.P17204416454767932664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328570 ((n : ℤ) - A328842 (n + 1)).toNat

end

end A257993.P17204416454767932664

namespace A257993

/-- `A328570(n-A328842(n+1))` -/
def P17204416454767932664.Spec : Prop :=
  ∀ n, P17204416454767932664.a n = A257993 (n + 1)

end A257993

/-! ## A257993.P6903105537312544822

`A328578(n+1)-A328590(n+1)`
-/

namespace A257993.P6903105537312544822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328578 (n + 1) - A328590 (n + 1)

end

end A257993.P6903105537312544822

namespace A257993

/-- `A328578(n+1)-A328590(n+1)` -/
def P6903105537312544822.Spec : Prop :=
  ∀ n, P6903105537312544822.a n = A257993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6903105537312544822.correct : P6903105537312544822.Spec := by
  intro n
  simp only [A257993, Nat.add_sub_cancel, A257993.P6903105537312544822.a, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A328578, A328578.P14545407316775729051.a, A328590, A328590.P8827274293649045110.a, A276087, A276087.P17592427309525219855.a, A276086, A276086.P2628529171982043184.a, A002110, A002110.P13704446489392701398.a, A276084, A276084.P15799807898370521007.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A257993

/-! ## A257993.P7314581456665829823

`A083399(A340346(n+1))`
-/

namespace A257993.P7314581456665829823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083399 (A340346 (n + 1)).toNat

end

end A257993.P7314581456665829823

namespace A257993

/-- `A083399(A340346(n+1))` -/
def P7314581456665829823.Spec : Prop :=
  ∀ n, P7314581456665829823.a n = A257993 (n + 1)

end A257993

/-! ## A257993.P18025510506923394544

`A337428(n+3)%A053669(n+1)`
-/

namespace A257993.P18025510506923394544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A337428 (n + 3)) (A053669 (n + 1))

end

end A257993.P18025510506923394544

namespace A257993

/-- `A337428(n+3)%A053669(n+1)` -/
def P18025510506923394544.Spec : Prop :=
  ∀ n, P18025510506923394544.a n = A257993 (n + 1)

end A257993

/-! ## A257993.P3819760601727647764

`A002260(A286142(n+1))`
-/

namespace A257993.P3819760601727647764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A286142 (n + 1)).toNat

end

end A257993.P3819760601727647764

namespace A257993

/-- `A002260(A286142(n+1))` -/
def P3819760601727647764.Spec : Prop :=
  ∀ n, P3819760601727647764.a n = A257993 (n + 1)

end A257993

/-! ## A257993.P18114816379694094827

`A001511(A277022(n+1))`
-/

namespace A257993.P18114816379694094827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A277022 (n + 1)).toNat

end

end A257993.P18114816379694094827

namespace A257993

/-- `A001511(A277022(n+1))` -/
def P18114816379694094827.Spec : Prop :=
  ∀ n, P18114816379694094827.a n = A257993 (n + 1)

end A257993

/-! ## A257993.P5423640078152481458

`A004736(A286144(n+1))`
-/

namespace A257993.P5423640078152481458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A286144 (n + 1)).toNat

end

end A257993.P5423640078152481458

namespace A257993

/-- `A004736(A286144(n+1))` -/
def P5423640078152481458.Spec : Prop :=
  ∀ n, P5423640078152481458.a n = A257993 (n + 1)

end A257993

/-!
# A257994: Number of prime parts in the partition having Heinz number n.

The programs for A257994, the canonical program `A257994.P4784514902892986246` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257994 has offset 1).

The definition of A257994 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257994.P1940713965415302474

`∑{e}[A295665(1+n), #]`
-/

namespace A257994.P1940713965415302474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295665 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A257994.P1940713965415302474

namespace A257994

/-- `∑{e}[A295665(1+n), #]` -/
def P1940713965415302474.Spec : Prop :=
  ∀ n, (P1940713965415302474.a n : ℤ) = A257994 (n + 1)

end A257994

/-! ## A257994.P17238678632606141911

`∑{e}[A360325(1+n), #]`
-/

namespace A257994.P17238678632606141911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360325 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A257994.P17238678632606141911

namespace A257994

/-- `∑{e}[A360325(1+n), #]` -/
def P17238678632606141911.Spec : Prop :=
  ∀ n, (P17238678632606141911.a n : ℤ) = A257994 (n + 1)

end A257994

/-! ## A257994.P17172785015467476151

`A379311(n+1)-val(n+1, 2)`
-/

namespace A257994.P17172785015467476151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379311 (n + 1) - (SequenceMachineLib.valuation (n + 1) 2 : ℤ)

end

end A257994.P17172785015467476151

namespace A257994

/-- `A379311(n+1)-val(n+1, 2)` -/
def P17172785015467476151.Spec : Prop :=
  ∀ n, P17172785015467476151.a n = A257994 (n + 1)

end A257994

/-! ## A257994.P10445950466919009198

`∑{e}[n+1, #]-A330944(n+1)`
-/

namespace A257994.P10445950466919009198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) - A330944 (n + 1)

end

end A257994.P10445950466919009198

namespace A257994

/-- `∑{e}[n+1, #]-A330944(n+1)` -/
def P10445950466919009198.Spec : Prop :=
  ∀ n, P10445950466919009198.a n = A257994 (n + 1)

end A257994

/-! ## A257994.P1537119584453510737

`A379311((n+1)/2^val(n+1, 2))`
-/

namespace A257994.P1537119584453510737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379311 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

end

end A257994.P1537119584453510737

namespace A257994

/-- `A379311((n+1)/2^val(n+1, 2))` -/
def P1537119584453510737.Spec : Prop :=
  ∀ n, P1537119584453510737.a n = A257994 (n + 1)

end A257994

/-! ## A257994.P17184724267283437884

`A001222(A295665(1+n))`
-/

namespace A257994.P17184724267283437884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A295665 (1 + n)).toNat

end

end A257994.P17184724267283437884

namespace A257994

/-- `A001222(A295665(1+n))` -/
def P17184724267283437884.Spec : Prop :=
  ∀ n, P17184724267283437884.a n = A257994 (n + 1)

end A257994

/-! ## A257994.P4784514902892986246

`∑{d}[n+1, A279952(A014963(#))]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A257994

/-- `∑{d}[n+1, A279952(A014963(#))]` -/
def P4784514902892986246.Spec : Prop :=
  ∀ n, P4784514902892986246.a n = A257994 (n + 1)

theorem P4784514902892986246.correct : P4784514902892986246.Spec := by
  intro n
  simp only [A257994, Nat.add_sub_cancel]

end A257994

/-! ## A257994.P10372876715527919186

`A073093(2*A295665(n+1))-2`
-/

namespace A257994.P10372876715527919186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073093 (2 * A295665 (n + 1)).toNat - 2

end

end A257994.P10372876715527919186

namespace A257994

/-- `A073093(2*A295665(n+1))-2` -/
def P10372876715527919186.Spec : Prop :=
  ∀ n, P10372876715527919186.a n = A257994 (n + 1)

end A257994

/-! ## A257994.P594061034704549079

`A001222(n+1)-A330944(n+1)`
-/

namespace A257994.P594061034704549079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A330944 (n + 1)

end

end A257994.P594061034704549079

namespace A257994

/-- `A001222(n+1)-A330944(n+1)` -/
def P594061034704549079.Spec : Prop :=
  ∀ n, P594061034704549079.a n = A257994 (n + 1)

end A257994

/-! ## A257994.P8449335104126460358

`A379311(n+1)-A007814(n+1)`
-/

namespace A257994.P8449335104126460358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379311 (n + 1) - A007814 (n + 1)

end

end A257994.P8449335104126460358

namespace A257994

/-- `A379311(n+1)-A007814(n+1)` -/
def P8449335104126460358.Spec : Prop :=
  ∀ n, P8449335104126460358.a n = A257994 (n + 1)

end A257994

/-! ## A257994.P7883958839473540718

`A087436(n+1)-A379300(n+1)`
-/

namespace A257994.P7883958839473540718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087436 (n + 1) - A379300 (n + 1)

end

end A257994.P7883958839473540718

namespace A257994

/-- `A087436(n+1)-A379300(n+1)` -/
def P7883958839473540718.Spec : Prop :=
  ∀ n, P7883958839473540718.a n = A257994 (n + 1)

end A257994

/-! ## A257994.P2229633431479195038

`A302242((n+1)/A360329(n+1))`
-/

namespace A257994.P2229633431479195038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302242 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A360329 (n + 1) : ℚ))).toNat

end

end A257994.P2229633431479195038

namespace A257994

/-- `A302242((n+1)/A360329(n+1))` -/
def P2229633431479195038.Spec : Prop :=
  ∀ n, P2229633431479195038.a n = A257994 (n + 1)

end A257994

/-! ## A257994.P9121879578297986035

`A001222(n+1)-A001222(A360329(n+1))`
-/

namespace A257994.P9121879578297986035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A001222 (A360329 (n + 1)).toNat

end

end A257994.P9121879578297986035

namespace A257994

/-- `A001222(n+1)-A001222(A360329(n+1))` -/
def P9121879578297986035.Spec : Prop :=
  ∀ n, P9121879578297986035.a n = A257994 (n + 1)

end A257994

/-! ## A257994.P4047215027817542878

`A302242(n+1)-A302242(A360329(n+1))`
-/

namespace A257994.P4047215027817542878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302242 (n + 1) - A302242 (A360329 (n + 1)).toNat

end

end A257994.P4047215027817542878

namespace A257994

/-- `A302242(n+1)-A302242(A360329(n+1))` -/
def P4047215027817542878.Spec : Prop :=
  ∀ n, P4047215027817542878.a n = A257994 (n + 1)

end A257994

/-! ## A257994.P10040100145775295988

`A028242(A073093(A295665(n+1)²))`
-/

namespace A257994.P10040100145775295988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A073093 (A295665 (n + 1) ^ 2).toNat).toNat

end

end A257994.P10040100145775295988

namespace A257994

/-- `A028242(A073093(A295665(n+1)²))` -/
def P10040100145775295988.Spec : Prop :=
  ∀ n, P10040100145775295988.a n = A257994 (n + 1)

end A257994

/-! ## A257994.P10905643645886568558

`A028242(A073093(A295665((n+1)²)))`
-/

namespace A257994.P10905643645886568558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A073093 (A295665 ((n + 1) ^ 2)).toNat).toNat

end

end A257994.P10905643645886568558

namespace A257994

/-- `A028242(A073093(A295665((n+1)²)))` -/
def P10905643645886568558.Spec : Prop :=
  ∀ n, P10905643645886568558.a n = A257994 (n + 1)

end A257994

/-!
# A257997: Numbers of the form (2^i)*(3^j) or (2^i)*(5^j) or (3^i)*(5^j).

The programs for A257997, there is no canonical definition to state claims against.
-/

/-! ## A257997.P14152236620051040732

`∪[A003592(n+1), A258023(n+1)]`
-/

namespace A257997.P14152236620051040732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003592 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258023 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P14152236620051040732

/-! ## A257997.P7893173877270543258

`∪[A033846(n+1), A258023(n+1)]`
-/

namespace A257997.P7893173877270543258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033846 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258023 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P7893173877270543258

/-! ## A257997.P16058101279294806239

`∪[A036311(n+1), A258023(n+1)]`
-/

namespace A257997.P16058101279294806239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036311 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258023 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P16058101279294806239

/-! ## A257997.P2258553229175269495

`∪[A003586(n+1), A337801(n+1)]`
-/

namespace A257997.P2258553229175269495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003586 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P2258553229175269495

/-! ## A257997.P16650858825443135595

`∪[A003593(n+1), A337800(n+1)]`
-/

namespace A257997.P16650858825443135595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337800 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P16650858825443135595

/-! ## A257997.P10376984164866989575

`∪[A086761(n+1), A258023(n+1)]`
-/

namespace A257997.P10376984164866989575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086761 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258023 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P10376984164866989575

/-! ## A257997.P14450409506450897266

`∪[A007694(n+1), A337801(n+1)]`
-/

namespace A257997.P14450409506450897266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P14450409506450897266

/-! ## A257997.P2266847048255117817

`∪[A033845(n+1), A337801(n+1)]`
-/

namespace A257997.P2266847048255117817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033845 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P2266847048255117817

/-! ## A257997.P6178975410379203383

`∪[A033849(n+1), A337800(n+1)]`
-/

namespace A257997.P6178975410379203383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033849 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337800 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P6178975410379203383

/-! ## A257997.P5612080877090524406

`∪[A065119(n+1), A337801(n+1)]`
-/

namespace A257997.P5612080877090524406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065119 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P5612080877090524406

/-! ## A257997.P583594253006092494

`∪[A187778(n+1), A337801(n+1)]`
-/

namespace A257997.P583594253006092494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187778 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P583594253006092494

/-! ## A257997.P18074703641882515078

`∪[A258023(n+1), A337800(n+1)]`
-/

namespace A257997.P18074703641882515078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258023 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337800 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P18074703641882515078

/-! ## A257997.P18305631755726701585

`∪[A258023(n+1), A337801(n+1)]`
-/

namespace A257997.P18305631755726701585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258023 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P18305631755726701585

/-! ## A257997.P2149927347465693319

`∪[A337800(n+1), A337801(n+1)]`
-/

namespace A257997.P2149927347465693319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P2149927347465693319

/-! ## A257997.P13140377036486381669

`∪[A000423(n+1), A337801(n+1)]`
-/

namespace A257997.P13140377036486381669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000423 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P13140377036486381669

/-! ## A257997.P9076127867442280711

`∪[A258023(n+1), A320522(n+1)]`
-/

namespace A257997.P9076127867442280711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258023 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320522 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P9076127867442280711

/-! ## A257997.P9687420162935257425

`∪[A085459(n+1), A258023(n+1)]`
-/

namespace A257997.P9687420162935257425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085459 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258023 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P9687420162935257425

/-! ## A257997.P10454984922725042999

`∩[A051037(n+1), A070915(n+1)]`
-/

namespace A257997.P10454984922725042999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051037 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070915 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257997.P10454984922725042999

/-! ## A257997.P17784498126564438538

`eq[1, A214685(n+1)]+1`
-/

namespace A257997.P17784498126564438538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214685 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A257997.P17784498126564438538

/-! ## A257997.P14547446944740693977

`record[(n+1)/A011371(A214685(n+1)+1)]`
-/

namespace A257997.P14547446944740693977
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A011371 (A214685 (n + 1) + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257997.P14547446944740693977

/-!
# A257998: Partial sums of A188967.

The programs for A257998, there is no canonical definition to state claims against.
-/

/-! ## A257998.P8992056946623244942

`∑[A188967(1+n)]`
-/

namespace A257998.P8992056946623244942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188967 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257998.P8992056946623244942

/-! ## A257998.P145593816932281171

`fp[A188969(n+1)-1]`
-/

namespace A257998.P145593816932281171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188969 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A257998.P145593816932281171

/-! ## A257998.P8314605378790701228

`∑[char[A188969(1+n)-1]]`
-/

namespace A257998.P8314605378790701228
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188969 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257998.P8314605378790701228

/-! ## A257998.P7811925951316474318

`A188967(n+1)+a(n-1)` with `a(0)=0`
-/

namespace A257998.P7811925951316474318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A188967 (n + 1) + a (n - 1)

end

end A257998.P7811925951316474318

/-! ## A257998.P6916448597390560612

`char[A188969(n+1)-1]+a(A023443(n))` with `a(0)=0`
-/

namespace A257998.P6916448597390560612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188969 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + a (A023443 n).toNat

end

end A257998.P6916448597390560612

/-! ## A257998.P18286713386929553506

`n-∑[A188967(A114119(n))]`
-/

namespace A257998.P18286713386929553506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188967 (A114119 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257998.P18286713386929553506

/-! ## A257998.P3891816428344259609

`∑[A126792(A051176(n))%2]`
-/

namespace A257998.P3891816428344259609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A126792 (A051176 n).toNat) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257998.P3891816428344259609

/-! ## A257998.P8565251593786450083

`∑[A126792(n)%2]`
-/

namespace A257998.P8565251593786450083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A126792 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257998.P8565251593786450083

/-! ## A257998.P8869605646831729293

`∑[A000035(A126792(n))]`
-/

namespace A257998.P8869605646831729293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A126792 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257998.P8869605646831729293

/-! ## A257998.P12560769132366319763

`∑[and(A000337(n), A126792(n))]`
-/

namespace A257998.P12560769132366319763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000337 n) (A126792 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257998.P12560769132366319763

/-! ## A257998.P16332972935145111567

`∑[and(A016760(n), A126792(n))]`
-/

namespace A257998.P16332972935145111567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A016760 n) (A126792 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257998.P16332972935145111567

/-!
# A257999: Numbers of the form, 2^i*3^j, i+j odd.

The programs for A257999, there is no canonical definition to state claims against.
-/

/-! ## A257999.P15882025848591112898

`A003586(record[(n+1)*A069352(n+2)%2]+1)`
-/

namespace A257999.P15882025848591112898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * Int.tmod (A069352 (n + 2)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003586 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1).toNat

end

end A257999.P15882025848591112898

/-! ## A257999.P8506777433389871177

`∩[A003586(n+1), A249096(n+1)]`
-/

namespace A257999.P8506777433389871177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003586 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249096 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257999.P8506777433389871177

/-! ## A257999.P2754933784298749993

`∩[A122254(n+1), A249096(n+1)]`
-/

namespace A257999.P2754933784298749993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122254 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249096 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257999.P2754933784298749993

/-! ## A257999.P14830474718117184020

`filter[A003586(n+1), A066829(#)]`
-/

namespace A257999.P14830474718117184020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066829 (f1 j).toNat = 1) n)

end

end A257999.P14830474718117184020

/-! ## A257999.P12905480243840427986

`filter[A003586(n+1), A182582(#)]`
-/

namespace A257999.P12905480243840427986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A182582 (f1 j).toNat = 1) n)

end

end A257999.P12905480243840427986

/-! ## A257999.P9933974846330106823

`filter[A081061(n+1), A182582(#)]`
-/

namespace A257999.P9933974846330106823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081061 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A182582 (f1 j).toNat = 1) n)

end

end A257999.P9933974846330106823

/-! ## A257999.P13615433456623654310

`filter[A003586(n+1), A358769(#)]`
-/

namespace A257999.P13615433456623654310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358769 (f1 j).toNat = 1) n)

end

end A257999.P13615433456623654310

/-! ## A257999.P9636644504829640909

`∩[A072303(n+1), A249096(n+1)]`
-/

namespace A257999.P9636644504829640909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072303 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249096 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257999.P9636644504829640909

/-! ## A257999.P6674950387041371713

`∩[A081061(n+1), A249096(n+1)]`
-/

namespace A257999.P6674950387041371713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081061 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249096 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257999.P6674950387041371713

