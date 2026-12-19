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
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C044
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C005
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A255400: a(n) is the smallest nonnegative integer such that a(n)! contains a string of exactly n consecutive 0's.

The programs for A255400, there is no canonical definition to state claims against.
-/

/-! ## A255400.P14867477452550594513

`∑[A200906(∑[A151674(n)])]`
-/

namespace A255400.P14867477452550594513
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151674 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200906 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255400.P14867477452550594513

/-! ## A255400.P8150588299534041898

`A263272(C(5*n, A224809(n)))`
-/

namespace A255400.P8150588299534041898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263272 (Nat.choose (5 * n) (A224809 n).toNat)

end

end A255400.P8150588299534041898

/-!
# A255401: Numbers m with the property that its k-th smallest divisor, for all 1 <= k <= tau(m), contains exactly k "1" digits in its binary representation.

The programs for A255401, there is no canonical definition to state claims against.
-/

/-! ## A255401.P10641491032350429824

`A354724(lt[A355248(n), A000120(n)])`
-/

namespace A255401.P10641491032350429824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355248 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354724 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A255401.P10641491032350429824

/-!
# A255402: First differences of A061781.

The programs for A255402, there is no canonical definition to state claims against.
-/

/-! ## A255402.P3438860093310882395

`A061781(n+2)-A061781(n+1)`
-/

namespace A255402.P3438860093310882395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061781 (n + 2) - A061781 (n + 1)

end

end A255402.P3438860093310882395

/-! ## A255402.P15380781184476676677

`Δ[A061781(1+n)]`
-/

namespace A255402.P15380781184476676677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061781 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255402.P15380781184476676677

/-! ## A255402.P2717761621600047825

`2-Δ[A061784(1+n)]+n`
-/

namespace A255402.P2717761621600047825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061784 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f1 (n + 1) - f1 n) + (n : ℤ)

end

end A255402.P2717761621600047825

/-! ## A255402.P378916472463916558

`Δ[A000040(n+1)-A334810(n+1)]+1`
-/

namespace A255402.P378916472463916558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A334810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A255402.P378916472463916558

/-! ## A255402.P17025102773707455677

`A105047(2+n)+1`
-/

namespace A255402.P17025102773707455677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105047 (2 + n) + 1

end

end A255402.P17025102773707455677

/-! ## A255402.P8437134660928557072

`A081330(A105047(n+2))`
-/

namespace A255402.P8437134660928557072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081330 (A105047 (n + 2)).toNat

end

end A255402.P8437134660928557072

/-!
# A255404: Number of different integer partitions of n that produce the maximum number of set partitions for a set of cardinality n.

The programs for A255404, there is no canonical definition to state claims against.
-/

/-! ## A255404.P2988780729885745698

`gcd(A007091(n), A183993(A214964(3*n+5)))`
-/

namespace A255404.P2988780729885745698
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007091 n) (A183993 (A214964 (3 * n + 5)).toNat)

end

end A255404.P2988780729885745698

/-! ## A255404.P585068538694564083

`A335211(A002472(n+1)+Δ[A047968(2*n+1)])`
-/

namespace A255404.P585068538694564083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047968 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335211 (A002472 (n + 1) + (f1 (n + 1) - f1 n)).toNat

end

end A255404.P585068538694564083

/-! ## A255404.P13035575259414942590

`gcd(A188550(n+4), A227617(A227646(n+1)))`
-/

namespace A255404.P13035575259414942590
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A188550 (n + 4)) (A227617 (A227646 (n + 1)).toNat)

end

end A255404.P13035575259414942590

/-! ## A255404.P10086914470652534612

`gcd(A174973(A242900(n+4)), A309498(3*(n+1)))`
-/

namespace A255404.P10086914470652534612
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A174973 (A242900 (n + 4)).toNat) (A309498 (3 * (n + 1)))

end

end A255404.P10086914470652534612

/-!
# A255405: a(n) = floor((2/sqrt(Pi))^n).

The programs for A255405, the canonical program `A255405.P9494449395319441637` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255405 has offset 0).

The definition of A255405 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 953 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255405.P9494449395319441637

`floor(sqrt((4/π)^(n+1)))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A255405

/-- `floor(sqrt((4/π)^(n+1)))` -/
def P9494449395319441637.Spec : Prop :=
  ∀ n, P9494449395319441637.a n = A255405 n

theorem P9494449395319441637.correct : P9494449395319441637.Spec := by
  intro n
  simp only [A255405]

end A255405

/-! ## A255405.P13900628278991487839

`A003056(A061287(n)+A008616(n))`
-/

namespace A255405.P13900628278991487839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A061287 n + A008616 n).toNat

end

end A255405.P13900628278991487839

namespace A255405

/-- `A003056(A061287(n)+A008616(n))` -/
def P13900628278991487839.Spec : Prop :=
  ∀ n, P13900628278991487839.a n = A255405 n

end A255405

/-! ## A255405.P13451015433744721460

`round(sqrt(A174576(2*n+1)))`
-/

namespace A255405.P13451015433744721460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A174576 (2 * n + 1) : ℝ))

end

end A255405.P13451015433744721460

namespace A255405

/-- `round(sqrt(A174576(2*n+1)))` -/
def P13451015433744721460.Spec : Prop :=
  ∀ n, P13451015433744721460.a n = A255405 n

end A255405

/-! ## A255405.P10845226529865456096

`A048766(A319054(n+1))`
-/

namespace A255405.P10845226529865456096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A319054 (n + 1)).toNat

end

end A255405.P10845226529865456096

namespace A255405

/-- `A048766(A319054(n+1))` -/
def P10845226529865456096.Spec : Prop :=
  ∀ n, P10845226529865456096.a n = A255405 n

end A255405

/-!
# A255406: Expansion of the hyperbolic arc lemniscate tangent function.

The programs for A255406, there is no canonical definition to state claims against.
-/

/-! ## A255406.P16898309724713981527

`A008545(n)*A060706(n)`
-/

namespace A255406.P16898309724713981527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008545 n * A060706 n

end

end A255406.P16898309724713981527

/-!
# A255407: Permutation of natural numbers: a(n) = A255127(A252460(n)).

The programs for A255407, there is no canonical definition to state claims against.
-/

/-! ## A255407.P1705051608067557800

`A260435(A255553(1+n))`
-/

namespace A255407.P1705051608067557800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260435 (A255553 (1 + n)).toNat

end

end A255407.P1705051608067557800

/-! ## A255407.P13606979379028310514

`fo[A255408(n+1)-1]+1`
-/

namespace A255407.P13606979379028310514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255408 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A255407.P13606979379028310514

/-! ## A255407.P13041914855416035691

`A269396(A255408(A255408(A255408(A269396(n+1)))))`
-/

namespace A255407.P13041914855416035691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269396 (A255408 (A255408 (A255408 (A269396 (n + 1)).toNat).toNat).toNat).toNat

end

end A255407.P13041914855416035691

/-!
# A255408: Permutation of natural numbers: a(n) = A083221(A255128(n)).

The programs for A255408, there is no canonical definition to state claims against.
-/

/-! ## A255408.P11801132814765369678

`fo[A255407(n+1)-1]+1`
-/

namespace A255408.P11801132814765369678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255407 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A255408.P11801132814765369678

/-! ## A255408.P2324202394544476776

`A255554(A260436(1+n))`
-/

namespace A255408.P2324202394544476776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255554 (A260436 (1 + n)).toNat

end

end A255408.P2324202394544476776

/-! ## A255408.P16512071595743930507

`A269396(A255407(A269396(A255407(A269396(n+1)))))`
-/

namespace A255408.P16512071595743930507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269396 (A255407 (A269396 (A255407 (A269396 (n + 1)).toNat).toNat).toNat).toNat

end

end A255408.P16512071595743930507

/-!
# A255409: a(n) = the least k for which A255326(k) = n; positions of records in A255326.

The programs for A255409, there is no canonical definition to state claims against.
-/

/-! ## A255409.P2802193792294797651

`A141468(n+1)*A299924(A000110(n))`
-/

namespace A255409.P2802193792294797651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1) * A299924 (A000110 n).toNat

end

end A255409.P2802193792294797651

/-! ## A255409.P1556325314567469155

`A246277(A154920(n))%A326677(3*n+1)`
-/

namespace A255409.P1556325314567469155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A246277 (A154920 n).toNat) (A326677 (3 * n + 1))

end

end A255409.P1556325314567469155

/-! ## A255409.P4837490083919864295

`A039508(A341415(3*n+2))*A141468(n+1)`
-/

namespace A255409.P4837490083919864295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039508 (A341415 (3 * n + 2)).toNat * A141468 (n + 1)

end

end A255409.P4837490083919864295

/-!
# A255410: Main diagonal of Ludic array A255127 (and A255129): a(n) = A255127(n,n).

The programs for A255410, there is no canonical definition to state claims against.
-/

/-! ## A255410.P9457928571062339243

`A255407(A083141(n+1))`
-/

namespace A255410.P9457928571062339243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255407 (A083141 (n + 1)).toNat

end

end A255410.P9457928571062339243

/-! ## A255410.P12204825860304527376

`A255127(∑[4*n]+2)`
-/

namespace A255410.P12204825860304527376
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255127 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A255410.P12204825860304527376

/-! ## A255410.P2695184826969281034

`A255129(∑[4*n]+2)`
-/

namespace A255410.P2695184826969281034
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255129 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A255410.P2695184826969281034

/-! ## A255410.P1060921123363727786

`record[A255127(n+2)/A286157(n+1)]`
-/

namespace A255410.P1060921123363727786
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255127 (n + 2) : ℚ) / (A286157 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255410.P1060921123363727786

/-! ## A255410.P12388097170172913324

`record[gcd(A255127(n+2), A255129(n+2))]`
-/

namespace A255410.P12388097170172913324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A255127 (n + 2)) (A255129 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255410.P12388097170172913324

/-! ## A255410.P17802797224579495872

`record[gcd(A003987(n), A255127(n+2))]`
-/

namespace A255410.P17802797224579495872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A255127 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255410.P17802797224579495872

/-! ## A255410.P11513777183270944449

`record[gcd(A114327(n), A255129(n+2))]`
-/

namespace A255410.P11513777183270944449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A255129 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255410.P11513777183270944449

/-!
# A255411: Shift factorial base representation of n one digit left (with 0 added to right), increment all nonzero digits by one, then convert back to decimal; Numbers with no digit 1 in their factorial base representation.

The programs for A255411, the canonical program `A255411.P7358390059741772426` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255411 has offset 0).

The definition of A255411 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5040 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255411.P7358390059741772426

`eq[0, A275736(n)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A255411

/-- `eq[0, A275736(n)]` -/
def P7358390059741772426.Spec : Prop :=
  ∀ n, (P7358390059741772426.a n : ℤ) = A255411 n

theorem P7358390059741772426.correct : P7358390059741772426.Spec := by
  intro n
  simp only [A255411]

end A255411

/-! ## A255411.P17085018052196904446

`eq[1, A275732(n)]`
-/

namespace A255411.P17085018052196904446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275732 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255411.P17085018052196904446

namespace A255411

/-- `eq[1, A275732(n)]` -/
def P17085018052196904446.Spec : Prop :=
  ∀ n, (P17085018052196904446.a n : ℤ) = A255411 n

end A255411

/-! ## A255411.P11885957069049555737

`eq[1, gcd(2, A275735(n))]`
-/

namespace A255411.P11885957069049555737
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A275735 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A255411.P11885957069049555737

namespace A255411

/-- `eq[1, gcd(2, A275735(n))]` -/
def P11885957069049555737.Spec : Prop :=
  ∀ n, (P11885957069049555737.a n : ℤ) = A255411 n

end A255411

/-! ## A255411.P7753560232690437177

`filter[2*n, A275732(#)]`
-/

namespace A255411.P7753560232690437177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A275732 (f1 j) = 1) n)

end

end A255411.P7753560232690437177

namespace A255411

/-- `filter[2*n, A275732(#)]` -/
def P7753560232690437177.Spec : Prop :=
  ∀ n, (P7753560232690437177.a n : ℤ) = A255411 n

end A255411

/-! ## A255411.P3462987648431057319

`eq[1, A275735(val(A275735(n), 2))]`
-/

namespace A255411.P3462987648431057319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275735 (SequenceMachineLib.valuation (A275735 n).toNat 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255411.P3462987648431057319

namespace A255411

/-- `eq[1, A275735(val(A275735(n), 2))]` -/
def P3462987648431057319.Spec : Prop :=
  ∀ n, (P3462987648431057319.a n : ℤ) = A255411 n

end A255411

/-! ## A255411.P10488035555346364514

`A153880(n)+A225901(n)+n`
-/

namespace A255411.P10488035555346364514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153880 n + (A225901 n + (n : ℤ))

end

end A255411.P10488035555346364514

namespace A255411

/-- `A153880(n)+A225901(n)+n` -/
def P10488035555346364514.Spec : Prop :=
  ∀ n, P10488035555346364514.a n = A255411 n

/-- Found by the tactic `unfold_references`. -/
theorem P10488035555346364514.correct : P10488035555346364514.Spec := by
  intro n
  simp only [A255411, Nat.add_sub_cancel, A255411.P10488035555346364514.a, A255411.P7358390059741772426.f1, A255411.P7358390059741772426.f2, A255411.P7358390059741772426.a, A153880, A153880.P3482003210963129646.f1, A153880.P3482003210963129646.a, A225901, A225901.P12643003353699511436.a, A275736, A275736.P7348986673966991856.a, A048675, A048675.P14660327672949980217.a, A073575, A073575.P7103665367580094078.a, A275732, A275732.P9609406429267290883.a, A007489, A007489.P15792115020538832421.a, A032742, A032742.P14489579072839730134.a, A055396, A055396.P17826085050628259744.a, A055881, A055881.P4336097059944731344.f1, A055881.P4336097059944731344.a, A276076, A276076.P9396357468648609114.a, A351950, A351950.P14265277843346123773.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A012245, A012245.P17842935697722237236.f2, A012245.P17842935697722237236.f1, A012245.P17842935697722237236.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A084558, A084558.P8374569854218058976.a, A099563, A099563.P5019841788924108469.f2, A099563.P5019841788924108469.f1, A099563.P5019841788924108469.f4, A099563.P5019841788924108469.f3, A099563.P5019841788924108469.a, A257687, A257687.P7012285749589745258.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A255411

/-! ## A255411.P4120345488621479553

`2*eq[A275964(2*n+1), A275964(2*n)]`
-/

namespace A255411.P4120345488621479553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275964 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275964 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A255411.P4120345488621479553

namespace A255411

/-- `2*eq[A275964(2*n+1), A275964(2*n)]` -/
def P4120345488621479553.Spec : Prop :=
  ∀ n, (P4120345488621479553.a n : ℤ) = A255411 n

end A255411

/-! ## A255411.P7410760348651731716

`2*lt[A275806(2*n), A275806(2*n+1)]`
-/

namespace A255411.P7410760348651731716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A255411.P7410760348651731716

namespace A255411

/-- `2*lt[A275806(2*n), A275806(2*n+1)]` -/
def P7410760348651731716.Spec : Prop :=
  ∀ n, (P7410760348651731716.a n : ℤ) = A255411 n

end A255411

/-! ## A255411.P3616001539035732540

`2*lt[A275948(2*n), A275948(2*n+1)]`
-/

namespace A255411.P3616001539035732540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275948 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275948 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A255411.P3616001539035732540

namespace A255411

/-- `2*lt[A275948(2*n), A275948(2*n+1)]` -/
def P3616001539035732540.Spec : Prop :=
  ∀ n, (P3616001539035732540.a n : ℤ) = A255411 n

end A255411

/-! ## A255411.P1220125841432103958

`A276008(A153880(n))+A153880(n)`
-/

namespace A255411.P1220125841432103958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276008 (A153880 n).toNat + A153880 n

end

end A255411.P1220125841432103958

namespace A255411

/-- `A276008(A153880(n))+A153880(n)` -/
def P1220125841432103958.Spec : Prop :=
  ∀ n, P1220125841432103958.a n = A255411 n

end A255411

/-! ## A255411.P2730710032692428215

`eq[A276008(n-A276008(n)), A276008(n)]`
-/

namespace A255411.P2730710032692428215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276008 ((n : ℤ) - A276008 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276008 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A255411.P2730710032692428215

namespace A255411

/-- `eq[A276008(n-A276008(n)), A276008(n)]` -/
def P2730710032692428215.Spec : Prop :=
  ∀ n, (P2730710032692428215.a n : ℤ) = A255411 n

end A255411

/-! ## A255411.P525795138650939915

`A276340(n)+A276339(n)`
-/

namespace A255411.P525795138650939915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276340 n + A276339 n

end

end A255411.P525795138650939915

namespace A255411

/-- `A276340(n)+A276339(n)` -/
def P525795138650939915.Spec : Prop :=
  ∀ n, P525795138650939915.a n = A255411 n

/-- Found by the tactic `unfold_references`. -/
theorem P525795138650939915.correct : P525795138650939915.Spec := by
  intro n
  simp only [A255411, Nat.add_sub_cancel, A255411.P525795138650939915.a, A255411.P7358390059741772426.f1, A255411.P7358390059741772426.f2, A255411.P7358390059741772426.a, A275736, A275736.P7348986673966991856.a, A276339, A276339.P8389849700195051495.a, A276340, A276340.P17923522238240683380.a, A048675, A048675.P14660327672949980217.a, A275732, A275732.P9609406429267290883.a, A276335, A276335.P15166719328689184583.a, A276338, A276338.P9826211691135543646.a, A001563, A001563.P7265670906522758193.a, A032742, A032742.P14489579072839730134.a, A055396, A055396.P17826085050628259744.a, A258198, A258198.P3671799635765980442.f2, A258198.P3671799635765980442.f1, A258198.P3671799635765980442.a, A276076, A276076.P9396357468648609114.a, A276333, A276333.P18269729420904722039.a, A276334, A276334.P11358793277567212277.a, A351950, A351950.P14265277843346123773.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A084558, A084558.P8374569854218058976.a, A099563, A099563.P5019841788924108469.f2, A099563.P5019841788924108469.f1, A099563.P5019841788924108469.f4, A099563.P5019841788924108469.f3, A099563.P5019841788924108469.a, A257687, A257687.P7012285749589745258.a, A258199, A258199.P11271598400530484643.a, A276328, A276328.P17138736636189603986.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A255411

/-! ## A255411.P16815661279719728449

`A153880(n)+A275836(A273667(n))+n`
-/

namespace A255411.P16815661279719728449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153880 n + (A275836 (A273667 n).toNat + (n : ℤ))

end

end A255411.P16815661279719728449

namespace A255411

/-- `A153880(n)+A275836(A273667(n))+n` -/
def P16815661279719728449.Spec : Prop :=
  ∀ n, P16815661279719728449.a n = A255411 n

end A255411

/-! ## A255411.P5702270825723345092

`comp[A256450(n)]`
-/

namespace A255411.P5702270825723345092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256450 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A255411.P5702270825723345092

namespace A255411

/-- `comp[A256450(n)]` -/
def P5702270825723345092.Spec : Prop :=
  ∀ n, (P5702270825723345092.a n : ℤ) = A255411 n

end A255411

/-! ## A255411.P5030441602391893152

`fo[A257684(n)]`
-/

namespace A255411.P5030441602391893152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257684 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A255411.P5030441602391893152

namespace A255411

/-- `fo[A257684(n)]` -/
def P5030441602391893152.Spec : Prop :=
  ∀ n, (P5030441602391893152.a n : ℤ) = A255411 n

end A255411

/-! ## A255411.P5135274320718309364

`fo[A257685(n)]`
-/

namespace A255411.P5135274320718309364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257685 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A255411.P5135274320718309364

namespace A255411

/-- `fo[A257685(n)]` -/
def P5135274320718309364.Spec : Prop :=
  ∀ n, (P5135274320718309364.a n : ℤ) = A255411 n

end A255411

/-! ## A255411.P15828860987782820120

`eq[0, A257081(n)]`
-/

namespace A255411.P15828860987782820120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257081 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255411.P15828860987782820120

namespace A255411

/-- `eq[0, A257081(n)]` -/
def P15828860987782820120.Spec : Prop :=
  ∀ n, (P15828860987782820120.a n : ℤ) = A255411 n

end A255411

/-! ## A255411.P14729413743434710732

`eq[0, A257261(n)]`
-/

namespace A255411.P14729413743434710732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257261 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255411.P14729413743434710732

namespace A255411

/-- `eq[0, A257261(n)]` -/
def P14729413743434710732.Spec : Prop :=
  ∀ n, (P14729413743434710732.a n : ℤ) = A255411 n

end A255411

/-! ## A255411.P2534577310507961149

`eq[0, A257511(n)]`
-/

namespace A255411.P2534577310507961149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257511 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255411.P2534577310507961149

namespace A255411

/-- `eq[0, A257511(n)]` -/
def P2534577310507961149.Spec : Prop :=
  ∀ n, (P2534577310507961149.a n : ℤ) = A255411 n

end A255411

/-! ## A255411.P3009923769160725635

`eq[0, A257680(n)]`
-/

namespace A255411.P3009923769160725635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257680 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255411.P3009923769160725635

namespace A255411

/-- `eq[0, A257680(n)]` -/
def P3009923769160725635.Spec : Prop :=
  ∀ n, (P3009923769160725635.a n : ℤ) = A255411 n

end A255411

/-!
# A255412: a(n) = A000203(A255334(n)).

The programs for A255412, there is no canonical definition to state claims against.
-/

/-! ## A255412.P18381516129661439579

`A000203(A255334(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255412.P18381516129661439579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A255334 (n + 1)).toNat

end

end A255412.P18381516129661439579

/-! ## A255412.P10006336018683672559

`A000203(A255423(n+1))`
-/

namespace A255412.P10006336018683672559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A255423 (n + 1)).toNat

end

end A255412.P10006336018683672559

/-! ## A255412.P9773240646142800349

`∑{d}[A255334(n+1), #]`
-/

namespace A255412.P9773240646142800349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255334 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A255412.P9773240646142800349

/-! ## A255412.P15086634757473189897

`∑{d}[A255424(n+1)*A255425(n+1), #]`
-/

namespace A255412.P15086634757473189897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255424 (n + 1) * A255425 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A255412.P15086634757473189897

/-! ## A255412.P3691060559730156957

`∑{d}[A255423(n+1)*A255425(n+1)/A255426(n+1), #]`
-/

namespace A255412.P3691060559730156957
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255423 (n + 1) * A255425 (n + 1) : ℚ) / (A255426 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A255412.P3691060559730156957

/-! ## A255412.P13431620746608323736

`∑{d}[A255423(n+1), #]`
-/

namespace A255412.P13431620746608323736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255423 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A255412.P13431620746608323736

/-! ## A255412.P10972148769311112317

`∑{d}[A255424(n+1)*A255426(n+1), #]`
-/

namespace A255412.P10972148769311112317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255424 (n + 1) * A255426 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A255412.P10972148769311112317

/-!
# A255413: a(n) = 15*n - 11 + (n mod 2). Row 3 of Ludic array A255127.

The programs for A255413, the canonical program `A255413.P3784071912138322477` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255413 has offset 1).

The definition of A255413 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `15*(n+1)-11+(n+1)%2` (program `A255413.P3784071912138322477`, by `A255413.P3784071912138322477.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A255413.P1469307394512403246

`a(n-2)+30` with `a(0)=5, a(1)=19`
-/

namespace A255413.P1469307394512403246
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 19] fun n a =>
  a (n - 2) + 30

end

end A255413.P1469307394512403246

namespace A255413

/-- `a(n-2)+30` -/
def P1469307394512403246.Spec : Prop :=
  ∀ n, (P1469307394512403246.a n : ℤ) = A255413 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1469307394512403246.correct : P1469307394512403246.Spec := by
  sequence_tactic Tactics.keepers_merged [A255413] [A255413.P1469307394512403246.a, A255413.P3784071912138322477.a] []

end A255413

/-! ## A255413.P2962138980438528803

`ogf((5+14x+11x^2)/(1-x-x^2+x^3))`
-/

namespace A255413.P2962138980438528803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 14, 11] [1, -1, -1, 1] n

end

end A255413.P2962138980438528803

namespace A255413

/-- `ogf((5+14x+11x^2)/(1-x-x^2+x^3))` -/
def P2962138980438528803.Spec : Prop :=
  ∀ n, P2962138980438528803.a n = A255413 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2962138980438528803.correct : P2962138980438528803.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255413, Nat.add_sub_cancel, A255413.P2962138980438528803.a, A255413.P3784071912138322477.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A255413

/-! ## A255413.P3784071912138322477

`15*(n+1)-11+(n+1)%2`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A255413

/-- `15*(n+1)-11+(n+1)%2` -/
def P3784071912138322477.Spec : Prop :=
  ∀ n, P3784071912138322477.a n = A255413 (n + 1)

theorem P3784071912138322477.correct : P3784071912138322477.Spec := by
  intro n
  simp only [A255413, Nat.add_sub_cancel]

end A255413

/-! ## A255413.P10290665075367475781

`A007310(5*(n+1)-3)`
-/

namespace A255413.P10290665075367475781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007310 (5 * (n + 1) - 3)

end

end A255413.P10290665075367475781

namespace A255413

/-- `A007310(5*(n+1)-3)` -/
def P10290665075367475781.Spec : Prop :=
  ∀ n, P10290665075367475781.a n = A255413 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10290665075367475781.correct : P10290665075367475781.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255413] [A255413.P10290665075367475781.a, A255413.P3784071912138322477.a] [A007310, A007310.P9946423629536973135.a]

end A255413

/-! ## A255413.P5161569999431563850

`A255407(A084967(n+1))`
-/

namespace A255413.P5161569999431563850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255407 (A084967 (n + 1)).toNat

end

end A255413.P5161569999431563850

namespace A255413

/-- `A255407(A084967(n+1))` -/
def P5161569999431563850.Spec : Prop :=
  ∀ n, P5161569999431563850.a n = A255413 (n + 1)

end A255413

/-! ## A255413.P8384675729617557506

`A255407(5*A007310(n+1))`
-/

namespace A255413.P8384675729617557506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255407 (5 * A007310 (n + 1)).toNat

end

end A255413.P8384675729617557506

namespace A255413

/-- `A255407(5*A007310(n+1))` -/
def P8384675729617557506.Spec : Prop :=
  ∀ n, P8384675729617557506.a n = A255413 (n + 1)

end A255413

/-! ## A255413.P4437511571097264768

`or(1, 15*n+4)`
-/

namespace A255413.P4437511571097264768
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (15 * n + 4)

end

end A255413.P4437511571097264768

namespace A255413

/-- `or(1, 15*n+4)` -/
def P4437511571097264768.Spec : Prop :=
  ∀ n, (P4437511571097264768.a n : ℤ) = A255413 (n + 1)

end A255413

/-! ## A255413.P10579912362991618992

`∑[(-1)^n+15]-11`
-/

namespace A255413.P10579912362991618992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n + 15

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 11

end

end A255413.P10579912362991618992

namespace A255413

/-- `∑[(-1)^n+15]-11` -/
def P10579912362991618992.Spec : Prop :=
  ∀ n, P10579912362991618992.a n = A255413 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10579912362991618992.correct : P10579912362991618992.Spec := by
  sequence_tactic Tactics.keepers_merged [A255413] [A255413.P10579912362991618992.f1, A255413.P10579912362991618992.a, A255413.P3784071912138322477.a] []

end A255413

/-! ## A255413.P16329958796022791720

`∑[30-a(n-1)]` with `a(0)=5, a(1)=14`
-/

namespace A255413.P16329958796022791720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 14] fun n f1 =>
  30 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255413.P16329958796022791720

namespace A255413

/-- `∑[30-a(n-1)]` -/
def P16329958796022791720.Spec : Prop :=
  ∀ n, P16329958796022791720.a n = A255413 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16329958796022791720.correct : P16329958796022791720.Spec := by
  sequence_tactic Tactics.keepers_merged [A255413] [A255413.P16329958796022791720.f1, A255413.P16329958796022791720.a, A255413.P3784071912138322477.a] []

end A255413

/-! ## A255413.P6521883644645277263

`Δ[A152734(n)-A004526(n)]`
-/

namespace A255413.P6521883644645277263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152734 n - A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255413.P6521883644645277263

namespace A255413

/-- `Δ[A152734(n)-A004526(n)]` -/
def P6521883644645277263.Spec : Prop :=
  ∀ n, P6521883644645277263.a n = A255413 (n + 1)

end A255413

/-! ## A255413.P14112166269280094647

`Δ[A152734(n)-A008619(n)]`
-/

namespace A255413.P14112166269280094647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152734 n - A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255413.P14112166269280094647

namespace A255413

/-- `Δ[A152734(n)-A008619(n)]` -/
def P14112166269280094647.Spec : Prop :=
  ∀ n, P14112166269280094647.a n = A255413 (n + 1)

end A255413

/-! ## A255413.P16043784280428333566

`A269379(6*n+3)`
-/

namespace A255413.P16043784280428333566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269379 (6 * n + 3)

end

end A255413.P16043784280428333566

namespace A255413

/-- `A269379(6*n+3)` -/
def P16043784280428333566.Spec : Prop :=
  ∀ n, P16043784280428333566.a n = A255413 (n + 1)

end A255413

/-! ## A255413.P2764931025538728503

`A063093(3*n+2)`
-/

namespace A255413.P2764931025538728503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063093 (3 * n + 2)

end

end A255413.P2764931025538728503

namespace A255413

/-- `A063093(3*n+2)` -/
def P2764931025538728503.Spec : Prop :=
  ∀ n, P2764931025538728503.a n = A255413 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2764931025538728503.correct : P2764931025538728503.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255413] [A255413.P2764931025538728503.a, A255413.P3784071912138322477.a] [A063093, A063093.P2165217873853411307.a]

end A255413

/-! ## A255413.P14025559257157726543

`A063213(A193910(n+1))`
-/

namespace A255413.P14025559257157726543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063213 (A193910 (n + 1)).toNat

end

end A255413.P14025559257157726543

namespace A255413

/-- `A063213(A193910(n+1))` -/
def P14025559257157726543.Spec : Prop :=
  ∀ n, P14025559257157726543.a n = A255413 (n + 1)

end A255413

/-! ## A255413.P7586374876482154798

`A038179(A016885(n))`
-/

namespace A255413.P7586374876482154798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038179 (A016885 n).toNat

end

end A255413.P7586374876482154798

namespace A255413

/-- `A038179(A016885(n))` -/
def P7586374876482154798.Spec : Prop :=
  ∀ n, P7586374876482154798.a n = A255413 (n + 1)

end A255413

/-! ## A255413.P16109191663035117522

`A162698(A008587(n)+2)`
-/

namespace A255413.P16109191663035117522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162698 (A008587 n + 2).toNat

end

end A255413.P16109191663035117522

namespace A255413

/-- `A162698(A008587(n)+2)` -/
def P16109191663035117522.Spec : Prop :=
  ∀ n, P16109191663035117522.a n = A255413 (n + 1)

end A255413

/-! ## A255413.P14585038168596104077

`filter[A293481(3*n+1), A320106(#)]`
-/

namespace A255413.P14585038168596104077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293481 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A320106 (f1 j).toNat = 1) n)

end

end A255413.P14585038168596104077

namespace A255413

/-- `filter[A293481(3*n+1), A320106(#)]` -/
def P14585038168596104077.Spec : Prop :=
  ∀ n, P14585038168596104077.a n = A255413 (n + 1)

end A255413

/-! ## A255413.P4294770576564677829

`filter[A293481(3*n+1), A354354(#)]`
-/

namespace A255413.P4294770576564677829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293481 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354354 (f1 j).toNat = 1) n)

end

end A255413.P4294770576564677829

namespace A255413

/-- `filter[A293481(3*n+1), A354354(#)]` -/
def P4294770576564677829.Spec : Prop :=
  ∀ n, P4294770576564677829.a n = A255413 (n + 1)

end A255413

/-! ## A255413.P4262377554892056958

`filter[A293481(3*n+1), A373156(#)]`
-/

namespace A255413.P4262377554892056958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293481 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373156 (f1 j).toNat = 1) n)

end

end A255413.P4262377554892056958

namespace A255413

/-- `filter[A293481(3*n+1), A373156(#)]` -/
def P4262377554892056958.Spec : Prop :=
  ∀ n, P4262377554892056958.a n = A255413 (n + 1)

end A255413

/-! ## A255413.P8936407950806017956

`A269380(A255414(n+1))`
-/

namespace A255413.P8936407950806017956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269380 (A255414 (n + 1)).toNat

end

end A255413.P8936407950806017956

namespace A255413

/-- `A269380(A255414(n+1))` -/
def P8936407950806017956.Spec : Prop :=
  ∀ n, P8936407950806017956.a n = A255413 (n + 1)

end A255413

/-!
# A255414: Row 4 of Ludic array A255127.

The programs for A255414, the canonical program `A255414.P11268299228409009699` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255414 has offset 1).

The definition of A255414 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255414.P11268299228409009699

`a(n-8)+210` with `a(0)=7, a(1)=31, a(2)=59, a(3)=85, a(4)=113, a(5)=137, a(6)=163, a(7)=191`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A255414

/-- `a(n-8)+210` -/
def P11268299228409009699.Spec : Prop :=
  ∀ n, (P11268299228409009699.a n : ℤ) = A255414 (n + 1)

theorem P11268299228409009699.correct : P11268299228409009699.Spec := by
  intro n
  simp only [A255414, Nat.add_sub_cancel]

end A255414

/-! ## A255414.P12237860350293243956

`210*floor(n/8)+a(n%8)` with `a(0)=7, a(1)=31, a(2)=59, a(3)=85, a(4)=113, a(5)=137, a(6)=163, a(7)=191`
-/

namespace A255414.P12237860350293243956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 31, 59, 85, 113, 137, 163, 191] fun n a =>
  210 * ⌊(n : ℚ) / 8⌋ + a (n % 8)

end

end A255414.P12237860350293243956

namespace A255414

/-- `210*floor(n/8)+a(n%8)` -/
def P12237860350293243956.Spec : Prop :=
  ∀ n, P12237860350293243956.a n = A255414 (n + 1)

end A255414

/-! ## A255414.P17171637458137454905

`A255407(A084968(n+1))`
-/

namespace A255414.P17171637458137454905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255407 (A084968 (n + 1)).toNat

end

end A255414.P17171637458137454905

namespace A255414

/-- `A255407(A084968(n+1))` -/
def P17171637458137454905.Spec : Prop :=
  ∀ n, P17171637458137454905.a n = A255414 (n + 1)

end A255414

/-! ## A255414.P4639237836701597641

`A269379(A255413(n+1))`
-/

namespace A255414.P4639237836701597641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269379 (A255413 (n + 1)).toNat

end

end A255414.P4639237836701597641

namespace A255414

/-- `A269379(A255413(n+1))` -/
def P4639237836701597641.Spec : Prop :=
  ∀ n, P4639237836701597641.a n = A255414 (n + 1)

end A255414

/-! ## A255414.P17957896332918534098

`A260714(A016993(n))`
-/

namespace A255414.P17957896332918534098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260714 (A016993 n).toNat

end

end A255414.P17957896332918534098

namespace A255414

/-- `A260714(A016993(n))` -/
def P17957896332918534098.Spec : Prop :=
  ∀ n, P17957896332918534098.a n = A255414 (n + 1)

end A255414

/-! ## A255414.P9157085666330106122

`A269380(A255415(n+1))`
-/

namespace A255414.P9157085666330106122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269380 (A255415 (n + 1)).toNat

end

end A255414.P9157085666330106122

namespace A255414

/-- `A269380(A255415(n+1))` -/
def P9157085666330106122.Spec : Prop :=
  ∀ n, P9157085666330106122.a n = A255414 (n + 1)

end A255414

/-! ## A255414.P5782611179240974576

`eq[4, A260738(n+1)]+1`
-/

namespace A255414.P5782611179240974576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260738 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A255414.P5782611179240974576

namespace A255414

/-- `eq[4, A260738(n+1)]+1` -/
def P5782611179240974576.Spec : Prop :=
  ∀ n, (P5782611179240974576.a n : ℤ) = A255414 (n + 1)

end A255414

/-! ## A255414.P4861228084254718635

`A146308(A007310(A235933(6*n+1)))`
-/

namespace A255414.P4861228084254718635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146308 (A007310 (A235933 (6 * n + 1)).toNat).toNat

end

end A255414.P4861228084254718635

namespace A255414

/-- `A146308(A007310(A235933(6*n+1)))` -/
def P4861228084254718635.Spec : Prop :=
  ∀ n, P4861228084254718635.a n = A255414 (n + 1)

end A255414

/-! ## A255414.P706485211802494740

`A255129(∑[n+4]+4)`
-/

namespace A255414.P706485211802494740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255129 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A255414.P706485211802494740

namespace A255414

/-- `A255129(∑[n+4]+4)` -/
def P706485211802494740.Spec : Prop :=
  ∀ n, P706485211802494740.a n = A255414 (n + 1)

end A255414

/-! ## A255414.P14297255036043122757

`A255127(A167499(n+2))`
-/

namespace A255414.P14297255036043122757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255127 (A167499 (n + 2)).toNat

end

end A255414.P14297255036043122757

namespace A255414

/-- `A255127(A167499(n+2))` -/
def P14297255036043122757.Spec : Prop :=
  ∀ n, P14297255036043122757.a n = A255414 (n + 1)

end A255414

/-!
# A255415: Row 5 of Ludic array A255127.

The programs for A255415, the canonical program `A255415.P10854593652356887827` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255415 has offset 1).

The definition of A255415 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 910 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255415.P13890739391494853937

`A255407(A084969(n+1))`
-/

namespace A255415.P13890739391494853937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255407 (A084969 (n + 1)).toNat

end

end A255415.P13890739391494853937

namespace A255415

/-- `A255407(A084969(n+1))` -/
def P13890739391494853937.Spec : Prop :=
  ∀ n, P13890739391494853937.a n = A255415 (n + 1)

end A255415

/-! ## A255415.P5819807392916934473

`A269379(A255414(1+n))`
-/

namespace A255415.P5819807392916934473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269379 (A255414 (1 + n)).toNat

end

end A255415.P5819807392916934473

namespace A255415

/-- `A269379(A255414(1+n))` -/
def P5819807392916934473.Spec : Prop :=
  ∀ n, P5819807392916934473.a n = A255415 (n + 1)

end A255415

/-! ## A255415.P10854593652356887827

`A260715(11*n+1)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A255415

/-- `A260715(11*n+1)` -/
def P10854593652356887827.Spec : Prop :=
  ∀ n, P10854593652356887827.a n = A255415 (n + 1)

theorem P10854593652356887827.correct : P10854593652356887827.Spec := by
  intro n
  simp only [A255415, Nat.add_sub_cancel]

end A255415

/-! ## A255415.P16735894222970096300

`A269380(A255416(n+1))`
-/

namespace A255415.P16735894222970096300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269380 (A255416 (n + 1)).toNat

end

end A255415.P16735894222970096300

namespace A255415

/-- `A269380(A255416(n+1))` -/
def P16735894222970096300.Spec : Prop :=
  ∀ n, P16735894222970096300.a n = A255415 (n + 1)

end A255415

/-! ## A255415.P5608143469143245457

`A255129(∑[n+5]+7)`
-/

namespace A255415.P5608143469143245457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255129 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A255415.P5608143469143245457

namespace A255415

/-- `A255129(∑[n+5]+7)` -/
def P5608143469143245457.Spec : Prop :=
  ∀ n, P5608143469143245457.a n = A255415 (n + 1)

end A255415

/-! ## A255415.P1759544644490915786

`A255127(A000096(n+3)+7)`
-/

namespace A255415.P1759544644490915786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255127 (A000096 (n + 3) + 7).toNat

end

end A255415.P1759544644490915786

namespace A255415

/-- `A255127(A000096(n+3)+7)` -/
def P1759544644490915786.Spec : Prop :=
  ∀ n, P1759544644490915786.a n = A255415 (n + 1)

end A255415

/-!
# A255416: Row 6 of Ludic array A255127.

The programs for A255416, there is no canonical definition to state claims against.
-/

/-! ## A255416.P4290365174724791650

`A255407(A084970(n+1))`
-/

namespace A255416.P4290365174724791650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255407 (A084970 (n + 1)).toNat

end

end A255416.P4290365174724791650

/-! ## A255416.P14575958138062916485

`A269379(A255415(1+n))`
-/

namespace A255416.P14575958138062916485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269379 (A255415 (1 + n)).toNat

end

end A255416.P14575958138062916485

/-! ## A255416.P3115980917174370505

`A269380(A255417(n+1))`
-/

namespace A255416.P3115980917174370505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269380 (A255417 (n + 1)).toNat

end

end A255416.P3115980917174370505

/-! ## A255416.P12690452941387076892

`A255127(∑[n+5]+17)`
-/

namespace A255416.P12690452941387076892
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255127 (∑ j ∈ Finset.range (n + 1), f1 j + 17)

end

end A255416.P12690452941387076892

/-! ## A255416.P15471352064682897841

`A255129(A046691(n+4))`
-/

namespace A255416.P15471352064682897841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255129 (A046691 (n + 4)).toNat

end

end A255416.P15471352064682897841

/-!
# A255417: Row 7 of Ludic array A255127.

The programs for A255417, there is no canonical definition to state claims against.
-/

/-! ## A255417.P10180250470247771003

`A269379(A255416(n+1))`
-/

namespace A255417.P10180250470247771003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269379 (A255416 (n + 1)).toNat

end

end A255417.P10180250470247771003

/-! ## A255417.P4356756167186067109

`A269380(A255418(n+1))`
-/

namespace A255417.P4356756167186067109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269380 (A255418 (n + 1)).toNat

end

end A255417.P4356756167186067109

/-! ## A255417.P17799804749002374334

`A255129(A052905(n+4))`
-/

namespace A255417.P17799804749002374334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255129 (A052905 (n + 4)).toNat

end

end A255417.P17799804749002374334

/-! ## A255417.P13061802985653576204

`A255127(A000124(n+6)+7)`
-/

namespace A255417.P13061802985653576204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255127 (A000124 (n + 6) + 7).toNat

end

end A255417.P13061802985653576204

/-! ## A255417.P9015398802526293294

`A255407(A332799(n+1))`
-/

namespace A255417.P9015398802526293294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255407 (A332799 (n + 1)).toNat

end

end A255417.P9015398802526293294

/-!
# A255418: Row 8 of Ludic array A255127.

The programs for A255418, there is no canonical definition to state claims against.
-/

/-! ## A255418.P13830822996962969800

`A269379(A255417(n+1))`
-/

namespace A255418.P13830822996962969800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269379 (A255417 (n + 1)).toNat

end

end A255418.P13830822996962969800

/-! ## A255418.P1036467592548988800

`A269380(A255419(n+1))`
-/

namespace A255418.P1036467592548988800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269380 (A255419 (n + 1)).toNat

end

end A255418.P1036467592548988800

/-! ## A255418.P5213528775891234650

`A255129(A055999(n+5))`
-/

namespace A255418.P5213528775891234650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255129 (A055999 (n + 5)).toNat

end

end A255418.P5213528775891234650

/-! ## A255418.P17203710128054051684

`A255127(A152950(n+8)+6)`
-/

namespace A255418.P17203710128054051684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255127 (A152950 (n + 8) + 6).toNat

end

end A255418.P17203710128054051684

/-! ## A255418.P7641541820905241173

`A255407(A332798(n+1))`
-/

namespace A255418.P7641541820905241173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255407 (A332798 (n + 1)).toNat

end

end A255418.P7641541820905241173

/-!
# A255419: Row 9 of Ludic array A255127.

The programs for A255419, there is no canonical definition to state claims against.
-/

/-! ## A255419.P17313737715614897414

`A269379(A255418(1+n))`
-/

namespace A255419.P17313737715614897414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269379 (A255418 (1 + n)).toNat

end

end A255419.P17313737715614897414

/-! ## A255419.P9337235374808179180

`A255129(A055999(n+6)-1)`
-/

namespace A255419.P9337235374808179180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255129 (A055999 (n + 6) - 1).toNat

end

end A255419.P9337235374808179180

/-! ## A255419.P4398730827949601032

`A255127(A152950(n+9)+7)`
-/

namespace A255419.P4398730827949601032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255127 (A152950 (n + 9) + 7).toNat

end

end A255419.P4398730827949601032

/-! ## A255419.P259647360139599609

`A255407(A332797(n+1))`
-/

namespace A255419.P259647360139599609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255407 (A332797 (n + 1)).toNat

end

end A255419.P259647360139599609

/-! ## A255419.P7907546319565698664

`A302034(A269379(A269379(A255414(A255414(n+1)))))`
-/

namespace A255419.P7907546319565698664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302034 (A269379 (A269379 (A255414 (A255414 (n + 1)).toNat).toNat).toNat).toNat

end

end A255419.P7907546319565698664

/-!
# A255420: Ludic recurrence: Iterates of f(n) = A003309(n+1) starting from n=1.

The programs for A255420, there is no canonical definition to state claims against.
-/

/-! ## A255420.P15563994389393843737

`A003309(1+a(n-1))` with `a(0)=1`
-/

namespace A255420.P15563994389393843737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003309 (1 + a (n - 1)).toNat

end

end A255420.P15563994389393843737

/-! ## A255420.P5913736015549407973

`A255421(A007097(n))`
-/

namespace A255420.P5913736015549407973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255421 (A007097 n).toNat

end

end A255420.P5913736015549407973

/-! ## A255420.P5624131671352682042

`A237126(A000225(n+1))`
-/

namespace A255420.P5624131671352682042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237126 (A000225 (n + 1)).toNat

end

end A255420.P5624131671352682042

/-! ## A255420.P16059681880215533913

`A266637(A266418(∑[2^n]))`
-/

namespace A255420.P16059681880215533913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266637 (A266418 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A255420.P16059681880215533913

/-! ## A255420.P9994162954875355455

`record[A003309(1+T(n-2,k-1))]` with `a(0)=1`
-/

namespace A255420.P9994162954875355455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A003309 (1 + SequenceMachineLib.triUp2Left f1 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255420.P9994162954875355455

/-!
# A255421: Permutation of natural numbers: a(1) = 1, a(p_n) = ludic(1+a(n)), a(c_n) = nonludic(a(n)), where p_n = n-th prime, c_n = n-th composite number and ludic = A003309, nonludic = A192607.

The programs for A255421, there is no canonical definition to state claims against.
-/

/-! ## A255421.P5917400837807068991

`A237126(A246377(n+1))`
-/

namespace A255421.P5917400837807068991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237126 (A246377 (n + 1)).toNat

end

end A255421.P5917400837807068991

/-! ## A255421.P5774052684281619137

`fo[A255422(n+1)-1]+1`
-/

namespace A255421.P5774052684281619137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255422 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A255421.P5774052684281619137

/-! ## A255421.P9533294820824274888

`A257734(A257731(1+n))`
-/

namespace A255421.P9533294820824274888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257734 (A257731 (1 + n)).toNat

end

end A255421.P9533294820824274888

/-!
# A255422: Permutation of natural numbers: a(1) = 1 and for n > 1, if n is k-th ludic number larger than 1 [i.e., n = A003309(k+1)], a(n) = nthprime(a(k)), otherwise, when n is k-th nonludic number [i.e., n = A192607(k)], a(n) = nthcomposite(a(k)), where nthcomposite = A002808, nthprime = A000040.

The programs for A255422, there is no canonical definition to state claims against.
-/

/-! ## A255422.P14308861533166023751

`A246378(A237427(n+1))`
-/

namespace A255422.P14308861533166023751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246378 (A237427 (n + 1)).toNat

end

end A255422.P14308861533166023751

/-! ## A255422.P8286796676554145159

`fo[A255421(n+1)-1]+1`
-/

namespace A255422.P8286796676554145159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255421 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A255422.P8286796676554145159

/-! ## A255422.P13050223487451905617

`A257732(A257733(1+n))`
-/

namespace A255422.P13050223487451905617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257732 (A257733 (1 + n)).toNat

end

end A255422.P13050223487451905617

/-! ## A255422.P9626367767822185265

`A227413(A237427(A235491(n+1)))`
-/

namespace A255422.P9626367767822185265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227413 (A237427 (A235491 (n + 1)).toNat).toNat

end

end A255422.P9626367767822185265

/-!
# A255423: The least number k > A255334(n) for which A000203(k) = A000203(A255334(n)) and A007947(k) = A007947(A255334(n)), where A000203 gives the sum of divisors, and A007947 gives the squarefree kernel of n.

The programs for A255423, there is no canonical definition to state claims against.
-/

/-! ## A255423.P8038978156926969512

`A255424(n+1)*A255426(n+1)`
-/

namespace A255423.P8038978156926969512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255424 (n + 1) * A255426 (n + 1)

end

end A255423.P8038978156926969512

/-! ## A255423.P7371897932190999429

`A255334(n+1)/A255425(n+1)*A255426(n+1)`
-/

namespace A255423.P7371897932190999429
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255334 (n + 1) : ℚ) / (A255425 (n + 1) : ℚ) * (A255426 (n + 1) : ℚ)

end

end A255423.P7371897932190999429

/-! ## A255423.P18214855065294941503

`∏{p}[A255334(n+1)/2, #]*A255426(n+1)`
-/

namespace A255423.P18214855065294941503
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255334 (n + 1) : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, p : ℕ) : ℤ) * A255426 (n + 1)

end

end A255423.P18214855065294941503

/-! ## A255423.P7246394063600605244

`∏{p}[A255334(n+1), #]*A255426(n+1)`
-/

namespace A255423.P7246394063600605244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255334 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ) * A255426 (n + 1)

end

end A255423.P7246394063600605244

/-! ## A255423.P15633881778960706929

`A007947(A255334(n+1))*A255426(n+1)`
-/

namespace A255423.P15633881778960706929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A255334 (n + 1)).toNat * A255426 (n + 1)

end

end A255423.P15633881778960706929

/-!
# A255424: Squarefree kernel of A255334: a(n) = A007947(A255334(n)).

The programs for A255424, there is no canonical definition to state claims against.
-/

/-! ## A255424.P4022253898393911217

`A007947(A255334(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255424.P4022253898393911217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A255334 (n + 1)).toNat

end

end A255424.P4022253898393911217

/-! ## A255424.P17988526447962351296

`A007947(A255423(n+1))`
-/

namespace A255424.P17988526447962351296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A255423 (n + 1)).toNat

end

end A255424.P17988526447962351296

/-! ## A255424.P12917016217023251861

`A255334(n+1)/A255425(n+1)`
-/

namespace A255424.P12917016217023251861
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255334 (n + 1) : ℚ) / (A255425 (n + 1) : ℚ)

end

end A255424.P12917016217023251861

/-! ## A255424.P4227617128173115497

`A255423(n+1)/A255426(n+1)`
-/

namespace A255424.P4227617128173115497
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255423 (n + 1) : ℚ) / (A255426 (n + 1) : ℚ)

end

end A255424.P4227617128173115497

/-! ## A255424.P1693912952021427821

`∏{p}[A255334(1+n)/2, #]`
-/

namespace A255424.P1693912952021427821
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255334 (1 + n) : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, p

end

end A255424.P1693912952021427821

/-! ## A255424.P16909502342553585142

`∏{p}[A255334(n+1), #]`
-/

namespace A255424.P16909502342553585142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255334 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A255424.P16909502342553585142

/-! ## A255424.P529214183121539006

`∏{p}[A255423(n+1), #]`
-/

namespace A255424.P529214183121539006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255423 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A255424.P529214183121539006

/-!
# A255425: a(n) = A003557(A255334(n)) = A255334(n) / A255424(n).

The programs for A255425, there is no canonical definition to state claims against.
-/

/-! ## A255425.P15812649465333261391

`A255334(n+1)/A255424(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255425.P15812649465333261391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255334 (n + 1) : ℚ) / (A255424 (n + 1) : ℚ)

end

end A255425.P15812649465333261391

/-! ## A255425.P2544785728585904152

`A255334(n+1)/A255423(n+1)*A255426(n+1)`
-/

namespace A255425.P2544785728585904152
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255334 (n + 1) : ℚ) / (A255423 (n + 1) : ℚ) * (A255426 (n + 1) : ℚ)

end

end A255425.P2544785728585904152

/-! ## A255425.P17410763500324081269

`A255334(n+1)/A007947(∏{p}[A255334(n+1)/2, #])`
-/

namespace A255425.P17410763500324081269
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255334 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255334 (n + 1) : ℚ) / (A007947 (∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, p) : ℚ)

end

end A255425.P17410763500324081269

/-! ## A255425.P12194030923341259137

`A255334(n+1)/A007947(∏{p}[A255334(n+1), #])`
-/

namespace A255425.P12194030923341259137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255334 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255334 (n + 1) : ℚ) / (A007947 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p) : ℚ)

end

end A255425.P12194030923341259137

/-! ## A255425.P18266679222297641353

`A255334(n+1)/∏{p}[A255423(n+1), #]`
-/

namespace A255425.P18266679222297641353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255423 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255334 (n + 1) : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℚ)

end

end A255425.P18266679222297641353

/-! ## A255425.P13962792287071136919

`A255334(n+1)/A007947(A255334(n+1)/6)`
-/

namespace A255425.P13962792287071136919
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255334 (n + 1) : ℚ) / (A007947 (SequenceMachineLib.roundAway ((A255334 (n + 1) : ℚ) / 6)).toNat : ℚ)

end

end A255425.P13962792287071136919

/-!
# A255426: a(n) = A003557(A255423(n)) = A255423(n) / A255424(n).

The programs for A255426, there is no canonical definition to state claims against.
-/

/-! ## A255426.P17323442884429997155

`A255423(n+1)/A255424(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255426.P17323442884429997155
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255423 (n + 1) : ℚ) / (A255424 (n + 1) : ℚ)

end

end A255426.P17323442884429997155

/-! ## A255426.P840976495403088124

`A255423(n+1)/A255334(n+1)*A255425(n+1)`
-/

namespace A255426.P840976495403088124
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255423 (n + 1) : ℚ) / (A255334 (n + 1) : ℚ) * (A255425 (n + 1) : ℚ)

end

end A255426.P840976495403088124

/-! ## A255426.P14595203546356495968

`A255423(n+1)/A007947(A255334(n+1)/A255425(n+1))`
-/

namespace A255426.P14595203546356495968
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255423 (n + 1) : ℚ) / (A007947 (SequenceMachineLib.roundAway ((A255334 (n + 1) : ℚ) / (A255425 (n + 1) : ℚ))).toNat : ℚ)

end

end A255426.P14595203546356495968

/-! ## A255426.P16461231548296444956

`A255423(n+1)/∏{p}[A255334(n+1)/2, #]`
-/

namespace A255426.P16461231548296444956
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255334 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255423 (n + 1) : ℚ) / ((∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, p : ℕ) : ℚ)

end

end A255426.P16461231548296444956

/-! ## A255426.P15528461522083804433

`A255423(n+1)/∏{p}[A255334(n+1), #]`
-/

namespace A255426.P15528461522083804433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255334 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255423 (n + 1) : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℚ)

end

end A255426.P15528461522083804433

/-! ## A255426.P2881273793455130

`A255423(n+1)/A007947(A255334(n+1)/6)`
-/

namespace A255426.P2881273793455130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255423 (n + 1) : ℚ) / (A007947 (SequenceMachineLib.roundAway ((A255334 (n + 1) : ℚ) / 6)).toNat : ℚ)

end

end A255426.P2881273793455130

/-!
# A255427: a(n) = product of distinct terms of row n in triangle A255313.

The programs for A255427, there is no canonical definition to state claims against.
-/

/-! ## A255427.P17864058322390205758

`A275733(∑[A276075(2*n+3)])`
-/

namespace A255427.P17864058322390205758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276075 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275733 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A255427.P17864058322390205758

/-! ## A255427.P13206597143498181073

`A328571(∑[A276085(2*n+3)])`
-/

namespace A255427.P13206597143498181073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276085 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328571 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A255427.P13206597143498181073

/-! ## A255427.P4999537198258523111

`∏{p}[A337643(2*(n+2)), A026741(#)]`
-/

namespace A255427.P4999537198258523111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337643 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A026741 p

end

end A255427.P4999537198258523111

/-!
# A255428: Partial sums of A255283.

The programs for A255428, there is no canonical definition to state claims against.
-/

/-! ## A255428.P455269994520359777

`∑[A255283(n)]`
-/

namespace A255428.P455269994520359777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255283 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255428.P455269994520359777

/-! ## A255428.P14227824700206763412

`A255283(char[1]+n)+a(n-1)` with `a(0)=1`
-/

namespace A255428.P14227824700206763412
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A255283 ((if ∃ j, f1 j = n then 1 else 0) + n) + a (n - 1)

end

end A255428.P14227824700206763412

/-! ## A255428.P10288018490205626636

`round(A255283(2*n)+a(n-1))` with `a(0)=1`

`round` is left out, it is the identity on integers.
-/

namespace A255428.P10288018490205626636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A255283 (2 * n) + a (n - 1)

end

end A255428.P10288018490205626636

/-!
# A255429: Numbers with a prime number of nontrivial divisors.

The programs for A255429, there is no canonical definition to state claims against.
-/

/-! ## A255429.P86799610010192302

`eq[2, sqrt(a(A000005(n)-2))]` with `a(0)=16, a(1)=37`
-/

namespace A255429.P86799610010192302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℝ := SequenceMachineLib.rec [16, 37] fun n f2 =>
  Real.sqrt (f2 (A000005 n - 2).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) = f2 j) n

end

end A255429.P86799610010192302

/-! ## A255429.P3367266997221239189

`eq[1, a(A032741(n)-1)+1]` with `a(0)=-1, a(1)=2`
-/

namespace A255429.P3367266997221239189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1, 2] fun n f2 =>
  f2 (A032741 n - 1).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255429.P3367266997221239189

/-! ## A255429.P10119925639938095915

`lt[A173315(A032741(n)), 1]`
-/

namespace A255429.P10119925639938095915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173315 (A032741 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A255429.P10119925639938095915

/-! ## A255429.P3812914496092687710

`eq[4, A096436(A145154(n))]`
-/

namespace A255429.P3812914496092687710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096436 (A145154 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255429.P3812914496092687710

/-! ## A255429.P18384946181326951263

`eq[5, A314376(a(A070824(n)))]` with `a(0)=0, a(1)=2`
-/

namespace A255429.P18384946181326951263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f2 =>
  A314376 (f2 (A070824 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255429.P18384946181326951263

/-! ## A255429.P4872787493258858815

`eq[1, A032741(A070824(n+1))]+1`
-/

namespace A255429.P4872787493258858815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A070824 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A255429.P4872787493258858815

/-! ## A255429.P10278829489983345871

`eq[2, A000924(A000005(n+1))]+1`
-/

namespace A255429.P10278829489983345871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000924 (A000005 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A255429.P10278829489983345871

/-! ## A255429.P17620204381368354013

`eq[2, A000005(A264440(n+1))]+1`
-/

namespace A255429.P17620204381368354013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A264440 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A255429.P17620204381368354013

/-! ## A255429.P3033733087126118095

`∪[A063734(n+1), A130763(n+1)]`
-/

namespace A255429.P3033733087126118095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063734 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130763 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A255429.P3033733087126118095

/-! ## A255429.P7999927633186092865

`∪[A030513(n+1), A326709(n+1)]`
-/

namespace A255429.P7999927633186092865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326709 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A255429.P7999927633186092865

/-!
# A255430: Natural numbers n, not multiples of 10, such that n and n^2 lack the digit 1 in their decimal expansions.

The programs for A255430, there is no canonical definition to state claims against.
-/

/-! ## A255430.P11688036347547360336

`lt[A268643(n+1), char[A255398(n+1)]]`
-/

namespace A255430.P11688036347547360336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268643 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255398 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A255430.P11688036347547360336

/-! ## A255430.P6957790873320249331

`lt[A268643(n+1), char[eq[0, A086009(n)]]]`
-/

namespace A255430.P6957790873320249331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268643 (n + 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f5 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086009 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f4 j : ℤ) = f5 j) n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A255430.P6957790873320249331

/-! ## A255430.P438815039652449877

`eq[A261794(n+1)², A261794(n²)]`
-/

namespace A255430.P438815039652449877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261794 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261794 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A255430.P438815039652449877

/-! ## A255430.P4215065892826807768

`eq[0, A268643(n+1)+A268643(n²)]`
-/

namespace A255430.P4215065892826807768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268643 (n + 1) + A268643 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255430.P4215065892826807768

/-!
# A255432: Expansion of e.g.f. sqrt(1-x^2) * exp(x*(1+arctanh(x))).

The programs for A255432, there is no canonical definition to state claims against.
-/

/-! ## A255432.P13033139023729729704

`A218875(a(n-1)+2*n)` with `a(0)=1, a(1)=1`
-/

namespace A255432.P13033139023729729704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A218875 (a (n - 1) + (2 * n : ℤ)).toNat

end

end A255432.P13033139023729729704

/-! ## A255432.P8257473545561044322

`A172307(A148291(n))`
-/

namespace A255432.P8257473545561044322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172307 (A148291 n).toNat

end

end A255432.P8257473545561044322

/-! ## A255432.P1248846395704658477

`A344296(A079580(n))`
-/

namespace A255432.P1248846395704658477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344296 (A079580 n).toNat

end

end A255432.P1248846395704658477

/-!
# A255433: a(n) = Product_{k=0..n} (k^3+1).

The programs for A255433, there is no canonical definition to state claims against.
-/

/-! ## A255433.P414883930421318151

`∏[1+n^3]`
-/

namespace A255433.P414883930421318151
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A255433.P414883930421318151

/-! ## A255433.P2045017899052764222

`(1+n^3)*a(n-1)` with `a(0)=1`
-/

namespace A255433.P2045017899052764222
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (1 + n ^ 3) * a (n - 1)

end

end A255433.P2045017899052764222

/-! ## A255433.P13087764515086191197

`a(n-1)*(n*n²+1)` with `a(0)=1`
-/

namespace A255433.P13087764515086191197
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * (n * n ^ 2 + 1)

end

end A255433.P13087764515086191197

/-! ## A255433.P6071762777876048497

`(n+1)!*∏[(1-n)²+n]`
-/

namespace A255433.P6071762777876048497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A255433.P6071762777876048497

/-! ## A255433.P17097027838396944081

`(n*n*n+1)*floor(a(n-1))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A255433.P17097027838396944081
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n * n * n + 1) * a (n - 1)

end

end A255433.P17097027838396944081

/-!
# A255434: Product_{k=0..n} (k^4+1).

The programs for A255434, there is no canonical definition to state claims against.
-/

/-! ## A255434.P8584315180034296877

`∏[1+n^4]`
-/

namespace A255434.P8584315180034296877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n ^ 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A255434.P8584315180034296877

/-! ## A255434.P7265431435921217130

`(1+n^4)*a(n-1)` with `a(0)=1`
-/

namespace A255434.P7265431435921217130
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (1 + n ^ 4) * a (n - 1)

end

end A255434.P7265431435921217130

/-! ## A255434.P1940245324414222064

`floor((n²²+1)*a(n-1))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A255434.P1940245324414222064
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ((n ^ 2) ^ 2 + 1) * a (n - 1)

end

end A255434.P1940245324414222064

/-! ## A255434.P16725110740141290053

`ceil((n²²+1)*a(n-1))` with `a(0)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A255434.P16725110740141290053
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ((n ^ 2) ^ 2 + 1) * a (n - 1)

end

end A255434.P16725110740141290053

/-! ## A255434.P13205693358250345504

`round((n²²+1)*a(n-1))` with `a(0)=1`

`round` is left out, it is the identity on integers.
-/

namespace A255434.P13205693358250345504
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ((n ^ 2) ^ 2 + 1) * a (n - 1)

end

end A255434.P13205693358250345504

/-!
# A255435: Product_{k=0..n} (k^5 + 1).

The programs for A255435, there is no canonical definition to state claims against.
-/

/-! ## A255435.P1317414664620804326

`∏[1+n^5]`
-/

namespace A255435.P1317414664620804326
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n ^ 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A255435.P1317414664620804326

/-! ## A255435.P2908166846267040175

`∏[sqrt(∑{#}[1, C(n, #)^5])]²`
-/

namespace A255435.P2908166846267040175
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((∑ k ∈ Finset.range (f2 n + 1), Nat.choose n k ^ 5 : ℕ) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A255435.P2908166846267040175

/-! ## A255435.P11132491073663461703

`(1+n^5)*a(n-1)` with `a(0)=1`
-/

namespace A255435.P11132491073663461703
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (1 + n ^ 5) * a (n - 1)

end

end A255435.P11132491073663461703

/-! ## A255435.P10209256421113005572

`a(n-1)+a(n-1)/n^(-5)` with `a(0)=1`
-/

namespace A255435.P10209256421113005572
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + a (n - 1) / (n : ℚ) ^ (-5 : ℤ)

end

end A255435.P10209256421113005572

/-! ## A255435.P9980242924464074899

`a(n-1)+n*a(n-1)*n²²` with `a(0)=1`
-/

namespace A255435.P9980242924464074899
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + n * a (n - 1) * (n ^ 2) ^ 2

end

end A255435.P9980242924464074899

/-!
# A255436: Number of distinct, connected, order-n subgraphs of the infinite knight graph.

The programs for A255436, there is no canonical definition to state claims against.
-/

/-! ## A255436.P9159999269996442946

`A323349(n)+∑[A244235(n)]`
-/

namespace A255436.P9159999269996442946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244235 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323349 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255436.P9159999269996442946

/-! ## A255436.P39486104091492293

`A050613(n)+A001435(n+1)`
-/

namespace A255436.P39486104091492293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050613 n + A001435 (n + 1)

end

end A255436.P39486104091492293

/-! ## A255436.P11805167910712554297

`A212421(n)-A196025(n+1)`
-/

namespace A255436.P11805167910712554297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212421 n - A196025 (n + 1)

end

end A255436.P11805167910712554297

/-! ## A255436.P16588135017343862320

`A330759(∑[n+1])+A022553(n)`
-/

namespace A255436.P16588135017343862320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330759 (∑ j ∈ Finset.range (n + 1), f1 j) + A022553 n

end

end A255436.P16588135017343862320

/-!
# A255437: In positive integers: replace k^2 with the first k odd numbers.

The programs for A255437, there is no canonical definition to state claims against.
-/

/-! ## A255437.P9501649466306786001

`A255507(n)+a(n-1)` with `a(0)=1`
-/

namespace A255437.P9501649466306786001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A255507 n + a (n - 1)

end

end A255437.P9501649466306786001

/-! ## A255437.P1009413620639995173

`∑[A255507(floor(n*n/(n+1))+1)]`
-/

namespace A255437.P1009413620639995173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255507 (⌊(n : ℚ) * ((n : ℚ) / (n + 1 : ℚ))⌋ + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255437.P1009413620639995173

/-! ## A255437.P3517723790649191516

`∑[A255507(n+1)]+1-A255507(n+1)`
-/

namespace A255437.P3517723790649191516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255507 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A255507 (n + 1))

end

end A255437.P3517723790649191516

/-! ## A255437.P14204673300436786742

`Δ[A255508(n+1)]-A255507(n+1)`
-/

namespace A255437.P14204673300436786742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255508 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A255507 (n + 1)

end

end A255437.P14204673300436786742

/-! ## A255437.P1074483068060299651

`A255508(n+2)-(A255508(n+1)+A255507(n+1))`
-/

namespace A255437.P1074483068060299651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255508 (n + 2) - (A255508 (n + 1) + A255507 (n + 1))

end

end A255437.P1074483068060299651

/-!
# A255440: Number of ordered pairs of permutation functions on n elements satisfying f(g(g(g(x)))) = g(g(g(f(x)))).

The programs for A255440, there is no canonical definition to state claims against.
-/

/-! ## A255440.P12212627413922288941

`A000142(n)*A232218(A028310(n))`
-/

namespace A255440.P12212627413922288941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A232218 (A028310 n).toNat

end

end A255440.P12212627413922288941

/-! ## A255440.P15290682126065453302

`A140067(A316371(n))`
-/

namespace A255440.P15290682126065453302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140067 (A316371 n).toNat

end

end A255440.P15290682126065453302

/-!
# A255441: Carmichael numbers of the form (60k+41)*(90k+61)*(150k+101), where 60k+41, 90k+61 and 150k+101 are all primes.

The programs for A255441, there is no canonical definition to state claims against.
-/

/-! ## A255441.P10069917340103557905

`A083876(A333891(n)+A002146(n))`
-/

namespace A255441.P10069917340103557905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083876 (A333891 n + A002146 n).toNat

end

end A255441.P10069917340103557905

/-!
# A255442: a(n) = A255304(2^n-1).

The programs for A255442, the canonical program `A255442.P2349189798211441979` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255442 has offset 0).

The definition of A255442 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255442.P18182129016165961873

`ogf((1+2x-3x^2)/(1-3x-3x^2+9x^3))`
-/

namespace A255442.P18182129016165961873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -3] [1, -3, -3, 9] n

end

end A255442.P18182129016165961873

namespace A255442

/-- `ogf((1+2x-3x^2)/(1-3x-3x^2+9x^3))` -/
def P18182129016165961873.Spec : Prop :=
  ∀ n, P18182129016165961873.a n = A255442 n

/-- Found by the tactic `generating_function`. -/
theorem P18182129016165961873.correct : P18182129016165961873.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255442, Nat.add_sub_cancel, A255442.P18182129016165961873.a, A255442.P2349189798211441979.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A255442

/-! ## A255442.P2349189798211441979

`3*a(n-1)+3*a(n-2)-9*a(n-3)` with `a(0)=1, a(1)=5, a(2)=15`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255442

/-- `3*a(n-1)+3*a(n-2)-9*a(n-3)` -/
def P2349189798211441979.Spec : Prop :=
  ∀ n, P2349189798211441979.a n = A255442 n

theorem P2349189798211441979.correct : P2349189798211441979.Spec := by
  intro n
  simp only [A255442]

end A255442

/-! ## A255442.P3044186334254308074

`A255304(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255442.P3044186334254308074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255304 (2 ^ n - 1)

end

end A255442.P3044186334254308074

namespace A255442

/-- `A255304(2^n-1)` -/
def P3044186334254308074.Spec : Prop :=
  ∀ n, P3044186334254308074.a n = A255442 n

end A255442

/-! ## A255442.P3274929581659050243

`Δ[3^n]-3^floor(n/2)`
-/

namespace A255442.P3274929581659050243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) - (3 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A255442.P3274929581659050243

namespace A255442

/-- `Δ[3^n]-3^floor(n/2)` -/
def P3274929581659050243.Spec : Prop :=
  ∀ n, P3274929581659050243.a n = (A255442 n : ℚ)

end A255442

/-! ## A255442.P17709544404635820198

`Δ[A032096(n+1)]`
-/

namespace A255442.P17709544404635820198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032096 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255442.P17709544404635820198

namespace A255442

/-- `Δ[A032096(n+1)]` -/
def P17709544404635820198.Spec : Prop :=
  ∀ n, P17709544404635820198.a n = A255442 n

end A255442

/-! ## A255442.P7145451414372804240

`Δ[3^n-A038754(n)]`
-/

namespace A255442.P7145451414372804240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - A038754 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255442.P7145451414372804240

namespace A255442

/-- `Δ[3^n-A038754(n)]` -/
def P7145451414372804240.Spec : Prop :=
  ∀ n, P7145451414372804240.a n = A255442 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7145451414372804240.correct : P7145451414372804240.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255442] [A255442.P7145451414372804240.f1, A255442.P7145451414372804240.a, A255442.P2349189798211441979.a] [A038754, A038754.P7116722868587840909.a]

end A255442

/-! ## A255442.P18295450503170933786

`Δ[A167762(n)+A001047(n)]`
-/

namespace A255442.P18295450503170933786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167762 n + A001047 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255442.P18295450503170933786

namespace A255442

/-- `Δ[A167762(n)+A001047(n)]` -/
def P18295450503170933786.Spec : Prop :=
  ∀ n, P18295450503170933786.a n = A255442 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18295450503170933786.correct : P18295450503170933786.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255442] [A255442.P18295450503170933786.f1, A255442.P18295450503170933786.a, A255442.P2349189798211441979.a] [A001047, A001047.P13659031121335709313.a, A167762, A167762.P16084922370431159347.a]

end A255442

/-! ## A255442.P8625671255914308141

`Δ[abs(A000244(n)-A038754(n))]`
-/

namespace A255442.P8625671255914308141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000244 n - A038754 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255442.P8625671255914308141

namespace A255442

/-- `Δ[abs(A000244(n)-A038754(n))]` -/
def P8625671255914308141.Spec : Prop :=
  ∀ n, P8625671255914308141.a n = A255442 n

end A255442

/-! ## A255442.P7439559155549424765

`Δ[A000244(n)-A062318(n+1)]`
-/

namespace A255442.P7439559155549424765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n - A062318 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255442.P7439559155549424765

namespace A255442

/-- `Δ[A000244(n)-A062318(n+1)]` -/
def P7439559155549424765.Spec : Prop :=
  ∀ n, P7439559155549424765.a n = A255442 n

end A255442

/-! ## A255442.P7918144601099605699

`Δ[A024023(n)-A062318(n+1)]`
-/

namespace A255442.P7918144601099605699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024023 n - A062318 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255442.P7918144601099605699

namespace A255442

/-- `Δ[A024023(n)-A062318(n+1)]` -/
def P7918144601099605699.Spec : Prop :=
  ∀ n, P7918144601099605699.a n = A255442 n

end A255442

/-! ## A255442.P1787756349305240812

`Δ[A024023(n)-A182522(n+1)]`
-/

namespace A255442.P1787756349305240812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024023 n - A182522 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255442.P1787756349305240812

namespace A255442

/-- `Δ[A024023(n)-A182522(n+1)]` -/
def P1787756349305240812.Spec : Prop :=
  ∀ n, P1787756349305240812.a n = A255442 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1787756349305240812.correct : P1787756349305240812.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255442] [A255442.P1787756349305240812.f1, A255442.P1787756349305240812.a, A255442.P2349189798211441979.a] [A024023, A024023.P3457506902639293536.a, A182522, A182522.P14682687547002529594.a]

end A255442

/-! ## A255442.P4143073634374953055

`Δ[A168607(n)-A060647(n)/2]`
-/

namespace A255442.P4143073634374953055
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A168607 n : ℚ) - (A060647 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255442.P4143073634374953055

namespace A255442

/-- `Δ[A168607(n)-A060647(n)/2]` -/
def P4143073634374953055.Spec : Prop :=
  ∀ n, P4143073634374953055.a n = (A255442 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4143073634374953055.correct : P4143073634374953055.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255442] [A255442.P4143073634374953055.f1, A255442.P4143073634374953055.a, A255442.P2349189798211441979.a] [A060647, A060647.P3350534032327216351.a, A168607, A168607.P9034026260611557504.a]

end A255442

/-! ## A255442.P14701460898534589344

`Δ[A168610(n)-A060647(n)/2]`
-/

namespace A255442.P14701460898534589344
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A168610 n : ℚ) - (A060647 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255442.P14701460898534589344

namespace A255442

/-- `Δ[A168610(n)-A060647(n)/2]` -/
def P14701460898534589344.Spec : Prop :=
  ∀ n, P14701460898534589344.a n = (A255442 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14701460898534589344.correct : P14701460898534589344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255442] [A255442.P14701460898534589344.f1, A255442.P14701460898534589344.a, A255442.P2349189798211441979.a] [A060647, A060647.P3350534032327216351.a, A168610, A168610.P14704023943450790163.a]

end A255442

/-! ## A255442.P8547366600686127060

`Δ[A168607(n)-A117862(n)/2]`
-/

namespace A255442.P8547366600686127060
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A168607 n : ℚ) - (A117862 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255442.P8547366600686127060

namespace A255442

/-- `Δ[A168607(n)-A117862(n)/2]` -/
def P8547366600686127060.Spec : Prop :=
  ∀ n, P8547366600686127060.a n = (A255442 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8547366600686127060.correct : P8547366600686127060.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255442] [A255442.P8547366600686127060.f1, A255442.P8547366600686127060.a, A255442.P2349189798211441979.a] [A117862, A117862.P11480622739178208132.a, A168607, A168607.P9034026260611557504.a]

end A255442

/-! ## A255442.P11927087704480011246

`Δ[A038754(2*n)-A062318(n+1)]`
-/

namespace A255442.P11927087704480011246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 (2 * n) - A062318 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255442.P11927087704480011246

namespace A255442

/-- `Δ[A038754(2*n)-A062318(n+1)]` -/
def P11927087704480011246.Spec : Prop :=
  ∀ n, P11927087704480011246.a n = A255442 n

end A255442

/-! ## A255442.P3694711863440793970

`Δ[A182522(2*n+1)-A182522(n+1)]`
-/

namespace A255442.P3694711863440793970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182522 (2 * n + 1) - A182522 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255442.P3694711863440793970

namespace A255442

/-- `Δ[A182522(2*n+1)-A182522(n+1)]` -/
def P3694711863440793970.Spec : Prop :=
  ∀ n, P3694711863440793970.a n = A255442 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3694711863440793970.correct : P3694711863440793970.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255442] [A255442.P3694711863440793970.f1, A255442.P3694711863440793970.a, A255442.P2349189798211441979.a] [A182522, A182522.P14682687547002529594.a]

end A255442

/-!
# A255443: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 147 when started with a single ON cell.

The programs for A255443, the canonical program `A255443.P14078850946046943659` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255443 has offset 0).

The definition of A255443 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255443.P14078850946046943659

`∏{e}[A278222(n), A255444(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A255443

/-- `∏{e}[A278222(n), A255444(#)]` -/
def P14078850946046943659.Spec : Prop :=
  ∀ n, P14078850946046943659.a n = A255443 n

theorem P14078850946046943659.correct : P14078850946046943659.Spec := by
  intro n
  simp only [A255443]

end A255443

/-! ## A255443.P15723831494984688776

`∏{e}[A250246(A252753(n)), A255444(#)]`
-/

namespace A255443.P15723831494984688776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250246 (A252753 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A255444 (Nat.factorization (f1 n).natAbs p)

end

end A255443.P15723831494984688776

namespace A255443

/-- `∏{e}[A250246(A252753(n)), A255444(#)]` -/
def P15723831494984688776.Spec : Prop :=
  ∀ n, P15723831494984688776.a n = A255443 n

end A255443

/-! ## A255443.P15128582566087394389

`or(A008437(A002998(n)), A255454(n))`
-/

namespace A255443.P15128582566087394389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A008437 (A002998 n).toNat) (A255454 n)

end

end A255443.P15128582566087394389

namespace A255443

/-- `or(A008437(A002998(n)), A255454(n))` -/
def P15128582566087394389.Spec : Prop :=
  ∀ n, P15128582566087394389.a n = A255443 n

end A255443

/-! ## A255443.P16850928628286005858

`or(A147334(A060632(n)), A255454(n))`
-/

namespace A255443.P16850928628286005858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A147334 (A060632 n).toNat) (A255454 n)

end

end A255443.P16850928628286005858

namespace A255443

/-- `or(A147334(A060632(n)), A255454(n))` -/
def P16850928628286005858.Spec : Prop :=
  ∀ n, P16850928628286005858.a n = A255443 n

end A255443

/-! ## A255443.P14228241051997205814

`or(A008437(A000043(n+1)), A255454(n))`
-/

namespace A255443.P14228241051997205814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A008437 (A000043 (n + 1)).toNat) (A255454 n)

end

end A255443.P14228241051997205814

namespace A255443

/-- `or(A008437(A000043(n+1)), A255454(n))` -/
def P14228241051997205814.Spec : Prop :=
  ∀ n, P14228241051997205814.a n = A255443 n

end A255443

/-!
# A255444: A255443(2^n-1).

The programs for A255444, the canonical program `A255444.P5334079191317672509` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255444 has offset 0).

The definition of A255444 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255444.P5334079191317672509

`ogf((1+x-2x^2+7x^4-3x^5-2x^6-2x^7)/(1-4x-x^2+8x^3+7x^4-26x^5+11x^6+14x^7+2x^8-4x^9))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255444

/-- `ogf((1+x-2x^2+7x^4-3x^5-2x^6-2x^7)/(1-4x-x^2+8x^3+7x^4-26x^5+11x^6+14x^7+2x^8-4x^9))` -/
def P5334079191317672509.Spec : Prop :=
  ∀ n, P5334079191317672509.a n = A255444 n

theorem P5334079191317672509.correct : P5334079191317672509.Spec := by
  intro n
  simp only [A255444]

end A255444

/-! ## A255444.P16217199539363644771

`A255443(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255444.P16217199539363644771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255443 (2 ^ n - 1)

end

end A255444.P16217199539363644771

namespace A255444

/-- `A255443(2^n-1)` -/
def P16217199539363644771.Spec : Prop :=
  ∀ n, P16217199539363644771.a n = A255444 n

end A255444

/-! ## A255444.P4760029005666090520

`record[A255443(n)/A003963(n+1)]`
-/

namespace A255444.P4760029005666090520
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255443 n : ℚ) / (A003963 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255444.P4760029005666090520

namespace A255444

/-- `record[A255443(n)/A003963(n+1)]` -/
def P4760029005666090520.Spec : Prop :=
  ∀ n, P4760029005666090520.a n = (A255444 n : ℚ)

end A255444

/-!
# A255445: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 037 when started with a single ON cell.

The programs for A255445, the canonical program `A255445.P15327031489863029675` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255445 has offset 0).

The definition of A255445 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255445.P15327031489863029675

`∏{e}[A278222(n), A001834(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A255445

/-- `∏{e}[A278222(n), A001834(#)]` -/
def P15327031489863029675.Spec : Prop :=
  ∀ n, P15327031489863029675.a n = A255445 n

theorem P15327031489863029675.correct : P15327031489863029675.Spec := by
  intro n
  simp only [A255445]

end A255445

/-! ## A255445.P11218116806197638391

`∏{e}[A278222(n), A108412(2*#)]`
-/

namespace A255445.P11218116806197638391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A108412 (2 * Nat.factorization (f1 n).natAbs p)

end

end A255445.P11218116806197638391

namespace A255445

/-- `∏{e}[A278222(n), A108412(2*#)]` -/
def P11218116806197638391.Spec : Prop :=
  ∀ n, P11218116806197638391.a n = A255445 n

end A255445

/-! ## A255445.P14351695970885955040

`∏{e}[A005940(1+n), A001834(#)]`
-/

namespace A255445.P14351695970885955040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A001834 (Nat.factorization (f1 n).natAbs p)

end

end A255445.P14351695970885955040

namespace A255445

/-- `∏{e}[A005940(1+n), A001834(#)]` -/
def P14351695970885955040.Spec : Prop :=
  ∀ n, P14351695970885955040.a n = A255445 n

end A255445

/-! ## A255445.P12607437921747645310

`∏{e}[A005940(n+1), A108412(2*#)]`
-/

namespace A255445.P12607437921747645310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A108412 (2 * Nat.factorization (f1 n).natAbs p)

end

end A255445.P12607437921747645310

namespace A255445

/-- `∏{e}[A005940(n+1), A108412(2*#)]` -/
def P12607437921747645310.Spec : Prop :=
  ∀ n, P12607437921747645310.a n = A255445 n

end A255445

/-! ## A255445.P370997834175268815

`∏{e}[A332815(n), A001834(#)]`
-/

namespace A255445.P370997834175268815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332815 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A001834 (Nat.factorization (f1 n).natAbs p)

end

end A255445.P370997834175268815

namespace A255445

/-- `∏{e}[A332815(n), A001834(#)]` -/
def P370997834175268815.Spec : Prop :=
  ∀ n, P370997834175268815.a n = A255445 n

end A255445

/-! ## A255445.P12043110404870151892

`∏{e}[A332815(n), A108412(2*#)]`
-/

namespace A255445.P12043110404870151892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332815 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A108412 (2 * Nat.factorization (f1 n).natAbs p)

end

end A255445.P12043110404870151892

namespace A255445

/-- `∏{e}[A332815(n), A108412(2*#)]` -/
def P12043110404870151892.Spec : Prop :=
  ∀ n, P12043110404870151892.a n = A255445 n

end A255445

/-! ## A255445.P2929014566394047162

`∏{e}[A278222(n)², A108412(#)]`
-/

namespace A255445.P2929014566394047162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278222 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A108412 (Nat.factorization (f1 n).natAbs p)

end

end A255445.P2929014566394047162

namespace A255445

/-- `∏{e}[A278222(n)², A108412(#)]` -/
def P2929014566394047162.Spec : Prop :=
  ∀ n, P2929014566394047162.a n = A255445 n

end A255445

/-! ## A255445.P18232200734523832477

`∏{e}[A005940(n+1)², A108412(#)]`
-/

namespace A255445.P18232200734523832477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A108412 (Nat.factorization (f1 n).natAbs p)

end

end A255445.P18232200734523832477

namespace A255445

/-- `∏{e}[A005940(n+1)², A108412(#)]` -/
def P18232200734523832477.Spec : Prop :=
  ∀ n, P18232200734523832477.a n = A255445 n

end A255445

/-! ## A255445.P5068826621488208773

`∏{e}[A332815(n)², A108412(#)]`
-/

namespace A255445.P5068826621488208773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332815 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A108412 (Nat.factorization (f1 n).natAbs p)

end

end A255445.P5068826621488208773

namespace A255445

/-- `∏{e}[A332815(n)², A108412(#)]` -/
def P5068826621488208773.Spec : Prop :=
  ∀ n, P5068826621488208773.a n = A255445 n

end A255445

/-!
# A255446: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 165 when started with a single ON cell.

The programs for A255446, the canonical program `A255446.P13137385809506024139` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255446 has offset 0).

The definition of A255446 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255446.P13137385809506024139

`∏{e}[A278222(n), A255447(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A255446

/-- `∏{e}[A278222(n), A255447(#)]` -/
def P13137385809506024139.Spec : Prop :=
  ∀ n, P13137385809506024139.a n = A255446 n

theorem P13137385809506024139.correct : P13137385809506024139.Spec := by
  intro n
  simp only [A255446]

end A255446

/-! ## A255446.P1419900671674029777

`∏{e}[A250246(A252753(n)), A255447(#)]`
-/

namespace A255446.P1419900671674029777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250246 (A252753 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A255447 (Nat.factorization (f1 n).natAbs p)

end

end A255446.P1419900671674029777

namespace A255446

/-- `∏{e}[A250246(A252753(n)), A255447(#)]` -/
def P1419900671674029777.Spec : Prop :=
  ∀ n, P1419900671674029777.a n = A255446 n

end A255446

/-! ## A255446.P1771211437891716948

`A255452(n)+A178798(A255304(n))`
-/

namespace A255446.P1771211437891716948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255452 n + A178798 (A255304 n).toNat

end

end A255446.P1771211437891716948

namespace A255446

/-- `A255452(n)+A178798(A255304(n))` -/
def P1771211437891716948.Spec : Prop :=
  ∀ n, P1771211437891716948.a n = A255446 n

end A255446

/-! ## A255446.P1914097945670364389

`or(A001222(A255466(n)²), A255452(n))`
-/

namespace A255446.P1914097945670364389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001222 (A255466 n ^ 2).toNat) (A255452 n)

end

end A255446.P1914097945670364389

namespace A255446

/-- `or(A001222(A255466(n)²), A255452(n))` -/
def P1914097945670364389.Spec : Prop :=
  ∀ n, P1914097945670364389.a n = A255446 n

end A255446

/-!
# A255447: A255446(2^n-1).

The programs for A255447, the canonical program `A255447.P16597378256993395491` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255447 has offset 0).

The definition of A255447 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255447.P16597378256993395491

`ogf((1+x-2x^2-x^3+x^4)/(1-4x-3x^2+19x^3-6x^4-11x^5))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255447

/-- `ogf((1+x-2x^2-x^3+x^4)/(1-4x-3x^2+19x^3-6x^4-11x^5))` -/
def P16597378256993395491.Spec : Prop :=
  ∀ n, P16597378256993395491.a n = A255447 n

theorem P16597378256993395491.correct : P16597378256993395491.Spec := by
  intro n
  simp only [A255447]

end A255447

/-! ## A255447.P15720010118822621105

`A255446(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255447.P15720010118822621105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255446 (2 ^ n - 1)

end

end A255447.P15720010118822621105

namespace A255447

/-- `A255446(2^n-1)` -/
def P15720010118822621105.Spec : Prop :=
  ∀ n, P15720010118822621105.a n = A255447 n

end A255447

/-!
# A255448: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 345 when started with a single ON cell.

The programs for A255448, there is no canonical definition to state claims against.
-/

/-! ## A255448.P16130485932512629107

`A255445(n*2^floor(2*n/3))`
-/

namespace A255448.P16130485932512629107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255445 (SequenceMachineLib.roundAway ((n : ℚ) * (2 : ℚ) ^ (⌊2 * ((n : ℚ) / 3)⌋ : ℤ))).toNat

end

end A255448.P16130485932512629107

/-! ## A255448.P17383800266412525942

`A118759(A255445(n))`
-/

namespace A255448.P17383800266412525942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 (A255445 n).toNat

end

end A255448.P17383800266412525942

/-! ## A255448.P8753485974642840184

`A000188(A255445(n)²)`
-/

namespace A255448.P8753485974642840184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (A255445 n ^ 2).toNat

end

end A255448.P8753485974642840184

/-! ## A255448.P8845403441422441011

`A000194(A255445(n)²)`
-/

namespace A255448.P8845403441422441011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A255445 n ^ 2).toNat

end

end A255448.P8845403441422441011

/-! ## A255448.P7197564438329524534

`A000196(A255445(n)²)`
-/

namespace A255448.P7197564438329524534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A255445 n ^ 2).toNat

end

end A255448.P7197564438329524534

/-!
# A255449: a(n) = A255448(2^n-1).

The programs for A255449, the canonical program `A255449.P14876289545977208972` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255449 has offset 0).

The definition of A255449 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255449.P14876289545977208972

`ogf((1-x-x^2-x^3-4x^4+6x^5)/(1-6x+10x^2-8x^3+15x^4-10x^5-10x^6))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255449

/-- `ogf((1-x-x^2-x^3-4x^4+6x^5)/(1-6x+10x^2-8x^3+15x^4-10x^5-10x^6))` -/
def P14876289545977208972.Spec : Prop :=
  ∀ n, P14876289545977208972.a n = A255449 n

theorem P14876289545977208972.correct : P14876289545977208972.Spec := by
  intro n
  simp only [A255449]

end A255449

/-! ## A255449.P4516508409641202084

`A255448(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255449.P4516508409641202084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255448 (2 ^ n - 1)

end

end A255449.P4516508409641202084

namespace A255449

/-- `A255448(2^n-1)` -/
def P4516508409641202084.Spec : Prop :=
  ∀ n, P4516508409641202084.a n = A255449 n

end A255449

/-! ## A255449.P247908901658575331

`record[A255448(∑{d}[n, #])]`
-/

namespace A255449.P247908901658575331
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255448 (∑ d ∈ Nat.divisors (f2 n), d)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255449.P247908901658575331

namespace A255449

/-- `record[A255448(∑{d}[n, #])]` -/
def P247908901658575331.Spec : Prop :=
  ∀ n, P247908901658575331.a n = A255449 n

end A255449

/-!
# A255450: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 166 when started with a single ON cell.

The programs for A255450, the canonical program `A255450.P4910769715099262548` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255450 has offset 0).

The definition of A255450 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255450.P4910769715099262548

`∏{e}[A278222(n), A255451(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A255450

/-- `∏{e}[A278222(n), A255451(#)]` -/
def P4910769715099262548.Spec : Prop :=
  ∀ n, P4910769715099262548.a n = A255450 n

theorem P4910769715099262548.correct : P4910769715099262548.Spec := by
  intro n
  simp only [A255450]

end A255450

/-! ## A255450.P13189305502646009428

`∏{e}[A332815(n), A255451(#)]`
-/

namespace A255450.P13189305502646009428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332815 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A255451 (Nat.factorization (f1 n).natAbs p)

end

end A255450.P13189305502646009428

namespace A255450

/-- `∏{e}[A332815(n), A255451(#)]` -/
def P13189305502646009428.Spec : Prop :=
  ∀ n, P13189305502646009428.a n = A255450 n

end A255450

/-! ## A255450.P17367245885807240931

`A071053(A001196(n)*A102376(n))`
-/

namespace A255450.P17367245885807240931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071053 (A001196 n * A102376 n).toNat

end

end A255450.P17367245885807240931

namespace A255450

/-- `A071053(A001196(n)*A102376(n))` -/
def P17367245885807240931.Spec : Prop :=
  ∀ n, P17367245885807240931.a n = A255450 n

end A255450

/-!
# A255451: A255450(2^n-1).

The programs for A255451, the canonical program `A255451.P2453735481888993677` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255451 has offset 0).

The definition of A255451 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255451.P2453735481888993677

`ogf((1+x)/(1-4x-x^2+4x^3+8x^4))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255451

/-- `ogf((1+x)/(1-4x-x^2+4x^3+8x^4))` -/
def P2453735481888993677.Spec : Prop :=
  ∀ n, P2453735481888993677.a n = A255451 n

theorem P2453735481888993677.correct : P2453735481888993677.Spec := by
  intro n
  simp only [A255451]

end A255451

/-! ## A255451.P16640783171960142441

`A255450(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255451.P16640783171960142441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255450 (2 ^ n - 1)

end

end A255451.P16640783171960142441

namespace A255451

/-- `A255450(2^n-1)` -/
def P16640783171960142441.Spec : Prop :=
  ∀ n, P16640783171960142441.a n = A255451 n

end A255451

/-! ## A255451.P10653174678408402828

`record[A255450(A006068(n))]`
-/

namespace A255451.P10653174678408402828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255450 (A006068 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255451.P10653174678408402828

namespace A255451

/-- `record[A255450(A006068(n))]` -/
def P10653174678408402828.Spec : Prop :=
  ∀ n, P10653174678408402828.a n = A255451 n

end A255451

/-! ## A255451.P6121355964616564286

`record[A255450(n)/A284118(n+1)]`
-/

namespace A255451.P6121355964616564286
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255450 n : ℚ) / (A284118 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255451.P6121355964616564286

namespace A255451

/-- `record[A255450(n)/A284118(n+1)]` -/
def P6121355964616564286.Spec : Prop :=
  ∀ n, P6121355964616564286.a n = (A255451 n : ℚ)

end A255451

/-! ## A255451.P11877015782516685129

`record[A255450(∑{d}[n+1, #%or(1, #)])]`
-/

namespace A255451.P11877015782516685129
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255450 (∑ d ∈ Nat.divisors (f2 n), d % Nat.lor 1 d)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255451.P11877015782516685129

namespace A255451

/-- `record[A255450(∑{d}[n+1, #%or(1, #)])]` -/
def P11877015782516685129.Spec : Prop :=
  ∀ n, P11877015782516685129.a n = A255451 n

end A255451

/-!
# A255452: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 156 when started with a single ON cell.

The programs for A255452, there is no canonical definition to state claims against.
-/

/-! ## A255452.P17092822211426724750

`A255446(n)-A178798(A255304(n))`
-/

namespace A255452.P17092822211426724750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255446 n - A178798 (A255304 n).toNat

end

end A255452.P17092822211426724750

/-! ## A255452.P5366513928045942795

`and(A004273(A126646(n)), A255446(n))`
-/

namespace A255452.P5366513928045942795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004273 (A126646 n).toNat) (A255446 n)

end

end A255452.P5366513928045942795

/-!
# A255453: A255452(2^n-1).

The programs for A255453, the canonical program `A255453.P879052137709755456` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255453 has offset 0).

The definition of A255453 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255453.P879052137709755456

`ogf((1-x+2x^2-4x^3)/(1-6x+11x^2-10x^3+4x^4))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255453

/-- `ogf((1-x+2x^2-4x^3)/(1-6x+11x^2-10x^3+4x^4))` -/
def P879052137709755456.Spec : Prop :=
  ∀ n, P879052137709755456.a n = A255453 n

theorem P879052137709755456.correct : P879052137709755456.Spec := by
  intro n
  simp only [A255453]

end A255453

/-! ## A255453.P11422726605911227697

`A255452(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255453.P11422726605911227697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255452 (2 ^ n - 1)

end

end A255453.P11422726605911227697

namespace A255453

/-- `A255452(2^n-1)` -/
def P11422726605911227697.Spec : Prop :=
  ∀ n, P11422726605911227697.a n = A255453 n

end A255453

/-!
# A255454: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 153 when started with a single ON cell.

The programs for A255454, the canonical program `A255454.P9329062244078296308` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255454 has offset 0).

The definition of A255454 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255454.P9329062244078296308

`∏{e}[A278222(n), A255455(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A255454

/-- `∏{e}[A278222(n), A255455(#)]` -/
def P9329062244078296308.Spec : Prop :=
  ∀ n, P9329062244078296308.a n = A255454 n

theorem P9329062244078296308.correct : P9329062244078296308.Spec := by
  intro n
  simp only [A255454]

end A255454

/-! ## A255454.P8068702643366855613

`∏{e}[A332815(n), A255455(#)]`
-/

namespace A255454.P8068702643366855613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332815 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A255455 (Nat.factorization (f1 n).natAbs p)

end

end A255454.P8068702643366855613

namespace A255454

/-- `∏{e}[A332815(n), A255455(#)]` -/
def P8068702643366855613.Spec : Prop :=
  ∀ n, P8068702643366855613.a n = A255454 n

end A255454

/-!
# A255455: A255454(2^n-1).

The programs for A255455, the canonical program `A255455.P17666407858744021579` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255455 has offset 0).

The definition of A255455 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255455.P17666407858744021579

`ogf((1-x-5x^2+9x^3-12x^4+14x^5-4x^6+8x^7)/(1-6x+6x^2+20x^3-51x^4+56x^5-46x^6+20x^7-8x^8))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255455

/-- `ogf((1-x-5x^2+9x^3-12x^4+14x^5-4x^6+8x^7)/(1-6x+6x^2+20x^3-51x^4+56x^5-46x^6+20x^7-8x^8))` -/
def P17666407858744021579.Spec : Prop :=
  ∀ n, P17666407858744021579.a n = A255455 n

theorem P17666407858744021579.correct : P17666407858744021579.Spec := by
  intro n
  simp only [A255455]

end A255455

/-! ## A255455.P18035973033764269609

`A255454(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255455.P18035973033764269609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255454 (2 ^ n - 1)

end

end A255455.P18035973033764269609

namespace A255455

/-- `A255454(2^n-1)` -/
def P18035973033764269609.Spec : Prop :=
  ∀ n, P18035973033764269609.a n = A255455 n

end A255455

/-! ## A255455.P144575149113755257

`record[A255454(A243354(n+1))]`
-/

namespace A255455.P144575149113755257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255454 (A243354 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255455.P144575149113755257

namespace A255455

/-- `record[A255454(A243354(n+1))]` -/
def P144575149113755257.Spec : Prop :=
  ∀ n, P144575149113755257.a n = A255455 n

end A255455

/-! ## A255455.P8320513033456520948

`record[A255454(∑{d}[n, #])]`
-/

namespace A255455.P8320513033456520948
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255454 (∑ d ∈ Nat.divisors (f2 n), d)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255455.P8320513033456520948

namespace A255455

/-- `record[A255454(∑{d}[n, #])]` -/
def P8320513033456520948.Spec : Prop :=
  ∀ n, P8320513033456520948.a n = A255455 n

end A255455

/-!
# A255457: a(n) = A255456(2^n-1).

The programs for A255457, the canonical program `A255457.P18207000809737181176` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255457 has offset 0).

The definition of A255457 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255457.P10592753201414024692

`ogf((1-2x^2+2x^3-x^4)/(1-5x+24x^3-15x^4-17x^5))`
-/

namespace A255457.P10592753201414024692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 2, -1] [1, -5, 0, 24, -15, -17] n

end

end A255457.P10592753201414024692

namespace A255457

/-- `ogf((1-2x^2+2x^3-x^4)/(1-5x+24x^3-15x^4-17x^5))` -/
def P10592753201414024692.Spec : Prop :=
  ∀ n, P10592753201414024692.a n = A255457 n

/-- Found by the tactic `generating_function`. -/
theorem P10592753201414024692.correct : P10592753201414024692.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255457, Nat.add_sub_cancel, A255457.P10592753201414024692.a, A255457.P18207000809737181176.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A255457

/-! ## A255457.P18207000809737181176

`5*a(n-1)-24*a(n-3)+15*a(n-4)+17*a(n-5)` with `a(0)=1, a(1)=5, a(2)=23, a(3)=93, a(4)=359`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255457

/-- `5*a(n-1)-24*a(n-3)+15*a(n-4)+17*a(n-5)` -/
def P18207000809737181176.Spec : Prop :=
  ∀ n, P18207000809737181176.a n = A255457 n

theorem P18207000809737181176.correct : P18207000809737181176.Spec := by
  intro n
  simp only [A255457]

end A255457

/-! ## A255457.P13203604975409242866

`A255456(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255457.P13203604975409242866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255456 (2 ^ n - 1)

end

end A255457.P13203604975409242866

namespace A255457

/-- `A255456(2^n-1)` -/
def P13203604975409242866.Spec : Prop :=
  ∀ n, P13203604975409242866.a n = A255457 n

end A255457

/-! ## A255457.P3257211518872217917

`record[A255456(A297172(n+1))]`
-/

namespace A255457.P3257211518872217917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255456 (A297172 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255457.P3257211518872217917

namespace A255457

/-- `record[A255456(A297172(n+1))]` -/
def P3257211518872217917.Spec : Prop :=
  ∀ n, P3257211518872217917.a n = A255457 n

end A255457

/-! ## A255457.P7292865768036649076

`record[gcd(A051626(n+1), A255456(n))]`
-/

namespace A255457.P7292865768036649076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A051626 (n + 1)) (A255456 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255457.P7292865768036649076

namespace A255457

/-- `record[gcd(A051626(n+1), A255456(n))]` -/
def P7292865768036649076.Spec : Prop :=
  ∀ n, (P7292865768036649076.a n : ℤ) = A255457 n

end A255457

/-!
# A255458: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 255 when started with a single ON cell.

The programs for A255458, the canonical program `A255458.P9682255118928481286` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255458 has offset 0).

The definition of A255458 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255458.P9682255118928481286

`∏{e}[A278222(n), A255459(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A255458

/-- `∏{e}[A278222(n), A255459(#)]` -/
def P9682255118928481286.Spec : Prop :=
  ∀ n, P9682255118928481286.a n = A255458 n

theorem P9682255118928481286.correct : P9682255118928481286.Spec := by
  intro n
  simp only [A255458]

end A255458

/-! ## A255458.P14235862067686124287

`∏{e}[A005940(n+1), A255459(#)]`
-/

namespace A255458.P14235862067686124287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A255459 (Nat.factorization (f1 n).natAbs p)

end

end A255458.P14235862067686124287

namespace A255458

/-- `∏{e}[A005940(n+1), A255459(#)]` -/
def P14235862067686124287.Spec : Prop :=
  ∀ n, P14235862067686124287.a n = A255458 n

end A255458

/-! ## A255458.P8695472533113353608

`∏{e}[A250246(A252753(n)), A255459(#)]`
-/

namespace A255458.P8695472533113353608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250246 (A252753 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A255459 (Nat.factorization (f1 n).natAbs p)

end

end A255458.P8695472533113353608

namespace A255458

/-- `∏{e}[A250246(A252753(n)), A255459(#)]` -/
def P8695472533113353608.Spec : Prop :=
  ∀ n, P8695472533113353608.a n = A255458 n

end A255458

/-! ## A255458.P8809912686639429174

`A047449(A102376(n)%A260377(n+1))`
-/

namespace A255458.P8809912686639429174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047449 (Int.tmod (A102376 n) (A260377 (n + 1))).toNat

end

end A255458.P8809912686639429174

namespace A255458

/-- `A047449(A102376(n)%A260377(n+1))` -/
def P8809912686639429174.Spec : Prop :=
  ∀ n, P8809912686639429174.a n = A255458 n

end A255458

/-!
# A255459: a(n) = A255458(2^n-1).

The programs for A255459, the canonical program `A255459.P9954296886225926394` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255459 has offset 0).

The definition of A255459 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255459.P18136562518720275780

`ogf((1-x+6x^2)/(1-6x+11x^2-6x^3))`
-/

namespace A255459.P18136562518720275780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 6] [1, -6, 11, -6] n

end

end A255459.P18136562518720275780

namespace A255459

/-- `ogf((1-x+6x^2)/(1-6x+11x^2-6x^3))` -/
def P18136562518720275780.Spec : Prop :=
  ∀ n, P18136562518720275780.a n = A255459 n

/-- Found by the tactic `generating_function`. -/
theorem P18136562518720275780.correct : P18136562518720275780.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255459, Nat.add_sub_cancel, A255459.P18136562518720275780.a, A255459.P9954296886225926394.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A255459

/-! ## A255459.P9954296886225926394

`3-2^(3+n)+2*3^(1+n)`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255459

/-- `3-2^(3+n)+2*3^(1+n)` -/
def P9954296886225926394.Spec : Prop :=
  ∀ n, P9954296886225926394.a n = A255459 n

theorem P9954296886225926394.correct : P9954296886225926394.Spec := by
  intro n
  simp only [A255459]

end A255459

/-! ## A255459.P2279784021992217455

`6*a(n-1)-11*a(n-2)+6*a(n-3)` with `a(0)=1, a(1)=5, a(2)=25`
-/

namespace A255459.P2279784021992217455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 25] fun n a =>
  6 * a (n - 1) - 11 * a (n - 2) + 6 * a (n - 3)

end

end A255459.P2279784021992217455

namespace A255459

/-- `6*a(n-1)-11*a(n-2)+6*a(n-3)` -/
def P2279784021992217455.Spec : Prop :=
  ∀ n, P2279784021992217455.a n = A255459 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2279784021992217455.correct : P2279784021992217455.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A255459, Nat.add_sub_cancel, A255459.P2279784021992217455.a, A255459.P9954296886225926394.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A255459, Nat.add_sub_cancel, A255459.P2279784021992217455.a, A255459.P9954296886225926394.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A255459

/-! ## A255459.P15301504683433626126

`A255458(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255459.P15301504683433626126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255458 (2 ^ n - 1)

end

end A255459.P15301504683433626126

namespace A255459

/-- `A255458(2^n-1)` -/
def P15301504683433626126.Spec : Prop :=
  ∀ n, P15301504683433626126.a n = A255459 n

end A255459

/-! ## A255459.P6340051077693884762

`∑[ogf((1-x+6x^2)/(1-5x+6x^2))]`
-/

namespace A255459.P6340051077693884762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 6] [1, -5, 6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255459.P6340051077693884762

namespace A255459

/-- `∑[ogf((1-x+6x^2)/(1-5x+6x^2))]` -/
def P6340051077693884762.Spec : Prop :=
  ∀ n, P6340051077693884762.a n = A255459 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P6340051077693884762.correct : P6340051077693884762.Spec := by
  sequence_tactic Tactics.offset_window_closers [A255459] [A255459.P6340051077693884762.f1, A255459.P6340051077693884762.a, A255459.P9954296886225926394.a] []

end A255459

/-! ## A255459.P270714436027740369

`∑[lcm(4, 3^n-2^n)]+1`
-/

namespace A255459.P270714436027740369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 ((3 ^ n : ℤ) - (2 ^ n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A255459.P270714436027740369

namespace A255459

/-- `∑[lcm(4, 3^n-2^n)]+1` -/
def P270714436027740369.Spec : Prop :=
  ∀ n, (P270714436027740369.a n : ℤ) = A255459 n

end A255459

/-! ## A255459.P4294602563100573083

`or(1, ∑[4*(3^n-2^n)])`
-/

namespace A255459.P4294602563100573083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((3 ^ n : ℤ) - (2 ^ n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A255459.P4294602563100573083

namespace A255459

/-- `or(1, ∑[4*(3^n-2^n)])` -/
def P4294602563100573083.Spec : Prop :=
  ∀ n, P4294602563100573083.a n = A255459 n

end A255459

/-! ## A255459.P13169288108605287951

`xor(1, ∑[4*(3^n-2^n)])`
-/

namespace A255459.P13169288108605287951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((3 ^ n : ℤ) - (2 ^ n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A255459.P13169288108605287951

namespace A255459

/-- `xor(1, ∑[4*(3^n-2^n)])` -/
def P13169288108605287951.Spec : Prop :=
  ∀ n, P13169288108605287951.a n = A255459 n

end A255459

/-! ## A255459.P13837471195000062091

`2*(a(n-1)+3^n)-3` with `a(0)=1`
-/

namespace A255459.P13837471195000062091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) + (3 ^ n : ℤ)) - 3

end

end A255459.P13837471195000062091

namespace A255459

/-- `2*(a(n-1)+3^n)-3` -/
def P13837471195000062091.Spec : Prop :=
  ∀ n, P13837471195000062091.a n = A255459 n

/-- Found by the tactic `recursion_induction`. -/
theorem P13837471195000062091.correct : P13837471195000062091.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A255459, Nat.add_sub_cancel, A255459.P13837471195000062091.a, A255459.P9954296886225926394.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A255459, Nat.add_sub_cancel, A255459.P13837471195000062091.a, A255459.P9954296886225926394.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A255459

/-! ## A255459.P6707645900309226043

`∑[(4*(3^n-2^n))^ceil(sin(n)²)]`
-/

namespace A255459.P6707645900309226043
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * ((3 ^ n : ℤ) - (2 ^ n : ℤ)) : ℚ) ^ (⌈Real.sin (n : ℝ) ^ 2⌉ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255459.P6707645900309226043

namespace A255459

/-- `∑[(4*(3^n-2^n))^ceil(sin(n)²)]` -/
def P6707645900309226043.Spec : Prop :=
  ∀ n, P6707645900309226043.a n = (A255459 n : ℚ)

end A255459

/-! ## A255459.P4177000916335897838

`A366058(n)-a(n-1)` with `a(0)=1`
-/

namespace A255459.P4177000916335897838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A366058 n - a (n - 1)

end

end A255459.P4177000916335897838

namespace A255459

/-- `A366058(n)-a(n-1)` -/
def P4177000916335897838.Spec : Prop :=
  ∀ n, P4177000916335897838.a n = A255459 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P4177000916335897838.correct : P4177000916335897838.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A255459] [A255459.P4177000916335897838.a, A255459.P9954296886225926394.a] [A366058, A366058.P15991970352664156073.f1, A366058.P15991970352664156073.a]

end A255459

/-! ## A255459.P14208434482691037677

`Δ[∑[2*A101052(n)]-n]`
-/

namespace A255459.P14208434482691037677
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A101052 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255459.P14208434482691037677

namespace A255459

/-- `Δ[∑[2*A101052(n)]-n]` -/
def P14208434482691037677.Spec : Prop :=
  ∀ n, P14208434482691037677.a n = A255459 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14208434482691037677.correct : P14208434482691037677.Spec := by
  sequence_tactic Tactics.window7_closers_references [A255459] [A255459.P14208434482691037677.f2, A255459.P14208434482691037677.f1, A255459.P14208434482691037677.a, A255459.P9954296886225926394.a] [A101052, A101052.P18135241430881834357.a]

end A255459

/-! ## A255459.P11306592949623929689

`∑[A145563(n)+A000007(n)]`
-/

namespace A255459.P11306592949623929689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145563 n + A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255459.P11306592949623929689

namespace A255459

/-- `∑[A145563(n)+A000007(n)]` -/
def P11306592949623929689.Spec : Prop :=
  ∀ n, P11306592949623929689.a n = A255459 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11306592949623929689.correct : P11306592949623929689.Spec := by
  sequence_tactic Tactics.window7_closers_references [A255459] [A255459.P11306592949623929689.f1, A255459.P11306592949623929689.a, A255459.P9954296886225926394.a] [A000007, A000007.P6599383543502402472.a, A145563, A145563.P10240226980197790091.a]

end A255459

/-! ## A255459.P14233368590070787218

`∑[A166060(n)-A131572(2*n)]`
-/

namespace A255459.P14233368590070787218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166060 n - A131572 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255459.P14233368590070787218

namespace A255459

/-- `∑[A166060(n)-A131572(2*n)]` -/
def P14233368590070787218.Spec : Prop :=
  ∀ n, P14233368590070787218.a n = A255459 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14233368590070787218.correct : P14233368590070787218.Spec := by
  sequence_tactic Tactics.window7_closers_references [A255459] [A255459.P14233368590070787218.f1, A255459.P14233368590070787218.a, A255459.P9954296886225926394.a] [A131572, A131572.P9577111679709135137.a, A166060, A166060.P1727466123413902011.a]

end A255459

/-! ## A255459.P11597928889589565366

`∑[A169650(n+1)-A020639(3*A007693(n+1))]`
-/

namespace A255459.P11597928889589565366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169650 (n + 1) - A020639 (3 * A007693 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255459.P11597928889589565366

namespace A255459

/-- `∑[A169650(n+1)-A020639(3*A007693(n+1))]` -/
def P11597928889589565366.Spec : Prop :=
  ∀ n, P11597928889589565366.a n = A255459 n

end A255459

/-!
# A255460: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 517 when started with a single ON cell.

The programs for A255460, there is no canonical definition to state claims against.
-/

/-! ## A255460.P7132067474309312721

`A253069(n)+A113302(A255466(n))`
-/

namespace A255460.P7132067474309312721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253069 n + A113302 (A255466 n).toNat

end

end A255460.P7132067474309312721

/-! ## A255460.P2233092368709152591

`A253069(n)+A061858(A072345(n))`
-/

namespace A255460.P2233092368709152591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253069 n + A061858 (A072345 n).toNat

end

end A255460.P2233092368709152591

/-!
# A255461: A255460(2^n-1).

The programs for A255461, the canonical program `A255461.P11560234655549399790` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255461 has offset 0).

The definition of A255461 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255461.P11560234655549399790

`ogf((1+x-5x^2-3x^3+4x^4+6x^5-4x^6)/(1-5x+3x^2+7x^3-6x^5+8x^7))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255461

/-- `ogf((1+x-5x^2-3x^3+4x^4+6x^5-4x^6)/(1-5x+3x^2+7x^3-6x^5+8x^7))` -/
def P11560234655549399790.Spec : Prop :=
  ∀ n, P11560234655549399790.a n = A255461 n

theorem P11560234655549399790.correct : P11560234655549399790.Spec := by
  intro n
  simp only [A255461]

end A255461

/-! ## A255461.P4161717682107380898

`A255460(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255461.P4161717682107380898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255460 (2 ^ n - 1)

end

end A255461.P4161717682107380898

namespace A255461

/-- `A255460(2^n-1)` -/
def P4161717682107380898.Spec : Prop :=
  ∀ n, P4161717682107380898.a n = A255461 n

end A255461

/-! ## A255461.P10781212573289556074

`record[A255460(A232751(n))]`
-/

namespace A255461.P10781212573289556074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255460 (A232751 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255461.P10781212573289556074

namespace A255461

/-- `record[A255460(A232751(n))]` -/
def P10781212573289556074.Spec : Prop :=
  ∀ n, P10781212573289556074.a n = A255461 n

end A255461

/-! ## A255461.P17523182529581806558

`record[A255460(A292600(n))]`
-/

namespace A255461.P17523182529581806558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255460 (A292600 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255461.P17523182529581806558

namespace A255461

/-- `record[A255460(A292600(n))]` -/
def P17523182529581806558.Spec : Prop :=
  ∀ n, P17523182529581806558.a n = A255461 n

end A255461

/-! ## A255461.P281989751726780802

`record[A255460(A023758(n+1))]`
-/

namespace A255461.P281989751726780802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255460 (A023758 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255461.P281989751726780802

namespace A255461

/-- `record[A255460(A023758(n+1))]` -/
def P281989751726780802.Spec : Prop :=
  ∀ n, P281989751726780802.a n = A255461 n

end A255461

/-!
# A255462: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 365 when started with a single ON cell.

The programs for A255462, the canonical program `A255462.P1799679290061478263` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255462 has offset 0).

The definition of A255462 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255462.P1799679290061478263

`∏{e}[A278222(n), A255463(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A255462

/-- `∏{e}[A278222(n), A255463(#)]` -/
def P1799679290061478263.Spec : Prop :=
  ∀ n, P1799679290061478263.a n = A255462 n

theorem P1799679290061478263.correct : P1799679290061478263.Spec := by
  intro n
  simp only [A255462]

end A255462

/-! ## A255462.P11316118763278618375

`∏{e}[A005940(n+1), A255463(#)]`
-/

namespace A255462.P11316118763278618375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A255463 (Nat.factorization (f1 n).natAbs p)

end

end A255462.P11316118763278618375

namespace A255462

/-- `∏{e}[A005940(n+1), A255463(#)]` -/
def P11316118763278618375.Spec : Prop :=
  ∀ n, P11316118763278618375.a n = A255462 n

end A255462

/-! ## A255462.P10071138080570060322

`∏{e}[A250246(A252753(n)), A255463(#)]`
-/

namespace A255462.P10071138080570060322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250246 (A252753 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A255463 (Nat.factorization (f1 n).natAbs p)

end

end A255462.P10071138080570060322

namespace A255462

/-- `∏{e}[A250246(A252753(n)), A255463(#)]` -/
def P10071138080570060322.Spec : Prop :=
  ∀ n, P10071138080570060322.a n = A255462 n

end A255462

/-!
# A255463: a(n) = 3*4^n - 2*3^n.

The programs for A255463, the canonical program `A255463.P6563478060669698748` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255463 has offset 0).

The definition of A255463 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*4^n-2*3^n` (program `A255463.P6563478060669698748`, by `A255463.P6563478060669698748.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A255463.P15629120939041661353

`ogf((1-x)/(1-7x+12x^2))`
-/

namespace A255463.P15629120939041661353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -7, 12] n

end

end A255463.P15629120939041661353

namespace A255463

/-- `ogf((1-x)/(1-7x+12x^2))` -/
def P15629120939041661353.Spec : Prop :=
  ∀ n, P15629120939041661353.a n = A255463 n

/-- Found by the tactic `generating_function`. -/
theorem P15629120939041661353.correct : P15629120939041661353.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255463, Nat.add_sub_cancel, A255463.P15629120939041661353.a, A255463.P6563478060669698748.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A255463

/-! ## A255463.P6563478060669698748

`3*4^n-2*3^n`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255463

/-- `3*4^n-2*3^n` -/
def P6563478060669698748.Spec : Prop :=
  ∀ n, P6563478060669698748.a n = A255463 n

theorem P6563478060669698748.correct : P6563478060669698748.Spec := by
  intro n
  simp only [A255463]

end A255463

/-! ## A255463.P3429528288474333548

`A255462(2^n-1)`
-/

namespace A255463.P3429528288474333548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255462 (2 ^ n - 1)

end

end A255463.P3429528288474333548

namespace A255463

/-- `A255462(2^n-1)` -/
def P3429528288474333548.Spec : Prop :=
  ∀ n, P3429528288474333548.a n = A255463 n

end A255463

/-! ## A255463.P15570650128492106000

`Δ[-xor(4^n-3^n, -1)]`
-/

namespace A255463.P15570650128492106000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor ((4 ^ n : ℤ) - (3 ^ n : ℤ)) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255463.P15570650128492106000

namespace A255463

/-- `Δ[-xor(4^n-3^n, -1)]` -/
def P15570650128492106000.Spec : Prop :=
  ∀ n, P15570650128492106000.a n = A255463 n

end A255463

/-! ## A255463.P2371536525355480929

`lcm(3, a(n-1)+4^(n-1))` with `a(0)=1`
-/

namespace A255463.P2371536525355480929
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm 3 (SequenceMachineLib.roundAway ((a (n - 1) : ℚ) + (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ)))

end

end A255463.P2371536525355480929

namespace A255463

/-- `lcm(3, a(n-1)+4^(n-1))` -/
def P2371536525355480929.Spec : Prop :=
  ∀ n, (P2371536525355480929.a n : ℤ) = A255463 n

end A255463

/-! ## A255463.P11458692097220928913

`Δ[A005061(n)]`
-/

namespace A255463.P11458692097220928913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005061 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255463.P11458692097220928913

namespace A255463

/-- `Δ[A005061(n)]` -/
def P11458692097220928913.Spec : Prop :=
  ∀ n, P11458692097220928913.a n = A255463 n

/-- Found by the tactic `unfold_references`. -/
theorem P11458692097220928913.correct : P11458692097220928913.Spec := by
  intro n
  simp only [A255463, Nat.add_sub_cancel, A255463.P11458692097220928913.f1, A255463.P11458692097220928913.a, A255463.P6563478060669698748.a, A005061, A005061.P16496871994776631977.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A255463

/-! ## A255463.P3161052606290751790

`Δ[A155609(n)]`
-/

namespace A255463.P3161052606290751790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155609 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255463.P3161052606290751790

namespace A255463

/-- `Δ[A155609(n)]` -/
def P3161052606290751790.Spec : Prop :=
  ∀ n, P3161052606290751790.a n = A255463 n

/-- Found by the tactic `unfold_references`. -/
theorem P3161052606290751790.correct : P3161052606290751790.Spec := by
  intro n
  simp only [A255463, Nat.add_sub_cancel, A255463.P3161052606290751790.f1, A255463.P3161052606290751790.a, A255463.P6563478060669698748.a, A155609, A155609.P4227555059231911855.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A255463

/-! ## A255463.P15130464358555711285

`Δ[A167762(2*n)]`
-/

namespace A255463.P15130464358555711285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167762 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255463.P15130464358555711285

namespace A255463

/-- `Δ[A167762(2*n)]` -/
def P15130464358555711285.Spec : Prop :=
  ∀ n, P15130464358555711285.a n = A255463 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15130464358555711285.correct : P15130464358555711285.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255463] [A255463.P15130464358555711285.f1, A255463.P15130464358555711285.a, A255463.P6563478060669698748.a] [A167762, A167762.P16084922370431159347.a]

end A255463

/-! ## A255463.P9443704953426943765

`Δ[A167936(2*n)]`
-/

namespace A255463.P9443704953426943765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167936 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255463.P9443704953426943765

namespace A255463

/-- `Δ[A167936(2*n)]` -/
def P9443704953426943765.Spec : Prop :=
  ∀ n, P9443704953426943765.a n = A255463 n

end A255463

/-! ## A255463.P3449795022463773833

`∑{#}[n+1, C(n+1, #)*A094705(#)]`
-/

namespace A255463.P3449795022463773833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A094705 k

end

end A255463.P3449795022463773833

namespace A255463

/-- `∑{#}[n+1, C(n+1, #)*A094705(#)]` -/
def P3449795022463773833.Spec : Prop :=
  ∀ n, P3449795022463773833.a n = A255463 n

end A255463

/-! ## A255463.P11250969928942200659

`7*a(n-1)-12*a(n-2)` with `a(0)=1, a(1)=6`
-/

namespace A255463.P11250969928942200659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  7 * a (n - 1) - 12 * a (n - 2)

end

end A255463.P11250969928942200659

namespace A255463

/-- `7*a(n-1)-12*a(n-2)` -/
def P11250969928942200659.Spec : Prop :=
  ∀ n, P11250969928942200659.a n = A255463 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11250969928942200659.correct : P11250969928942200659.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A255463, Nat.add_sub_cancel, A255463.P11250969928942200659.a, A255463.P6563478060669698748.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A255463, Nat.add_sub_cancel, A255463.P11250969928942200659.a, A255463.P6563478060669698748.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A255463

/-! ## A255463.P11303924819716540226

`Δ[Δ[A162725(n)]]`
-/

namespace A255463.P11303924819716540226
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162725 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255463.P11303924819716540226

namespace A255463

/-- `Δ[Δ[A162725(n)]]` -/
def P11303924819716540226.Spec : Prop :=
  ∀ n, P11303924819716540226.a n = A255463 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11303924819716540226.correct : P11303924819716540226.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255463] [A255463.P11303924819716540226.f2, A255463.P11303924819716540226.f1, A255463.P11303924819716540226.a, A255463.P6563478060669698748.a] [A162725, A162725.P6524980034118663415.a]

end A255463

/-! ## A255463.P16625728411353605692

`Δ[A145544(n)/4]`
-/

namespace A255463.P16625728411353605692
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145544 n : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255463.P16625728411353605692

namespace A255463

/-- `Δ[A145544(n)/4]` -/
def P16625728411353605692.Spec : Prop :=
  ∀ n, P16625728411353605692.a n = (A255463 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16625728411353605692.correct : P16625728411353605692.Spec := by
  intro n
  simp only [A255463, Nat.add_sub_cancel, A255463.P16625728411353605692.f1, A255463.P16625728411353605692.a, A255463.P6563478060669698748.a, A145544, A145544.P9258553219898118840.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A255463

/-! ## A255463.P10211302082107941564

`Δ[Δ[A000773(2*n+1)]]`
-/

namespace A255463.P10211302082107941564
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000773 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255463.P10211302082107941564

namespace A255463

/-- `Δ[Δ[A000773(2*n+1)]]` -/
def P10211302082107941564.Spec : Prop :=
  ∀ n, P10211302082107941564.a n = A255463 n

end A255463

/-!
# A255464: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 137 when started with a single ON cell.

The programs for A255464, the canonical program `A255464.P7595245730560834025` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255464 has offset 0).

The definition of A255464 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255464.P7595245730560834025

`∏{e}[A278222(n), A255465(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A255464

/-- `∏{e}[A278222(n), A255465(#)]` -/
def P7595245730560834025.Spec : Prop :=
  ∀ n, P7595245730560834025.a n = A255464 n

theorem P7595245730560834025.correct : P7595245730560834025.Spec := by
  intro n
  simp only [A255464]

end A255464

/-! ## A255464.P10753955913467884624

`∏{e}[A005940(n+1), A255465(#)]`
-/

namespace A255464.P10753955913467884624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A255465 (Nat.factorization (f1 n).natAbs p)

end

end A255464.P10753955913467884624

namespace A255464

/-- `∏{e}[A005940(n+1), A255465(#)]` -/
def P10753955913467884624.Spec : Prop :=
  ∀ n, P10753955913467884624.a n = A255464 n

end A255464

/-! ## A255464.P1019353997557162466

`∏{e}[A250246(A252753(n)), A255465(#)]`
-/

namespace A255464.P1019353997557162466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250246 (A252753 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A255465 (Nat.factorization (f1 n).natAbs p)

end

end A255464.P1019353997557162466

namespace A255464

/-- `∏{e}[A250246(A252753(n)), A255465(#)]` -/
def P1019353997557162466.Spec : Prop :=
  ∀ n, P1019353997557162466.a n = A255464 n

end A255464

/-! ## A255464.P18426517811758919083

`A253069(n)+A241069(A278159(n))`
-/

namespace A255464.P18426517811758919083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253069 n + A241069 (A278159 n).toNat

end

end A255464.P18426517811758919083

namespace A255464

/-- `A253069(n)+A241069(A278159(n))` -/
def P18426517811758919083.Spec : Prop :=
  ∀ n, P18426517811758919083.a n = A255464 n

end A255464

/-! ## A255464.P4581963594842982499

`A255460(n)+A241069(A278159(n))`
-/

namespace A255464.P4581963594842982499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255460 n + A241069 (A278159 n).toNat

end

end A255464.P4581963594842982499

namespace A255464

/-- `A255460(n)+A241069(A278159(n))` -/
def P4581963594842982499.Spec : Prop :=
  ∀ n, P4581963594842982499.a n = A255464 n

end A255464

/-!
# A255465: a(n) = A255464(2^n-1).

The programs for A255465, the canonical program `A255465.P10920641754774426443` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255465 has offset 0).

The definition of A255465 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255465.P1388920570528344564

`ogf((1+3x)/(1-3x-4x^2))`
-/

namespace A255465.P1388920570528344564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -3, -4] n

end

end A255465.P1388920570528344564

namespace A255465

/-- `ogf((1+3x)/(1-3x-4x^2))` -/
def P1388920570528344564.Spec : Prop :=
  ∀ n, P1388920570528344564.a n = A255465 n

/-- Found by the tactic `generating_function`. -/
theorem P1388920570528344564.correct : P1388920570528344564.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255465, Nat.add_sub_cancel, A255465.P1388920570528344564.a, A255465.P10920641754774426443.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A255465

/-! ## A255465.P10920641754774426443

`3*a(n-1)+4*a(n-2)` with `a(0)=1, a(1)=6`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255465

/-- `3*a(n-1)+4*a(n-2)` -/
def P10920641754774426443.Spec : Prop :=
  ∀ n, (P10920641754774426443.a n : ℤ) = A255465 n

theorem P10920641754774426443.correct : P10920641754774426443.Spec := by
  intro n
  simp only [A255465]

end A255465

/-! ## A255465.P14140551645062120925

`A255464(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255465.P14140551645062120925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255464 (2 ^ n - 1)

end

end A255465.P14140551645062120925

namespace A255465

/-- `A255464(2^n-1)` -/
def P14140551645062120925.Spec : Prop :=
  ∀ n, P14140551645062120925.a n = A255465 n

end A255465

/-! ## A255465.P17903437996616374061

`round(7/5*4^n)`
-/

namespace A255465.P17903437996616374061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((7 : ℚ) / 5 * (4 ^ n : ℚ))

end

end A255465.P17903437996616374061

namespace A255465

/-- `round(7/5*4^n)` -/
def P17903437996616374061.Spec : Prop :=
  ∀ n, P17903437996616374061.a n = A255465 n

end A255465

/-! ## A255465.P16738391483476625194

`4*(a(n-1)+n%2)-2` with `a(0)=1`
-/

namespace A255465.P16738391483476625194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  4 * (a (n - 1) + ((n % 2 : ℕ) : ℤ)) - 2

end

end A255465.P16738391483476625194

namespace A255465

/-- `4*(a(n-1)+n%2)-2` -/
def P16738391483476625194.Spec : Prop :=
  ∀ n, P16738391483476625194.a n = A255465 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16738391483476625194.correct : P16738391483476625194.Spec := by
  sequence_tactic Tactics.keepers_merged [A255465] [A255465.P16738391483476625194.a, A255465.P10920641754774426443.a] []

end A255465

/-! ## A255465.P6475305514577051265

`2*(2*a(n-1)-(-1)^n)` with `a(0)=1`
-/

namespace A255465.P6475305514577051265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (2 * a (n - 1) - (-1) ^ n)

end

end A255465.P6475305514577051265

namespace A255465

/-- `2*(2*a(n-1)-(-1)^n)` -/
def P6475305514577051265.Spec : Prop :=
  ∀ n, P6475305514577051265.a n = A255465 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6475305514577051265.correct : P6475305514577051265.Spec := by
  sequence_tactic Tactics.keepers_merged [A255465] [A255465.P6475305514577051265.a, A255465.P10920641754774426443.a] []

end A255465

/-! ## A255465.P15411075977059237549

`4^n+∑{#}[n-1, (-1)^#*2^(2*n-1-2*#)]`
-/

namespace A255465.P15411075977059237549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℚ) + ∑ k ∈ Finset.range (f1 n + 1).toNat, ((-1) ^ k : ℚ) * (2 : ℚ) ^ ((2 * n : ℤ) - 1 - (2 * k : ℤ) : ℤ)

end

end A255465.P15411075977059237549

namespace A255465

/-- `4^n+∑{#}[n-1, (-1)^#*2^(2*n-1-2*#)]` -/
def P15411075977059237549.Spec : Prop :=
  ∀ n, P15411075977059237549.a n = (A255465 n : ℚ)

end A255465

/-! ## A255465.P12390778457215510653

`A135541(Δ[n²])/2`
-/

namespace A255465.P12390778457215510653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135541 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A255465.P12390778457215510653

namespace A255465

/-- `A135541(Δ[n²])/2` -/
def P12390778457215510653.Spec : Prop :=
  ∀ n, P12390778457215510653.a n = (A255465 n : ℚ)

end A255465

/-! ## A255465.P3189411108217038125

`Δ[A020988(n)-round(4^n/5)]`
-/

namespace A255465.P3189411108217038125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020988 n - SequenceMachineLib.roundAway ((4 ^ n : ℚ) / 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255465.P3189411108217038125

namespace A255465

/-- `Δ[A020988(n)-round(4^n/5)]` -/
def P3189411108217038125.Spec : Prop :=
  ∀ n, P3189411108217038125.a n = A255465 n

end A255465

/-! ## A255465.P3444455885169509086

`A108981(n)+A015521(n)`
-/

namespace A255465.P3444455885169509086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108981 n + A015521 n

end

end A255465.P3444455885169509086

namespace A255465

/-- `A108981(n)+A015521(n)` -/
def P3444455885169509086.Spec : Prop :=
  ∀ n, P3444455885169509086.a n = A255465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3444455885169509086.correct : P3444455885169509086.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255465] [A255465.P3444455885169509086.a, A255465.P10920641754774426443.a] [A015521, A015521.P14492886075719711219.a, A108981, A108981.P1059658539458496249.a]

end A255465

/-! ## A255465.P10846265667563334599

`A247281(n)+A102900(n)`
-/

namespace A255465.P10846265667563334599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247281 n + A102900 n

end

end A255465.P10846265667563334599

namespace A255465

/-- `A247281(n)+A102900(n)` -/
def P10846265667563334599.Spec : Prop :=
  ∀ n, P10846265667563334599.a n = A255465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10846265667563334599.correct : P10846265667563334599.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255465] [A255465.P10846265667563334599.a, A255465.P10920641754774426443.a] [A102900, A102900.P3721317090696560239.a, A247281, A247281.P7320534312451355820.a]

end A255465

/-! ## A255465.P13510666826618472141

`A365103(n)+A080674(n)`
-/

namespace A255465.P13510666826618472141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365103 n + A080674 n

end

end A255465.P13510666826618472141

namespace A255465

/-- `A365103(n)+A080674(n)` -/
def P13510666826618472141.Spec : Prop :=
  ∀ n, P13510666826618472141.a n = A255465 n

end A255465

/-! ## A255465.P13178554054491077268

`A004171(n)-A122117(n)`
-/

namespace A255465.P13178554054491077268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004171 n - A122117 n

end

end A255465.P13178554054491077268

namespace A255465

/-- `A004171(n)-A122117(n)` -/
def P13178554054491077268.Spec : Prop :=
  ∀ n, P13178554054491077268.a n = A255465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13178554054491077268.correct : P13178554054491077268.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255465] [A255465.P13178554054491077268.a, A255465.P10920641754774426443.a] [A004171, A004171.P4825528214568774058.a, A122117, A122117.P5017877379361550612.a]

end A255465

/-! ## A255465.P15600386302356170018

`Δ[or(A015521(n), A037481(n))]`
-/

namespace A255465.P15600386302356170018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A015521 n) (A037481 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255465.P15600386302356170018

namespace A255465

/-- `Δ[or(A015521(n), A037481(n))]` -/
def P15600386302356170018.Spec : Prop :=
  ∀ n, P15600386302356170018.a n = A255465 n

end A255465

/-! ## A255465.P15337578967059871178

`A102900(n+1)-A015521(n)`
-/

namespace A255465.P15337578967059871178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102900 (n + 1) - A015521 n

end

end A255465.P15337578967059871178

namespace A255465

/-- `A102900(n+1)-A015521(n)` -/
def P15337578967059871178.Spec : Prop :=
  ∀ n, P15337578967059871178.a n = A255465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15337578967059871178.correct : P15337578967059871178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255465] [A255465.P15337578967059871178.a, A255465.P10920641754774426443.a] [A015521, A015521.P14492886075719711219.a, A102900, A102900.P3721317090696560239.a]

end A255465

/-! ## A255465.P10273645996819363868

`A037489(n+1)-A267036(n)`
-/

namespace A255465.P10273645996819363868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037489 (n + 1) - A267036 n

end

end A255465.P10273645996819363868

namespace A255465

/-- `A037489(n+1)-A267036(n)` -/
def P10273645996819363868.Spec : Prop :=
  ∀ n, P10273645996819363868.a n = A255465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10273645996819363868.correct : P10273645996819363868.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255465] [A255465.P10273645996819363868.a, A255465.P10920641754774426443.a] [A037489, A037489.P11356628586925819228.a, A267036, A267036.P6996425731958332853.a]

end A255465

/-! ## A255465.P6270971924664659536

`A007910(2*n+1)-A109499(n)`
-/

namespace A255465.P6270971924664659536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007910 (2 * n + 1) - A109499 n

end

end A255465.P6270971924664659536

namespace A255465

/-- `A007910(2*n+1)-A109499(n)` -/
def P6270971924664659536.Spec : Prop :=
  ∀ n, P6270971924664659536.a n = A255465 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P6270971924664659536.correct : P6270971924664659536.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A255465] [A255465.P6270971924664659536.a, A255465.P10920641754774426443.a] [A007910, A007910.P14724443002774358306.a, A109499, A109499.P18045234166101199822.a]

end A255465

/-! ## A255465.P12697482180310774663

`A000079(2*n+1)-A122117(n)`
-/

namespace A255465.P12697482180310774663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * n + 1) - A122117 n

end

end A255465.P12697482180310774663

namespace A255465

/-- `A000079(2*n+1)-A122117(n)` -/
def P12697482180310774663.Spec : Prop :=
  ∀ n, P12697482180310774663.a n = A255465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12697482180310774663.correct : P12697482180310774663.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255465] [A255465.P12697482180310774663.a, A255465.P10920641754774426443.a] [A000079, A000079.P10855139691139572931.a, A122117, A122117.P5017877379361550612.a]

end A255465

/-! ## A255465.P5478646400872320285

`A139814(2*n)+A139763(2*n)`
-/

namespace A255465.P5478646400872320285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139814 (2 * n) + A139763 (2 * n)

end

end A255465.P5478646400872320285

namespace A255465

/-- `A139814(2*n)+A139763(2*n)` -/
def P5478646400872320285.Spec : Prop :=
  ∀ n, P5478646400872320285.a n = A255465 n

end A255465

/-! ## A255465.P11937615300492930120

`Δ[A001045(2*n+1)-A015521(n)]`
-/

namespace A255465.P11937615300492930120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (2 * n + 1) - A015521 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255465.P11937615300492930120

namespace A255465

/-- `Δ[A001045(2*n+1)-A015521(n)]` -/
def P11937615300492930120.Spec : Prop :=
  ∀ n, P11937615300492930120.a n = A255465 n

end A255465

/-!
# A255466: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 167 when started with a single ON cell.

The programs for A255466, there is no canonical definition to state claims against.
-/

/-! ## A255466.P16598664138725216573

`or(A167286(A255452(n)), A255470(n))`
-/

namespace A255466.P16598664138725216573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A167286 (A255452 n).toNat) (A255470 n)

end

end A255466.P16598664138725216573

/-!
# A255467: a(n) = A255466(2^n-1).

The programs for A255467, the canonical program `A255467.P12934618986026311817` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255467 has offset 0).

The definition of A255467 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255467.P14666443707169690164

`ogf((1+x-2x^2)/(1-5x+2x^2+8x^3))`
-/

namespace A255467.P14666443707169690164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -2] [1, -5, 2, 8] n

end

end A255467.P14666443707169690164

namespace A255467

/-- `ogf((1+x-2x^2)/(1-5x+2x^2+8x^3))` -/
def P14666443707169690164.Spec : Prop :=
  ∀ n, P14666443707169690164.a n = A255467 n

/-- Found by the tactic `generating_function`. -/
theorem P14666443707169690164.correct : P14666443707169690164.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255467, Nat.add_sub_cancel, A255467.P14666443707169690164.a, A255467.P12934618986026311817.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A255467

/-! ## A255467.P12934618986026311817

`5*a(n-1)-2*a(n-2)-8*a(n-3)` with `a(0)=1, a(1)=6, a(2)=26`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255467

/-- `5*a(n-1)-2*a(n-2)-8*a(n-3)` -/
def P12934618986026311817.Spec : Prop :=
  ∀ n, P12934618986026311817.a n = A255467 n

theorem P12934618986026311817.correct : P12934618986026311817.Spec := by
  intro n
  simp only [A255467]

end A255467

/-! ## A255467.P16561030538445578102

`A255466(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255467.P16561030538445578102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255466 (2 ^ n - 1)

end

end A255467.P16561030538445578102

namespace A255467

/-- `A255466(2^n-1)` -/
def P16561030538445578102.Spec : Prop :=
  ∀ n, P16561030538445578102.a n = A255467 n

end A255467

/-! ## A255467.P9727081133863127820

`2*(round(2^n/3)+2*a(n-1))` with `a(0)=1`
-/

namespace A255467.P9727081133863127820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (SequenceMachineLib.roundAway ((2 ^ n : ℚ) / 3) + 2 * a (n - 1))

end

end A255467.P9727081133863127820

namespace A255467

/-- `2*(round(2^n/3)+2*a(n-1))` -/
def P9727081133863127820.Spec : Prop :=
  ∀ n, P9727081133863127820.a n = A255467 n

end A255467

/-! ## A255467.P10550531158164764727

`2*A001045(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A255467.P10550531158164764727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A001045 n + 4 * a (n - 1)

end

end A255467.P10550531158164764727

namespace A255467

/-- `2*A001045(n)+4*a(n-1)` -/
def P10550531158164764727.Spec : Prop :=
  ∀ n, P10550531158164764727.a n = A255467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10550531158164764727.correct : P10550531158164764727.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255467] [A255467.P10550531158164764727.a, A255467.P12934618986026311817.a] [A001045, A001045.P7867134490160464591.a]

end A255467

/-! ## A255467.P6710985986526357686

`2*(a(n-1)+A152046(n)+a(n-1))` with `a(0)=1`
-/

namespace A255467.P6710985986526357686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) + (A152046 n + a (n - 1)))

end

end A255467.P6710985986526357686

namespace A255467

/-- `2*(a(n-1)+A152046(n)+a(n-1))` -/
def P6710985986526357686.Spec : Prop :=
  ∀ n, P6710985986526357686.a n = A255467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6710985986526357686.correct : P6710985986526357686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255467] [A255467.P6710985986526357686.a, A255467.P12934618986026311817.a] [A152046, A152046.P13952024652910597718.a]

end A255467

/-! ## A255467.P12375047406025043392

`A000079(n)²+2*A109765(n)`
-/

namespace A255467.P12375047406025043392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n ^ 2 + 2 * A109765 n

end

end A255467.P12375047406025043392

namespace A255467

/-- `A000079(n)²+2*A109765(n)` -/
def P12375047406025043392.Spec : Prop :=
  ∀ n, P12375047406025043392.a n = A255467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12375047406025043392.correct : P12375047406025043392.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255467] [A255467.P12375047406025043392.a, A255467.P12934618986026311817.a] [A000079, A000079.P10855139691139572931.a, A109765, A109765.P8514161902399201487.a]

end A255467

/-! ## A255467.P6866147110145049944

`Δ[A122117(n)-A001045(n+1)]`
-/

namespace A255467.P6866147110145049944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122117 n - A001045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255467.P6866147110145049944

namespace A255467

/-- `Δ[A122117(n)-A001045(n+1)]` -/
def P6866147110145049944.Spec : Prop :=
  ∀ n, P6866147110145049944.a n = A255467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6866147110145049944.correct : P6866147110145049944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255467] [A255467.P6866147110145049944.f1, A255467.P6866147110145049944.a, A255467.P12934618986026311817.a] [A001045, A001045.P7867134490160464591.a, A122117, A122117.P5017877379361550612.a]

end A255467

/-! ## A255467.P18318496254271250130

`Δ[A122117(n)]-2*A001045(n)`
-/

namespace A255467.P18318496254271250130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122117 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2 * A001045 n

end

end A255467.P18318496254271250130

namespace A255467

/-- `Δ[A122117(n)]-2*A001045(n)` -/
def P18318496254271250130.Spec : Prop :=
  ∀ n, P18318496254271250130.a n = A255467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18318496254271250130.correct : P18318496254271250130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255467] [A255467.P18318496254271250130.f1, A255467.P18318496254271250130.a, A255467.P12934618986026311817.a] [A001045, A001045.P7867134490160464591.a, A122117, A122117.P5017877379361550612.a]

end A255467

/-! ## A255467.P16167727146072898688

`A151754(2*n+1)-A000975(n)`
-/

namespace A255467.P16167727146072898688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151754 (2 * n + 1) - A000975 n

end

end A255467.P16167727146072898688

namespace A255467

/-- `A151754(2*n+1)-A000975(n)` -/
def P16167727146072898688.Spec : Prop :=
  ∀ n, P16167727146072898688.a n = A255467 n

end A255467

/-! ## A255467.P5009603090443335316

`Δ[Δ[A015521(n)]-A001045(n+1)]`
-/

namespace A255467.P5009603090443335316
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015521 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A001045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255467.P5009603090443335316

namespace A255467

/-- `Δ[Δ[A015521(n)]-A001045(n+1)]` -/
def P5009603090443335316.Spec : Prop :=
  ∀ n, P5009603090443335316.a n = A255467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5009603090443335316.correct : P5009603090443335316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255467] [A255467.P5009603090443335316.f2, A255467.P5009603090443335316.f1, A255467.P5009603090443335316.a, A255467.P12934618986026311817.a] [A001045, A001045.P7867134490160464591.a, A015521, A015521.P14492886075719711219.a]

end A255467

/-! ## A255467.P13394199091332043944

`A108981(n)+A122117(n)-A001045(n+1)`
-/

namespace A255467.P13394199091332043944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108981 n + (A122117 n - A001045 (n + 1))

end

end A255467.P13394199091332043944

namespace A255467

/-- `A108981(n)+A122117(n)-A001045(n+1)` -/
def P13394199091332043944.Spec : Prop :=
  ∀ n, P13394199091332043944.a n = A255467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13394199091332043944.correct : P13394199091332043944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255467] [A255467.P13394199091332043944.a, A255467.P12934618986026311817.a] [A001045, A001045.P7867134490160464591.a, A108981, A108981.P1059658539458496249.a, A122117, A122117.P5017877379361550612.a]

end A255467

/-! ## A255467.P2530012379050363463

`A015521(n+1)+A000302(n)-A001045(n+1)`
-/

namespace A255467.P2530012379050363463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015521 (n + 1) + (A000302 n - A001045 (n + 1))

end

end A255467.P2530012379050363463

namespace A255467

/-- `A015521(n+1)+A000302(n)-A001045(n+1)` -/
def P2530012379050363463.Spec : Prop :=
  ∀ n, P2530012379050363463.a n = A255467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2530012379050363463.correct : P2530012379050363463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255467] [A255467.P2530012379050363463.a, A255467.P12934618986026311817.a] [A000302, A000302.P5166485833484575275.a, A001045, A001045.P7867134490160464591.a, A015521, A015521.P14492886075719711219.a]

end A255467

/-! ## A255467.P15883913799088380635

`A117616(n+1)-(A002450(n)+A001045(n+1))`
-/

namespace A255467.P15883913799088380635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117616 (n + 1) - (A002450 n + A001045 (n + 1))

end

end A255467.P15883913799088380635

namespace A255467

/-- `A117616(n+1)-(A002450(n)+A001045(n+1))` -/
def P15883913799088380635.Spec : Prop :=
  ∀ n, P15883913799088380635.a n = A255467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15883913799088380635.correct : P15883913799088380635.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255467] [A255467.P15883913799088380635.a, A255467.P12934618986026311817.a] [A001045, A001045.P7867134490160464591.a, A002450, A002450.P11965591501849022414.a, A117616, A117616.P2459962589629549018.a]

end A255467

/-! ## A255467.P8502840975244041459

`A363773(n+1)+A015521(n)-A005578(n+1)`
-/

namespace A255467.P8502840975244041459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363773 (n + 1) + (A015521 n - A005578 (n + 1))

end

end A255467.P8502840975244041459

namespace A255467

/-- `A363773(n+1)+A015521(n)-A005578(n+1)` -/
def P8502840975244041459.Spec : Prop :=
  ∀ n, P8502840975244041459.a n = A255467 n

end A255467

/-! ## A255467.P10232967813146308115

`A117616(n+1)-(A001045(2*n)+A001045(n+1))`
-/

namespace A255467.P10232967813146308115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117616 (n + 1) - (A001045 (2 * n) + A001045 (n + 1))

end

end A255467.P10232967813146308115

namespace A255467

/-- `A117616(n+1)-(A001045(2*n)+A001045(n+1))` -/
def P10232967813146308115.Spec : Prop :=
  ∀ n, P10232967813146308115.a n = A255467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10232967813146308115.correct : P10232967813146308115.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255467] [A255467.P10232967813146308115.a, A255467.P12934618986026311817.a] [A001045, A001045.P7867134490160464591.a, A117616, A117616.P2459962589629549018.a]

end A255467

/-! ## A255467.P8432157253745849149

`A083593(2*n+1)-(A001045(2*n)+A001045(n+1))`
-/

namespace A255467.P8432157253745849149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083593 (2 * n + 1) - (A001045 (2 * n) + A001045 (n + 1))

end

end A255467.P8432157253745849149

namespace A255467

/-- `A083593(2*n+1)-(A001045(2*n)+A001045(n+1))` -/
def P8432157253745849149.Spec : Prop :=
  ∀ n, P8432157253745849149.a n = A255467 n

end A255467

/-! ## A255467.P9601572947700010762

`A016029(2*n+1)+A016029(2*(n+1))-A001045(n+1)`
-/

namespace A255467.P9601572947700010762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016029 (2 * n + 1) + (A016029 (2 * (n + 1)) - A001045 (n + 1))

end

end A255467.P9601572947700010762

namespace A255467

/-- `A016029(2*n+1)+A016029(2*(n+1))-A001045(n+1)` -/
def P9601572947700010762.Spec : Prop :=
  ∀ n, P9601572947700010762.a n = A255467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9601572947700010762.correct : P9601572947700010762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255467] [A255467.P9601572947700010762.a, A255467.P12934618986026311817.a] [A001045, A001045.P7867134490160464591.a, A016029, A016029.P17561948932601970067.a]

end A255467

/-!
# A255468: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 157 when started with a single ON cell.

The programs for A255468, the canonical program `A255468.P1348908363437468942` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255468 has offset 0).

The definition of A255468 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255468.P1348908363437468942

`∏{e}[A278222(n), A255469(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A255468

/-- `∏{e}[A278222(n), A255469(#)]` -/
def P1348908363437468942.Spec : Prop :=
  ∀ n, P1348908363437468942.a n = A255468 n

theorem P1348908363437468942.correct : P1348908363437468942.Spec := by
  intro n
  simp only [A255468]

end A255468

/-! ## A255468.P2774493195110117639

`∏{e}[A005940(1+n), A255469(#)]`
-/

namespace A255468.P2774493195110117639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A255469 (Nat.factorization (f1 n).natAbs p)

end

end A255468.P2774493195110117639

namespace A255468

/-- `∏{e}[A005940(1+n), A255469(#)]` -/
def P2774493195110117639.Spec : Prop :=
  ∀ n, P2774493195110117639.a n = A255468 n

end A255468

/-! ## A255468.P18330946836075142598

`∏{e}[A250246(A252753(n)), A255469(#)]`
-/

namespace A255468.P18330946836075142598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250246 (A252753 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A255469 (Nat.factorization (f1 n).natAbs p)

end

end A255468.P18330946836075142598

namespace A255468

/-- `∏{e}[A250246(A252753(n)), A255469(#)]` -/
def P18330946836075142598.Spec : Prop :=
  ∀ n, P18330946836075142598.a n = A255468 n

end A255468

/-! ## A255468.P12561067406656857370

`A246037(n)-A126869(A333883(n))²`
-/

namespace A255468.P12561067406656857370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246037 n - A126869 (A333883 n).toNat ^ 2

end

end A255468.P12561067406656857370

namespace A255468

/-- `A246037(n)-A126869(A333883(n))²` -/
def P12561067406656857370.Spec : Prop :=
  ∀ n, P12561067406656857370.a n = A255468 n

end A255468

/-! ## A255468.P5892966513791033137

`A245565(A001787(n))*A246011(n)`
-/

namespace A255468.P5892966513791033137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245565 (A001787 n).toNat * A246011 n

end

end A255468.P5892966513791033137

namespace A255468

/-- `A245565(A001787(n))*A246011(n)` -/
def P5892966513791033137.Spec : Prop :=
  ∀ n, P5892966513791033137.a n = A255468 n

end A255468

/-!
# A255469: A255468(2^n-1).

The programs for A255469, the canonical program `A255469.P9272904262725918828` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255469 has offset 0).

The definition of A255469 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255469.P9272904262725918828

`ogf((1+x-9x^2+15x^3+2x^4-34x^5+20x^6-16x^7-8x^8)/(1-5x+x^2+25x^3-44x^4+2x^5+56x^6-40x^7+24x^8+16x^9))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255469

/-- `ogf((1+x-9x^2+15x^3+2x^4-34x^5+20x^6-16x^7-8x^8)/(1-5x+x^2+25x^3-44x^4+2x^5+56x^6-40x^7+24x^8+16x^9))` -/
def P9272904262725918828.Spec : Prop :=
  ∀ n, P9272904262725918828.a n = A255469 n

theorem P9272904262725918828.correct : P9272904262725918828.Spec := by
  intro n
  simp only [A255469]

end A255469

/-! ## A255469.P9049832505848946744

`A255468(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255469.P9049832505848946744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255468 (2 ^ n - 1)

end

end A255469.P9049832505848946744

namespace A255469

/-- `A255468(2^n-1)` -/
def P9049832505848946744.Spec : Prop :=
  ∀ n, P9049832505848946744.a n = A255469 n

end A255469

/-! ## A255469.P1470720046056400193

`record[A255468(n)/A204455(n+1)]`
-/

namespace A255469.P1470720046056400193
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255468 n : ℚ) / (A204455 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255469.P1470720046056400193

namespace A255469

/-- `record[A255468(n)/A204455(n+1)]` -/
def P1470720046056400193.Spec : Prop :=
  ∀ n, P1470720046056400193.a n = (A255469 n : ℚ)

end A255469

/-! ## A255469.P10601082672057883236

`record[A255468(∑{d}[n, #])]`
-/

namespace A255469.P10601082672057883236
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255468 (∑ d ∈ Nat.divisors (f2 n), d)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255469.P10601082672057883236

namespace A255469

/-- `record[A255468(∑{d}[n, #])]` -/
def P10601082672057883236.Spec : Prop :=
  ∀ n, P10601082672057883236.a n = A255469 n

end A255469

/-!
# A255470: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 176 when started with a single ON cell.

The programs for A255470, the canonical program `A255470.P3773530374719199959` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255470 has offset 0).

The definition of A255470 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255470.P3773530374719199959

`∏{e}[A278222(n), A255471(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A255470

/-- `∏{e}[A278222(n), A255471(#)]` -/
def P3773530374719199959.Spec : Prop :=
  ∀ n, P3773530374719199959.a n = A255470 n

theorem P3773530374719199959.correct : P3773530374719199959.Spec := by
  intro n
  simp only [A255470]

end A255470

/-! ## A255470.P6407398518413861070

`∏{e}[A005940(n+1), A255471(#)]`
-/

namespace A255470.P6407398518413861070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A255471 (Nat.factorization (f1 n).natAbs p)

end

end A255470.P6407398518413861070

namespace A255470

/-- `∏{e}[A005940(n+1), A255471(#)]` -/
def P6407398518413861070.Spec : Prop :=
  ∀ n, P6407398518413861070.a n = A255470 n

end A255470

/-! ## A255470.P11847271037342427078

`A096135(A255295(n))`
-/

namespace A255470.P11847271037342427078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096135 (A255295 n).toNat

end

end A255470.P11847271037342427078

namespace A255470

/-- `A096135(A255295(n))` -/
def P11847271037342427078.Spec : Prop :=
  ∀ n, P11847271037342427078.a n = A255470 n

end A255470

/-! ## A255470.P16432110932919818808

`A253100(n)+A178798(A255304(n))²`
-/

namespace A255470.P16432110932919818808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253100 n + A178798 (A255304 n).toNat ^ 2

end

end A255470.P16432110932919818808

namespace A255470

/-- `A253100(n)+A178798(A255304(n))²` -/
def P16432110932919818808.Spec : Prop :=
  ∀ n, P16432110932919818808.a n = A255470 n

end A255470

/-! ## A255470.P13906162069969344326

`A255295(n)+2*A093486(A255298(n))`
-/

namespace A255470.P13906162069969344326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255295 n + 2 * A093486 (A255298 n).toNat

end

end A255470.P13906162069969344326

namespace A255470

/-- `A255295(n)+2*A093486(A255298(n))` -/
def P13906162069969344326.Spec : Prop :=
  ∀ n, P13906162069969344326.a n = A255470 n

end A255470

/-!
# A255471: a(n) = A255470(2^n-1).

The programs for A255471, the canonical program `A255471.P17906293098878482376` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255471 has offset 0).

The definition of A255471 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255471.P8560828337463968636

`ogf((1+3x)/(1-3x-6x^2+8x^3))`
-/

namespace A255471.P8560828337463968636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -3, -6, 8] n

end

end A255471.P8560828337463968636

namespace A255471

/-- `ogf((1+3x)/(1-3x-6x^2+8x^3))` -/
def P8560828337463968636.Spec : Prop :=
  ∀ n, P8560828337463968636.a n = A255471 n

/-- Found by the tactic `generating_function`. -/
theorem P8560828337463968636.correct : P8560828337463968636.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255471, Nat.add_sub_cancel, A255471.P8560828337463968636.a, A255471.P17906293098878482376.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A255471

/-! ## A255471.P17906293098878482376

`3*a(n-1)+6*a(n-2)-8*a(n-3)` with `a(0)=1, a(1)=6, a(2)=24`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255471

/-- `3*a(n-1)+6*a(n-2)-8*a(n-3)` -/
def P17906293098878482376.Spec : Prop :=
  ∀ n, P17906293098878482376.a n = A255471 n

theorem P17906293098878482376.correct : P17906293098878482376.Spec := by
  intro n
  simp only [A255471]

end A255471

/-! ## A255471.P650922511126552375

`(7*2^(2*n+1)-(-2)^n-4)/9`
-/

namespace A255471.P650922511126552375
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 * 2 ^ (2 * n + 1) : ℤ) - (-2) ^ n - 4 : ℚ) / 9

end

end A255471.P650922511126552375

namespace A255471

/-- `(7*2^(2*n+1)-(-2)^n-4)/9` -/
def P650922511126552375.Spec : Prop :=
  ∀ n, P650922511126552375.a n = (A255471 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P650922511126552375.correct : P650922511126552375.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A255471, Nat.add_sub_cancel, A255471.P650922511126552375.a, A255471.P17906293098878482376.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A255471, Nat.add_sub_cancel, A255471.P650922511126552375.a, A255471.P17906293098878482376.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A255471

/-! ## A255471.P14158790106869260281

`A255470(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255471.P14158790106869260281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255470 (2 ^ n - 1)

end

end A255471.P14158790106869260281

namespace A255471

/-- `A255470(2^n-1)` -/
def P14158790106869260281.Spec : Prop :=
  ∀ n, P14158790106869260281.a n = A255471 n

end A255471

/-! ## A255471.P8551181058439968396

`∑[2*(a(n-1)+4*a(n-2))]` with `a(0)=1, a(1)=5`
-/

namespace A255471.P8551181058439968396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  2 * (f1 (n - 1) + 4 * f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255471.P8551181058439968396

namespace A255471

/-- `∑[2*(a(n-1)+4*a(n-2))]` -/
def P8551181058439968396.Spec : Prop :=
  ∀ n, (P8551181058439968396.a n : ℤ) = A255471 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8551181058439968396.correct : P8551181058439968396.Spec := by
  sequence_tactic Tactics.keepers_merged [A255471] [A255471.P8551181058439968396.f1, A255471.P8551181058439968396.a, A255471.P17906293098878482376.a] []

end A255471

/-! ## A255471.P14542084533033095326

`∑[2*(4-(4*(1-a(n-2))-a(n-1)))]` with `a(0)=1, a(1)=5`
-/

namespace A255471.P14542084533033095326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  2 * (4 - (4 * (1 - f1 (n - 2)) - f1 (n - 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255471.P14542084533033095326

namespace A255471

/-- `∑[2*(4-(4*(1-a(n-2))-a(n-1)))]` -/
def P14542084533033095326.Spec : Prop :=
  ∀ n, P14542084533033095326.a n = A255471 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14542084533033095326.correct : P14542084533033095326.Spec := by
  sequence_tactic Tactics.keepers_merged [A255471] [A255471.P14542084533033095326.f1, A255471.P14542084533033095326.a, A255471.P17906293098878482376.a] []

end A255471

/-! ## A255471.P15958514636338803245

`∑[A370627(n)]`
-/

namespace A255471.P15958514636338803245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370627 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255471.P15958514636338803245

namespace A255471

/-- `∑[A370627(n)]` -/
def P15958514636338803245.Spec : Prop :=
  ∀ n, P15958514636338803245.a n = A255471 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15958514636338803245.correct : P15958514636338803245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255471] [A255471.P15958514636338803245.f1, A255471.P15958514636338803245.a, A255471.P17906293098878482376.a] [A370627, A370627.P11802343042202960112.a]

end A255471

/-! ## A255471.P5124667922677021233

`∑[A003683(n)+4^n]`
-/

namespace A255471.P5124667922677021233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003683 n + (4 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255471.P5124667922677021233

namespace A255471

/-- `∑[A003683(n)+4^n]` -/
def P5124667922677021233.Spec : Prop :=
  ∀ n, P5124667922677021233.a n = A255471 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5124667922677021233.correct : P5124667922677021233.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255471] [A255471.P5124667922677021233.f1, A255471.P5124667922677021233.a, A255471.P17906293098878482376.a] [A003683, A003683.P2129763581421799269.a]

end A255471

/-! ## A255471.P2921255909424330087

`A083597(n)-2*a(n-1)` with `a(0)=1`
-/

namespace A255471.P2921255909424330087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A083597 n - 2 * a (n - 1)

end

end A255471.P2921255909424330087

namespace A255471

/-- `A083597(n)-2*a(n-1)` -/
def P2921255909424330087.Spec : Prop :=
  ∀ n, P2921255909424330087.a n = A255471 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2921255909424330087.correct : P2921255909424330087.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255471] [A255471.P2921255909424330087.a, A255471.P17906293098878482376.a] [A083597, A083597.P7919937701824659899.a]

end A255471

/-! ## A255471.P11633043601155876328

`A084247(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A255471.P11633043601155876328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A084247 n + 4 * a (n - 1)

end

end A255471.P11633043601155876328

namespace A255471

/-- `A084247(n)+4*a(n-1)` -/
def P11633043601155876328.Spec : Prop :=
  ∀ n, P11633043601155876328.a n = A255471 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11633043601155876328.correct : P11633043601155876328.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255471] [A255471.P11633043601155876328.a, A255471.P17906293098878482376.a] [A084247, A084247.P3128533902584007237.a]

end A255471

/-! ## A255471.P8046170878490913000

`A206374(n)-(2*a(n-1)+1)` with `a(0)=1`
-/

namespace A255471.P8046170878490913000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A206374 n - (2 * a (n - 1) + 1)

end

end A255471.P8046170878490913000

namespace A255471

/-- `A206374(n)-(2*a(n-1)+1)` -/
def P8046170878490913000.Spec : Prop :=
  ∀ n, P8046170878490913000.a n = A255471 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8046170878490913000.correct : P8046170878490913000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255471] [A255471.P8046170878490913000.a, A255471.P17906293098878482376.a] [A206374, A206374.P5162162185000166084.a]

end A255471

/-! ## A255471.P6738377355185543025

`A047849(n)+2*(4^n-(a(n-1)+1))` with `a(0)=1`
-/

namespace A255471.P6738377355185543025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A047849 n + 2 * ((4 ^ n : ℤ) - (a (n - 1) + 1))

end

end A255471.P6738377355185543025

namespace A255471

/-- `A047849(n)+2*(4^n-(a(n-1)+1))` -/
def P6738377355185543025.Spec : Prop :=
  ∀ n, P6738377355185543025.a n = A255471 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6738377355185543025.correct : P6738377355185543025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255471] [A255471.P6738377355185543025.a, A255471.P17906293098878482376.a] [A047849, A047849.P12708568966129117375.a]

end A255471

/-! ## A255471.P14416401836771395605

`∑[A246036(n)-A003683(n)]`
-/

namespace A255471.P14416401836771395605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246036 n - A003683 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255471.P14416401836771395605

namespace A255471

/-- `∑[A246036(n)-A003683(n)]` -/
def P14416401836771395605.Spec : Prop :=
  ∀ n, P14416401836771395605.a n = A255471 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14416401836771395605.correct : P14416401836771395605.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255471] [A255471.P14416401836771395605.f1, A255471.P14416401836771395605.a, A255471.P17906293098878482376.a] [A003683, A003683.P2129763581421799269.a, A246036, A246036.P8834025741473159891.a]

end A255471

/-! ## A255471.P10122038367247313544

`A084175(n)+A002450(n+1)`
-/

namespace A255471.P10122038367247313544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084175 n + A002450 (n + 1)

end

end A255471.P10122038367247313544

namespace A255471

/-- `A084175(n)+A002450(n+1)` -/
def P10122038367247313544.Spec : Prop :=
  ∀ n, P10122038367247313544.a n = A255471 n

end A255471

/-! ## A255471.P12025632966985749388

`A080675(n+1)-A253068(n)`
-/

namespace A255471.P12025632966985749388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080675 (n + 1) - A253068 n

end

end A255471.P12025632966985749388

namespace A255471

/-- `A080675(n+1)-A253068(n)` -/
def P12025632966985749388.Spec : Prop :=
  ∀ n, P12025632966985749388.a n = A255471 n

end A255471

/-! ## A255471.P6069699329494636854

`A001045(n+1)*A083595(n)`
-/

namespace A255471.P6069699329494636854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 1) * A083595 n

end

end A255471.P6069699329494636854

namespace A255471

/-- `A001045(n+1)*A083595(n)` -/
def P6069699329494636854.Spec : Prop :=
  ∀ n, P6069699329494636854.a n = A255471 n

end A255471

/-! ## A255471.P9602362730273883671

`A084175(n)+A052992(2*n)`
-/

namespace A255471.P9602362730273883671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084175 n + A052992 (2 * n)

end

end A255471.P9602362730273883671

namespace A255471

/-- `A084175(n)+A052992(2*n)` -/
def P9602362730273883671.Spec : Prop :=
  ∀ n, P9602362730273883671.a n = A255471 n

end A255471

/-! ## A255471.P13488364225178289512

`A097164(n)/2*A137208(n)`
-/

namespace A255471.P13488364225178289512
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097164 n : ℚ) / 2 * (A137208 n : ℚ)

end

end A255471.P13488364225178289512

namespace A255471

/-- `A097164(n)/2*A137208(n)` -/
def P13488364225178289512.Spec : Prop :=
  ∀ n, P13488364225178289512.a n = (A255471 n : ℚ)

end A255471

/-! ## A255471.P13028328789372139792

`A084175(n)+A000975(2*n+1)`
-/

namespace A255471.P13028328789372139792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084175 n + A000975 (2 * n + 1)

end

end A255471.P13028328789372139792

namespace A255471

/-- `A084175(n)+A000975(2*n+1)` -/
def P13028328789372139792.Spec : Prop :=
  ∀ n, P13028328789372139792.a n = A255471 n

end A255471

/-! ## A255471.P3324063051897600869

`A084175(n)+A001045(2*(n+1))`
-/

namespace A255471.P3324063051897600869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084175 n + A001045 (2 * (n + 1))

end

end A255471.P3324063051897600869

namespace A255471

/-- `A084175(n)+A001045(2*(n+1))` -/
def P3324063051897600869.Spec : Prop :=
  ∀ n, P3324063051897600869.a n = A255471 n

end A255471

/-!
# A255472: Number of decompositions of 2n into sums of two primes p <= q such that one or both p and q are elements of A023201.

The programs for A255472, there is no canonical definition to state claims against.
-/

/-! ## A255472.P17516776405698640799

`∑{p}[A049955(n+1)-A071340(n), A001222(#)]`
-/

namespace A255472.P17516776405698640799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049955 (n + 1) - A071340 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 p

end

end A255472.P17516776405698640799

/-! ## A255472.P11786391634105247938

`A002375(n+1)-A118174(A124560(3*n+2))`
-/

namespace A255472.P11786391634105247938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002375 (n + 1) - A118174 (A124560 (3 * n + 2)).toNat

end

end A255472.P11786391634105247938

/-!
# A255473: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 257 when started with a single ON cell.

The programs for A255473, the canonical program `A255473.P6540735680393269996` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255473 has offset 0).

The definition of A255473 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255473.P6540735680393269996

`∏{e}[A278222(n), A255474(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A255473

/-- `∏{e}[A278222(n), A255474(#)]` -/
def P6540735680393269996.Spec : Prop :=
  ∀ n, P6540735680393269996.a n = A255473 n

theorem P6540735680393269996.correct : P6540735680393269996.Spec := by
  intro n
  simp only [A255473]

end A255473

/-! ## A255473.P1066230227538404521

`∏{e}[A005940(n+1), A255474(#)]`
-/

namespace A255473.P1066230227538404521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A255474 (Nat.factorization (f1 n).natAbs p)

end

end A255473.P1066230227538404521

namespace A255473

/-- `∏{e}[A005940(n+1), A255474(#)]` -/
def P1066230227538404521.Spec : Prop :=
  ∀ n, P1066230227538404521.a n = A255473 n

end A255473

/-! ## A255473.P121503995844999114

`∏{e}[A250246(A252753(n)), A255474(#)]`
-/

namespace A255473.P121503995844999114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250246 (A252753 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A255474 (Nat.factorization (f1 n).natAbs p)

end

end A255473.P121503995844999114

namespace A255473

/-- `∏{e}[A250246(A252753(n)), A255474(#)]` -/
def P121503995844999114.Spec : Prop :=
  ∀ n, P121503995844999114.a n = A255473 n

end A255473

/-! ## A255473.P17356595349193219647

`A255295(n)-A093486(A255298(n))`
-/

namespace A255473.P17356595349193219647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255295 n - A093486 (A255298 n).toNat

end

end A255473.P17356595349193219647

namespace A255473

/-- `A255295(n)-A093486(A255298(n))` -/
def P17356595349193219647.Spec : Prop :=
  ∀ n, P17356595349193219647.a n = A255473 n

end A255473

/-! ## A255473.P952551566832189724

`A253100(n)-A241069(A278159(n))`
-/

namespace A255473.P952551566832189724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253100 n - A241069 (A278159 n).toNat

end

end A255473.P952551566832189724

namespace A255473

/-- `A253100(n)-A241069(A278159(n))` -/
def P952551566832189724.Spec : Prop :=
  ∀ n, P952551566832189724.a n = A255473 n

end A255473

/-!
# A255474: a(n) = A255473(2^n-1).

The programs for A255474, the canonical program `A255474.P13154987678627239269` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255474 has offset 0).

The definition of A255474 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255474.P1218289876777501448

`ogf((1-8x^2-16x^3)/(1-6x+4x^2+16x^3))`
-/

namespace A255474.P1218289876777501448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -8, -16] [1, -6, 4, 16] n

end

end A255474.P1218289876777501448

namespace A255474

/-- `ogf((1-8x^2-16x^3)/(1-6x+4x^2+16x^3))` -/
def P1218289876777501448.Spec : Prop :=
  ∀ n, P1218289876777501448.a n = A255474 n

/-- Found by the tactic `generating_function`. -/
theorem P1218289876777501448.correct : P1218289876777501448.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255474, Nat.add_sub_cancel, A255474.P1218289876777501448.a, A255474.P13154987678627239269.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A255474

/-! ## A255474.P13154987678627239269

`6*a(n-1)-4*a(n-2)-16*a(n-3)` with `a(0)=1, a(1)=6, a(2)=24, a(3)=88`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255474

/-- `6*a(n-1)-4*a(n-2)-16*a(n-3)` -/
def P13154987678627239269.Spec : Prop :=
  ∀ n, P13154987678627239269.a n = A255474 n

theorem P13154987678627239269.correct : P13154987678627239269.Spec := by
  intro n
  simp only [A255474]

end A255474

/-! ## A255474.P14631274113382019632

`A255473(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255474.P14631274113382019632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255473 (2 ^ n - 1)

end

end A255474.P14631274113382019632

namespace A255474

/-- `A255473(2^n-1)` -/
def P14631274113382019632.Spec : Prop :=
  ∀ n, P14631274113382019632.a n = A255474 n

end A255474

/-! ## A255474.P1880443181273496078

`or(4^n, A063727(n))`
-/

namespace A255474.P1880443181273496078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (4 ^ n : ℤ) (A063727 n)

end

end A255474.P1880443181273496078

namespace A255474

/-- `or(4^n, A063727(n))` -/
def P1880443181273496078.Spec : Prop :=
  ∀ n, P1880443181273496078.a n = A255474 n

end A255474

/-! ## A255474.P2939270865640081568

`A063727(n)+(2*A131577(n))²`
-/

namespace A255474.P2939270865640081568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063727 n + (2 * A131577 n) ^ 2

end

end A255474.P2939270865640081568

namespace A255474

/-- `A063727(n)+(2*A131577(n))²` -/
def P2939270865640081568.Spec : Prop :=
  ∀ n, P2939270865640081568.a n = A255474 n

end A255474

/-! ## A255474.P9079397925749737376

`or(A000079(n)², A085449(n+1))`
-/

namespace A255474.P9079397925749737376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000079 n ^ 2) (A085449 (n + 1))

end

end A255474.P9079397925749737376

namespace A255474

/-- `or(A000079(n)², A085449(n+1))` -/
def P9079397925749737376.Spec : Prop :=
  ∀ n, P9079397925749737376.a n = A255474 n

end A255474

/-! ## A255474.P14003475214515813216

`or(A063727(n), A131577(n+1)²)`
-/

namespace A255474.P14003475214515813216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A063727 n) (A131577 (n + 1) ^ 2)

end

end A255474.P14003475214515813216

namespace A255474

/-- `or(A063727(n), A131577(n+1)²)` -/
def P14003475214515813216.Spec : Prop :=
  ∀ n, P14003475214515813216.a n = A255474 n

end A255474

/-! ## A255474.P6229399605600010531

`record[or(A122803(n), A171648(n+1))]`
-/

namespace A255474.P6229399605600010531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A122803 n) (A171648 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255474.P6229399605600010531

namespace A255474

/-- `record[or(A122803(n), A171648(n+1))]` -/
def P6229399605600010531.Spec : Prop :=
  ∀ n, P6229399605600010531.a n = A255474 n

end A255474

/-! ## A255474.P18330064079418458022

`or(A000079(2*n), A085449(n+1))`
-/

namespace A255474.P18330064079418458022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000079 (2 * n)) (A085449 (n + 1))

end

end A255474.P18330064079418458022

namespace A255474

/-- `or(A000079(2*n), A085449(n+1))` -/
def P18330064079418458022.Spec : Prop :=
  ∀ n, P18330064079418458022.a n = A255474 n

end A255474

/-! ## A255474.P15459414748090074347

`or(A063727(n), A131577(2*n+1))`
-/

namespace A255474.P15459414748090074347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A063727 n) (A131577 (2 * n + 1))

end

end A255474.P15459414748090074347

namespace A255474

/-- `or(A063727(n), A131577(2*n+1))` -/
def P15459414748090074347.Spec : Prop :=
  ∀ n, P15459414748090074347.a n = A255474 n

end A255474

/-! ## A255474.P11022033811223492956

`or(∑[A084057(n)], A131577(n+1)²)`
-/

namespace A255474.P11022033811223492956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (∑ j ∈ Finset.range (n + 1), f1 j) (A131577 (n + 1) ^ 2)

end

end A255474.P11022033811223492956

namespace A255474

/-- `or(∑[A084057(n)], A131577(n+1)²)` -/
def P11022033811223492956.Spec : Prop :=
  ∀ n, P11022033811223492956.a n = A255474 n

end A255474

/-! ## A255474.P15677500645068148825

`A085449(n+1)+(2*A131577(n))²`
-/

namespace A255474.P15677500645068148825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085449 (n + 1) + (2 * A131577 n) ^ 2

end

end A255474.P15677500645068148825

namespace A255474

/-- `A085449(n+1)+(2*A131577(n))²` -/
def P15677500645068148825.Spec : Prop :=
  ∀ n, P15677500645068148825.a n = A255474 n

end A255474

/-! ## A255474.P3426614364533380405

`or(A122803(n)², A171648(2*n+1))`
-/

namespace A255474.P3426614364533380405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A122803 n ^ 2) (A171648 (2 * n + 1))

end

end A255474.P3426614364533380405

namespace A255474

/-- `or(A122803(n)², A171648(2*n+1))` -/
def P3426614364533380405.Spec : Prop :=
  ∀ n, P3426614364533380405.a n = A255474 n

end A255474

/-! ## A255474.P5704022421558873358

`or(∑[A084057(n)], A131577(2*n+1))`
-/

namespace A255474.P5704022421558873358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (∑ j ∈ Finset.range (n + 1), f1 j) (A131577 (2 * n + 1))

end

end A255474.P5704022421558873358

namespace A255474

/-- `or(∑[A084057(n)], A131577(2*n+1))` -/
def P5704022421558873358.Spec : Prop :=
  ∀ n, P5704022421558873358.a n = A255474 n

end A255474

/-! ## A255474.P4077526404723991587

`A085449(n+1)+2*A131577(2*n)`
-/

namespace A255474.P4077526404723991587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085449 (n + 1) + 2 * A131577 (2 * n)

end

end A255474.P4077526404723991587

namespace A255474

/-- `A085449(n+1)+2*A131577(2*n)` -/
def P4077526404723991587.Spec : Prop :=
  ∀ n, P4077526404723991587.a n = A255474 n

end A255474

/-! ## A255474.P3866366998829717603

`or(A122803(2*n), A171648(2*n+1))`
-/

namespace A255474.P3866366998829717603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A122803 (2 * n)) (A171648 (2 * n + 1))

end

end A255474.P3866366998829717603

namespace A255474

/-- `or(A122803(2*n), A171648(2*n+1))` -/
def P3866366998829717603.Spec : Prop :=
  ∀ n, P3866366998829717603.a n = A255474 n

end A255474

/-! ## A255474.P11687030326422044706

`2^n*or(A000045(n+1), A000079(n))`
-/

namespace A255474.P11687030326422044706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * Int.lor (A000045 (n + 1)) (A000079 n)

end

end A255474.P11687030326422044706

namespace A255474

/-- `2^n*or(A000045(n+1), A000079(n))` -/
def P11687030326422044706.Spec : Prop :=
  ∀ n, P11687030326422044706.a n = A255474 n

end A255474

/-! ## A255474.P781561480801097292

`or(∑[A203579(n)-1], A131577(n+1)²)`
-/

namespace A255474.P781561480801097292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203579 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (∑ j ∈ Finset.range (n + 1), f1 j) (A131577 (n + 1) ^ 2)

end

end A255474.P781561480801097292

namespace A255474

/-- `or(∑[A203579(n)-1], A131577(n+1)²)` -/
def P781561480801097292.Spec : Prop :=
  ∀ n, P781561480801097292.a n = A255474 n

end A255474

/-! ## A255474.P11314556253936989649

`or(∑[A203579(n)-1], A131577(2*n+1))`
-/

namespace A255474.P11314556253936989649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203579 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (∑ j ∈ Finset.range (n + 1), f1 j) (A131577 (2 * n + 1))

end

end A255474.P11314556253936989649

namespace A255474

/-- `or(∑[A203579(n)-1], A131577(2*n+1))` -/
def P11314556253936989649.Spec : Prop :=
  ∀ n, P11314556253936989649.a n = A255474 n

end A255474

/-! ## A255474.P4212275384453511870

`or(∑[2^(n-1)*A000032(n)], A131577(n+1)²)`
-/

namespace A255474.P4212275384453511870
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A000032 n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)) (A131577 (n + 1) ^ 2)

end

end A255474.P4212275384453511870

namespace A255474

/-- `or(∑[2^(n-1)*A000032(n)], A131577(n+1)²)` -/
def P4212275384453511870.Spec : Prop :=
  ∀ n, P4212275384453511870.a n = A255474 n

end A255474

/-!
# A255475: Number of ON cells after n generations of the odd-rule cellular automaton defined by OddRule 173 when started with a single ON cell.

The programs for A255475, there is no canonical definition to state claims against.
-/

/-! ## A255475.P10547412685273104025

`A096135(A255470(n))`
-/

namespace A255475.P10547412685273104025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096135 (A255470 n).toNat

end

end A255475.P10547412685273104025

/-! ## A255475.P16095209951133067287

`A255295(n)+A178798(A255304(n))`
-/

namespace A255475.P16095209951133067287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255295 n + A178798 (A255304 n).toNat

end

end A255475.P16095209951133067287

/-! ## A255475.P6282281529211394996

`A253100(n)-A178798(A255304(n))`
-/

namespace A255475.P6282281529211394996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253100 n - A178798 (A255304 n).toNat

end

end A255475.P6282281529211394996

/-! ## A255475.P8441554993318336309

`A255295(n)+A093486(A255298(n))/2`
-/

namespace A255475.P8441554993318336309
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255295 n : ℚ) + (A093486 (A255298 n).toNat : ℚ) / 2

end

end A255475.P8441554993318336309

/-! ## A255475.P2146215055682865085

`A247640(n)-A000122(A096681(3*n+1))`
-/

namespace A255475.P2146215055682865085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247640 n - A000122 (A096681 (3 * n + 1)).toNat

end

end A255475.P2146215055682865085

/-!
# A255476: A255475(2^n-1).

The programs for A255476, the canonical program `A255476.P9230251055671437727` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255476 has offset 0).

The definition of A255476 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255476.P9230251055671437727

`ogf((1+3x-5x^3-7x^4-17x^5-12x^6-3x^7-8x^8+12x^9)/(1-3x-6x^2+9x^3+9x^4+7x^5-2x^6-15x^7+4x^8+8x^9+8x^10))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255476

/-- `ogf((1+3x-5x^3-7x^4-17x^5-12x^6-3x^7-8x^8+12x^9)/(1-3x-6x^2+9x^3+9x^4+7x^5-2x^6-15x^7+4x^8+8x^9+8x^10))` -/
def P9230251055671437727.Spec : Prop :=
  ∀ n, P9230251055671437727.a n = A255476 n

theorem P9230251055671437727.correct : P9230251055671437727.Spec := by
  intro n
  simp only [A255476]

end A255476

/-! ## A255476.P17564075921766457081

`A255475(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255476.P17564075921766457081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255475 (2 ^ n - 1)

end

end A255476.P17564075921766457081

namespace A255476

/-- `A255475(2^n-1)` -/
def P17564075921766457081.Spec : Prop :=
  ∀ n, P17564075921766457081.a n = A255476 n

end A255476

/-! ## A255476.P14499168107462397257

`record[A255475(A255565(n))]`
-/

namespace A255476.P14499168107462397257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255475 (A255565 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255476.P14499168107462397257

namespace A255476

/-- `record[A255475(A255565(n))]` -/
def P14499168107462397257.Spec : Prop :=
  ∀ n, P14499168107462397257.a n = A255476 n

end A255476

/-! ## A255476.P11016802356866622119

`record[A036987(n)*A255475(n)]`
-/

namespace A255476.P11016802356866622119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 n * A255475 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255476.P11016802356866622119

namespace A255476

/-- `record[A036987(n)*A255475(n)]` -/
def P11016802356866622119.Spec : Prop :=
  ∀ n, P11016802356866622119.a n = A255476 n

end A255476

/-!
# A255478: The subsequence A255477(2^n-1).

The programs for A255478, there is no canonical definition to state claims against.
-/

/-! ## A255478.P6113036291204728252

`A255477(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255478.P6113036291204728252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255477 (2 ^ n - 1)

end

end A255478.P6113036291204728252

/-! ## A255478.P14489267318579153065

`record[A255477(∑{d}[n, #])]`
-/

namespace A255478.P14489267318579153065
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255477 (∑ d ∈ Nat.divisors (f2 n), d)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255478.P14489267318579153065

/-!
# A255479: Inverse permutation to A255582.

The programs for A255479, there is no canonical definition to state claims against.
-/

/-! ## A255479.P2543444167067554753

`A064664(n+1)-A255482(n+1)`
-/

namespace A255479.P2543444167067554753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064664 (n + 1) - A255482 (n + 1)

end

end A255479.P2543444167067554753

/-! ## A255479.P15737261990119545150

`A064421(n+1)+1-A255482(n+1)`
-/

namespace A255479.P15737261990119545150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064421 (n + 1) + (1 - A255482 (n + 1))

end

end A255479.P15737261990119545150

/-! ## A255479.P13111955651515445487

`A064664(n+1)+A134824(n)*A255482(n+1)`
-/

namespace A255479.P13111955651515445487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064664 (n + 1) + A134824 n * A255482 (n + 1)

end

end A255479.P13111955651515445487

/-! ## A255479.P10395811490944540350

`A064664(n+1)+A255482(n+1)*A260196(n)`
-/

namespace A255479.P10395811490944540350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064664 (n + 1) + A255482 (n + 1) * A260196 n

end

end A255479.P10395811490944540350

/-! ## A255479.P6015206253320698041

`A304526(n+1)+A304527(n+1)-A255482(n+1)`
-/

namespace A255479.P6015206253320698041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304526 (n + 1) + (A304527 (n + 1) - A255482 (n + 1))

end

end A255479.P6015206253320698041

/-! ## A255479.P6401065569896211684

`A323412(n+1)-(A323411(n+1)+A255482(n+1))`
-/

namespace A255479.P6401065569896211684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323412 (n + 1) - (A323411 (n + 1) + A255482 (n + 1))

end

end A255479.P6401065569896211684

/-! ## A255479.P11198215217043572236

`fo[A255582(n+1)-1]+1`
-/

namespace A255479.P11198215217043572236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255582 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A255479.P11198215217043572236

/-!
# A255480: a(n) = gcd(b(n),b(n-2)), where b(n) = A255582(n).

The programs for A255480, there is no canonical definition to state claims against.
-/

/-! ## A255480.P5633619858844854077

`gcd(A255582(n+1), A255582(n+3))`
-/

namespace A255480.P5633619858844854077
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A255582 (n + 1)) (A255582 (n + 3))

end

end A255480.P5633619858844854077

/-!
# A255481: a(n) = gcd(b(n),b(n-1)), where b(n) = A255582(n).

The programs for A255481, there is no canonical definition to state claims against.
-/

/-! ## A255481.P3345433731580958551

`gcd(A255582(n+1), A255582(n+2))`
-/

namespace A255481.P3345433731580958551
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A255582 (n + 1)) (A255582 (n + 2))

end

end A255481.P3345433731580958551

/-! ## A255481.P21818761140021665

`gcd(A000196(A140136(n+1)), A302243(n))`
-/

namespace A255481.P21818761140021665
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000196 (A140136 (n + 1)).toNat) (A302243 n)

end

end A255481.P21818761140021665

/-! ## A255481.P1338454949526220559

`A007318(and(A097157(n+3), A097158(n+12)))`
-/

namespace A255481.P1338454949526220559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (Int.land (A097157 (n + 3)) (A097158 (n + 12))).toNat

end

end A255481.P1338454949526220559

/-! ## A255481.P7983146994453362889

`A118914(or(A124418(n+4), A135668(n+1)))`
-/

namespace A255481.P7983146994453362889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118914 (Int.lor (A124418 (n + 4)) (A135668 (n + 1))).toNat

end

end A255481.P7983146994453362889

/-!
# A255482: a(n) = A064664(n)-A255479(n).

The programs for A255482, there is no canonical definition to state claims against.
-/

/-! ## A255482.P11369884553884246035

`A064664(n+1)-A255479(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255482.P11369884553884246035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064664 (n + 1) - A255479 (n + 1)

end

end A255482.P11369884553884246035

/-! ## A255482.P15956280968522922667

`A064421(n+1)+1-A255479(n+1)`
-/

namespace A255482.P15956280968522922667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064421 (n + 1) + (1 - A255479 (n + 1))

end

end A255482.P15956280968522922667

/-! ## A255482.P16847301965862500764

`∑{d}[n+1, A304526(#)]-A255479(n+1)`
-/

namespace A255482.P16847301965862500764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A304526 d - A255479 (n + 1)

end

end A255482.P16847301965862500764

/-! ## A255482.P6435377636981294099

`∑{d}[n+1, #*A349617((n+1)/#)]-A255479(n+1)`
-/

namespace A255482.P6435377636981294099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A349617 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat - A255479 (n + 1)

end

end A255482.P6435377636981294099

/-! ## A255482.P18045487718824580951

`A304526(n+1)+A304527(n+1)-A255479(n+1)`
-/

namespace A255482.P18045487718824580951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304526 (n + 1) + (A304527 (n + 1) - A255479 (n + 1))

end

end A255482.P18045487718824580951

/-! ## A255482.P11452746473797399044

`A323412(n+1)-(A323411(n+1)+A255479(n+1))`
-/

namespace A255482.P11452746473797399044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323412 (n + 1) - (A323411 (n + 1) + A255479 (n + 1))

end

end A255482.P11452746473797399044

/-! ## A255482.P836547211987803168

`∑{d}[n+1, A064413(#)*A349614((n+1)/#)]-A255479(n+1)`
-/

namespace A255482.P836547211987803168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A064413 d * A349614 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat - A255479 (n + 1)

end

end A255482.P836547211987803168

/-! ## A255482.P7048244167164062751

`A064421(n+1)-A023443(A255479(n+1))`
-/

namespace A255482.P7048244167164062751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064421 (n + 1) - A023443 (A255479 (n + 1)).toNat

end

end A255482.P7048244167164062751

/-!
# A255483: Infinite square array read by antidiagonals downwards: T(0,m) = prime(m), m >= 1; for n >= 1, T(n,m) = T(n-1,m)*T(n-1,m+1)/gcd(T(n-1,m), T(n-1,m+1))^2, m >= 1.

The programs for A255483, there is no canonical definition to state claims against.
-/

/-! ## A255483.P2946699909832434927

`A007913(A066117(n+1))`
-/

namespace A255483.P2946699909832434927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A066117 (n + 1)).toNat

end

end A255483.P2946699909832434927

/-! ## A255483.P16731690135208810772

`A276578(A061579(n))`
-/

namespace A255483.P16731690135208810772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276578 (A061579 n).toNat

end

end A255483.P16731690135208810772

/-! ## A255483.P7795885714836411053

`A365810(A276618(n))`
-/

namespace A255483.P7795885714836411053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365810 (A276618 n).toNat

end

end A255483.P7795885714836411053

/-! ## A255483.P6273298781767998473

`A019565(A099884(n))`
-/

namespace A255483.P6273298781767998473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (A099884 n).toNat

end

end A255483.P6273298781767998473

/-!
# A255484: a(n) = Product_{k=0..n} prime(k+1)*(binomial(n,k) mod 2).

The programs for A255484, there is no canonical definition to state claims against.
-/

/-! ## A255484.P3311891869488526226

`char[2^n-1]*A123098(n)`
-/

namespace A255484.P3311891869488526226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A123098 n

end

end A255484.P3311891869488526226

/-! ## A255484.P2566280294164191391

`char[2^n-1]*A002110(2^val(n+1, 2))`
-/

namespace A255484.P2566280294164191391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A002110 (2 ^ SequenceMachineLib.valuation (n + 1) 2)

end

end A255484.P2566280294164191391

/-! ## A255484.P13083848021201235720

`char[2^n-1]*A002110(2^∑{e}[n+1, #])`
-/

namespace A255484.P13083848021201235720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A002110 (2 ^ (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p))

end

end A255484.P13083848021201235720

/-! ## A255484.P2186427814534634768

`A002110(A046523(n+1))*A036987(n)`
-/

namespace A255484.P2186427814534634768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (A046523 (n + 1)).toNat * A036987 n

end

end A255484.P2186427814534634768

/-! ## A255484.P13192404110294176864

`A002110(A034699(n+1))*A036987(n)`
-/

namespace A255484.P13192404110294176864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (A034699 (n + 1)).toNat * A036987 n

end

end A255484.P13192404110294176864

/-! ## A255484.P13733963559485727379

`A002110(A053585(n+1))*A036987(n)`
-/

namespace A255484.P13733963559485727379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (A053585 (n + 1)).toNat * A036987 n

end

end A255484.P13733963559485727379

/-! ## A255484.P16001468505405154035

`A002110(A330691(n+1))*A036987(n)`
-/

namespace A255484.P16001468505405154035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (A330691 (n + 1)).toNat * A036987 n

end

end A255484.P16001468505405154035

/-! ## A255484.P4786206875785139704

`A002110(A330741(n+1))*A036987(n)`
-/

namespace A255484.P4786206875785139704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (A330741 (n + 1)).toNat * A036987 n

end

end A255484.P4786206875785139704

/-! ## A255484.P11879498521684988527

`A002110(A036987(n)+n)*A036987(n)`
-/

namespace A255484.P11879498521684988527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (A036987 n + (n : ℤ)).toNat * A036987 n

end

end A255484.P11879498521684988527

/-! ## A255484.P11629580696969982420

`lcm(A002110(A319626(n+1)), A069517(n+1))`
-/

namespace A255484.P11629580696969982420
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A002110 (A319626 (n + 1)).toNat) (A069517 (n + 1))

end

end A255484.P11629580696969982420

/-!
# A255487: Number of polyhypercubes or 4-dimensional polyominoes with n cells (regarding mirror-images as distinct).

The programs for A255487, there is no canonical definition to state claims against.
-/

/-! ## A255487.P5464492938900848405

`A305194(A262146(n))`
-/

namespace A255487.P5464492938900848405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305194 (A262146 n).toNat

end

end A255487.P5464492938900848405

/-! ## A255487.P7370536713394993902

`A371128(A000292(n))-((n²-n)*(n-2)/6-floor(n/2*floor(((n-1)/2)²)))`
-/

namespace A255487.P7370536713394993902
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A371128 (A000292 n).toNat : ℚ) - ((((n ^ 2 : ℤ) - (n : ℤ)) * ((n : ℤ) - 2) : ℚ) / 6 - (⌊(n : ℚ) / 2 * (⌊(((n : ℤ) - 1 : ℚ) / 2) ^ 2⌋ : ℚ)⌋ : ℚ))

end

end A255487.P7370536713394993902

/-!
# A255489: Row 3 of array in A211400.

The programs for A255489, there is no canonical definition to state claims against.
-/

/-! ## A255489.P16951295466824047479

`A211400(∑[n+2]+4)`
-/

namespace A255489.P16951295466824047479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211400 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A255489.P16951295466824047479

/-! ## A255489.P10609780851419574980

`record[A211400(∑[A300708(n)])]`
-/

namespace A255489.P10609780851419574980
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300708 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211400 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255489.P10609780851419574980

/-!
# A255490: The subsequence A247649(2^n-1).

The programs for A255490, the canonical program `A255490.P17963078492609677935` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255490 has offset 0).

The definition of A255490 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255490.P17963078492609677935

`ogf((1+5x+4x^2+4x^3)/(1-3x^2-4x^4))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255490

/-- `ogf((1+5x+4x^2+4x^3)/(1-3x^2-4x^4))` -/
def P17963078492609677935.Spec : Prop :=
  ∀ n, P17963078492609677935.a n = A255490 n

theorem P17963078492609677935.correct : P17963078492609677935.Spec := by
  intro n
  simp only [A255490]

end A255490

/-! ## A255490.P12766628435126337112

`A247649(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255490.P12766628435126337112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247649 (2 ^ n - 1)

end

end A255490.P12766628435126337112

namespace A255490

/-- `A247649(2^n-1)` -/
def P12766628435126337112.Spec : Prop :=
  ∀ n, P12766628435126337112.a n = A255490 n

end A255490

/-! ## A255490.P13741243257840323374

`xor(A120462(n), A133190(n))`
-/

namespace A255490.P13741243257840323374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A120462 n) (A133190 n)

end

end A255490.P13741243257840323374

namespace A255490

/-- `xor(A120462(n), A133190(n))` -/
def P13741243257840323374.Spec : Prop :=
  ∀ n, P13741243257840323374.a n = A255490 n

end A255490

/-! ## A255490.P9177647287165044675

`or(1, ∑[A007910(A014681(n))])`
-/

namespace A255490.P9177647287165044675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007910 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A255490.P9177647287165044675

namespace A255490

/-- `or(1, ∑[A007910(A014681(n))])` -/
def P9177647287165044675.Spec : Prop :=
  ∀ n, P9177647287165044675.a n = A255490 n

end A255490

/-! ## A255490.P17528420877035143153

`xor(lcm(4, A000975(n)), A190569(n))`
-/

namespace A255490.P17528420877035143153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.lcm 4 (A000975 n) : ℤ) (A190569 n)

end

end A255490.P17528420877035143153

namespace A255490

/-- `xor(lcm(4, A000975(n)), A190569(n))` -/
def P17528420877035143153.Spec : Prop :=
  ∀ n, P17528420877035143153.a n = A255490 n

end A255490

/-! ## A255490.P7667484929273463548

`abs(A007909(n)+Δ[A077925(n)])`
-/

namespace A255490.P7667484929273463548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077925 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A007909 n + (f1 (n + 1) - f1 n)|

end

end A255490.P7667484929273463548

namespace A255490

/-- `abs(A007909(n)+Δ[A077925(n)])` -/
def P7667484929273463548.Spec : Prop :=
  ∀ n, P7667484929273463548.a n = A255490 n

end A255490

/-! ## A255490.P4055744820073444053

`Δ[floor(A137208(n+4)/10)]`
-/

namespace A255490.P4055744820073444053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A137208 (n + 4) : ℚ) / 10⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255490.P4055744820073444053

namespace A255490

/-- `Δ[floor(A137208(n+4)/10)]` -/
def P4055744820073444053.Spec : Prop :=
  ∀ n, P4055744820073444053.a n = A255490 n

end A255490

/-!
# A255491: Numbers k such that 90*k+1 is composite.

The programs for A255491, the canonical program `A255491.P2330972664583893737` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255491 has offset 1).

The definition of A255491 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255491.P2330972664583893737

`comp[A181732(1+n)-1]+1`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A255491

/-- `comp[A181732(1+n)-1]+1` -/
def P2330972664583893737.Spec : Prop :=
  ∀ n, (P2330972664583893737.a n : ℤ) = A255491 (n + 1)

theorem P2330972664583893737.correct : P2330972664583893737.Spec := by
  intro n
  simp only [A255491, Nat.add_sub_cancel]

end A255491

/-! ## A255491.P14117325005487916269

`eq[char[A181732(n+1)], A000007(n)]`
-/

namespace A255491.P14117325005487916269
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181732 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A255491.P14117325005487916269

namespace A255491

/-- `eq[char[A181732(n+1)], A000007(n)]` -/
def P14117325005487916269.Spec : Prop :=
  ∀ n, (P14117325005487916269.a n : ℤ) = A255491 (n + 1)

end A255491

/-! ## A255491.P18332203557907376572

`eq[char[A181732(n+1)], A000038(n)]`
-/

namespace A255491.P18332203557907376572
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181732 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A255491.P18332203557907376572

namespace A255491

/-- `eq[char[A181732(n+1)], A000038(n)]` -/
def P18332203557907376572.Spec : Prop :=
  ∀ n, (P18332203557907376572.a n : ℤ) = A255491 (n + 1)

end A255491

/-! ## A255491.P17504793865913069630

`lt[1, A001222(9*10*n+1)]`
-/

namespace A255491.P17504793865913069630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (9 * (10 * n) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A255491.P17504793865913069630

namespace A255491

/-- `lt[1, A001222(9*10*n+1)]` -/
def P17504793865913069630.Spec : Prop :=
  ∀ n, (P17504793865913069630.a n : ℤ) = A255491 (n + 1)

end A255491

/-! ## A255491.P12436958290697388449

`eq[1, floor(atan(A001222(90*n+1)))]`
-/

namespace A255491.P12436958290697388449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (A001222 (90 * n + 1) : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255491.P12436958290697388449

namespace A255491

/-- `eq[1, floor(atan(A001222(90*n+1)))]` -/
def P12436958290697388449.Spec : Prop :=
  ∀ n, (P12436958290697388449.a n : ℤ) = A255491 (n + 1)

end A255491

/-! ## A255491.P13543682869240639249

`lt[2, A000005(A128470(3*n))]`
-/

namespace A255491.P13543682869240639249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A128470 (3 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A255491.P13543682869240639249

namespace A255491

/-- `lt[2, A000005(A128470(3*n))]` -/
def P13543682869240639249.Spec : Prop :=
  ∀ n, (P13543682869240639249.a n : ℤ) = A255491 (n + 1)

end A255491

/-! ## A255491.P14122414873968744784

`eq[1, A167866(A001222(90*n+1))]`
-/

namespace A255491.P14122414873968744784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167866 (A001222 (90 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255491.P14122414873968744784

namespace A255491

/-- `eq[1, A167866(A001222(90*n+1))]` -/
def P14122414873968744784.Spec : Prop :=
  ∀ n, (P14122414873968744784.a n : ℤ) = A255491 (n + 1)

end A255491

/-! ## A255491.P14501477636538177135

`eq[A007599(A001222(90*n+1)), A054977(n)]`
-/

namespace A255491.P14501477636538177135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007599 (A001222 (90 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A255491.P14501477636538177135

namespace A255491

/-- `eq[A007599(A001222(90*n+1)), A054977(n)]` -/
def P14501477636538177135.Spec : Prop :=
  ∀ n, (P14501477636538177135.a n : ℤ) = A255491 (n + 1)

end A255491

/-! ## A255491.P179408447999838848

`eq[A007599(A001222(90*n+1)), A057427(n)]`
-/

namespace A255491.P179408447999838848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007599 (A001222 (90 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A255491.P179408447999838848

namespace A255491

/-- `eq[A007599(A001222(90*n+1)), A057427(n)]` -/
def P179408447999838848.Spec : Prop :=
  ∀ n, (P179408447999838848.a n : ℤ) = A255491 (n + 1)

end A255491

/-! ## A255491.P16590249292851848704

`record[(A000007(n)+n)^A167866(A001222(90*n+1))]`
-/

namespace A255491.P16590249292851848704
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000007 n + (n : ℤ) : ℚ) ^ (A167866 (A001222 (90 * n + 1)).toNat : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255491.P16590249292851848704

namespace A255491

/-- `record[(A000007(n)+n)^A167866(A001222(90*n+1))]` -/
def P16590249292851848704.Spec : Prop :=
  ∀ n, P16590249292851848704.a n = (A255491 (n + 1) : ℚ)

end A255491

/-! ## A255491.P8316432348162830842

`eq[1, A323162(90*n+1)]`
-/

namespace A255491.P8316432348162830842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323162 (90 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255491.P8316432348162830842

namespace A255491

/-- `eq[1, A323162(90*n+1)]` -/
def P8316432348162830842.Spec : Prop :=
  ∀ n, (P8316432348162830842.a n : ℤ) = A255491 (n + 1)

end A255491

/-!
# A255492: Sixth diagonal of triangle in A056588.

The programs for A255492, there is no canonical definition to state claims against.
-/

/-! ## A255492.P16008015059949484136

`abs(A056588(Δ[A023551(n+1)]))`
-/

namespace A255492.P16008015059949484136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023551 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A056588 (f1 (n + 1) - f1 n).toNat|

end

end A255492.P16008015059949484136

/-! ## A255492.P1561623431952759068

`abs(A056588(Δ[A026054(n+3)]))`
-/

namespace A255492.P1561623431952759068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026054 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A056588 (f1 (n + 1) - f1 n).toNat|

end

end A255492.P1561623431952759068

/-! ## A255492.P15688197385921055463

`A056588(Δ[A026054(n+3)])*A087960(n)`
-/

namespace A255492.P15688197385921055463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026054 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056588 (f1 (n + 1) - f1 n).toNat * A087960 n

end

end A255492.P15688197385921055463

/-! ## A255492.P18080425376399199067

`A323510(2*n+1)-A056588(A056115(n)+20)`
-/

namespace A255492.P18080425376399199067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323510 (2 * n + 1) - A056588 (A056115 n + 20).toNat

end

end A255492.P18080425376399199067

/-!
# A255494: Triangle read by rows: coefficients of numerator of generating functions for powers of Pell numbers.

The programs for A255494, there is no canonical definition to state claims against.
-/

/-! ## A255494.P4956971979300539311

`A022167(n)-A055668(A146902(n+1))`
-/

namespace A255494.P4956971979300539311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 n - A055668 (A146902 (n + 1)).toNat

end

end A255494.P4956971979300539311

/-! ## A255494.P16612795530290901244

`A022167(n)-A299905(A013610(n))`
-/

namespace A255494.P16612795530290901244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 n - A299905 (A013610 n).toNat

end

end A255494.P16612795530290901244

/-! ## A255494.P8488636394728035832

`A022167(n)-A335460(∑[A002865(n)])`
-/

namespace A255494.P8488636394728035832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 n - A335460 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A255494.P8488636394728035832

/-! ## A255494.P5976287312370475257

`A022167(n)-A151795(A179070(n+1))`
-/

namespace A255494.P5976287312370475257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 n - A151795 (A179070 (n + 1)).toNat

end

end A255494.P5976287312370475257

/-! ## A255494.P11884677518559787532

`A022167(n)-A318950(A087681(n+1))`
-/

namespace A255494.P11884677518559787532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 n - A318950 (A087681 (n + 1)).toNat

end

end A255494.P11884677518559787532

/-!
# A255495: 2nd diagonal of triangle in A255494.

The programs for A255495, the canonical program `A255495.P12724747932708788941` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255495 has offset 0).

The definition of A255495 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255495.P12724747932708788941

`ogf((1-x+4x^2)/(1-14x+56x^2-14x^3-189x^4-84x^5+20x^6))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255495

/-- `ogf((1-x+4x^2)/(1-14x+56x^2-14x^3-189x^4-84x^5+20x^6))` -/
def P12724747932708788941.Spec : Prop :=
  ∀ n, P12724747932708788941.a n = A255495 n

theorem P12724747932708788941.correct : P12724747932708788941.Spec := by
  intro n
  simp only [A255495]

end A255495

/-! ## A255495.P16192114520408879574

`A255494(∑[n+2]+3)`
-/

namespace A255495.P16192114520408879574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255494 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A255495.P16192114520408879574

namespace A255495

/-- `A255494(∑[n+2]+3)` -/
def P16192114520408879574.Spec : Prop :=
  ∀ n, P16192114520408879574.a n = A255495 n

end A255495

/-!
# A255496: 3rd diagonal of triangle in A255494.

The programs for A255496, there is no canonical definition to state claims against.
-/

/-! ## A255496.P10160277981326906013

`A255494(∑[n+3]+6)`
-/

namespace A255496.P10160277981326906013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255494 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A255496.P10160277981326906013

/-! ## A255496.P299874413813371608

`record[A255494(A198464(n+1)-2)]`
-/

namespace A255496.P299874413813371608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255494 (A198464 (n + 1) - 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255496.P299874413813371608

/-!
# A255497: 4th diagonal of triangle in A255494.

The programs for A255497, there is no canonical definition to state claims against.
-/

/-! ## A255497.P10328946684668471648

`A255494(A155212(n)+12)`
-/

namespace A255497.P10328946684668471648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255494 (A155212 n + 12).toNat

end

end A255497.P10328946684668471648

/-!
# A255498: 5th diagonal of triangle in A255494.

The programs for A255498, there is no canonical definition to state claims against.
-/

/-! ## A255498.P14375990480040764691

`70*a(n-1)+A000129(n+1)*A255497(n)` with `a(0)=1`
-/

namespace A255498.P14375990480040764691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  70 * a (n - 1) + A000129 (n + 1) * A255497 n

end

end A255498.P14375990480040764691

/-! ## A255498.P2435529741485863854

`A255494(A167499(n+4))`
-/

namespace A255498.P2435529741485863854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255494 (A167499 (n + 4)).toNat

end

end A255498.P2435529741485863854

/-!
# A255499: a(n) = (n^4 + 2*n^3 - n^2)/2.

The programs for A255499, the canonical program `A255499.P9730518709992422601` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255499 has offset 0).

The definition of A255499 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n^4+2*n^3-n²)/2` (program `A255499.P8812838451648780067`, by `A255499.P8812838451648780067.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A255499.P14592283711924989446

`n²*(n²+2*n-1)/2`
-/

namespace A255499.P14592283711924989446
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * ((n ^ 2 + 2 * n : ℤ) - 1) : ℚ) / 2

end

end A255499.P14592283711924989446

namespace A255499

/-- `n²*(n²+2*n-1)/2` -/
def P14592283711924989446.Spec : Prop :=
  ∀ n, P14592283711924989446.a n = (A255499 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14592283711924989446.correct : P14592283711924989446.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A255499, Nat.add_sub_cancel, A255499.P14592283711924989446.a, A255499.P9730518709992422601.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A255499, Nat.add_sub_cancel, A255499.P14592283711924989446.a, A255499.P9730518709992422601.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A255499

/-! ## A255499.P12482185365694320847

`ogf((x+9x^2+3x^3-x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A255499.P12482185365694320847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 9, 3, -1] [1, -5, 10, -10, 5, -1] n

end

end A255499.P12482185365694320847

namespace A255499

/-- `ogf((x+9x^2+3x^3-x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P12482185365694320847.Spec : Prop :=
  ∀ n, P12482185365694320847.a n = A255499 n

/-- Found by the tactic `generating_function`. -/
theorem P12482185365694320847.correct : P12482185365694320847.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255499, Nat.add_sub_cancel, A255499.P12482185365694320847.a, A255499.P9730518709992422601.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A255499

/-! ## A255499.P8812838451648780067

`(n^4+2*n^3-n²)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255499.P8812838451648780067
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 4 + 2 * n ^ 3 : ℤ) - (n ^ 2 : ℤ) : ℚ) / 2

end

end A255499.P8812838451648780067

namespace A255499

/-- `(n^4+2*n^3-n²)/2` -/
def P8812838451648780067.Spec : Prop :=
  ∀ n, P8812838451648780067.a n = (A255499 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8812838451648780067.correct : P8812838451648780067.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A255499, Nat.add_sub_cancel, A255499.P8812838451648780067.a, A255499.P9730518709992422601.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A255499, Nat.add_sub_cancel, A255499.P8812838451648780067.a, A255499.P9730518709992422601.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A255499

/-! ## A255499.P9730518709992422601

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=14, a(3)=63, a(4)=184`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A255499

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P9730518709992422601.Spec : Prop :=
  ∀ n, P9730518709992422601.a n = A255499 n

theorem P9730518709992422601.correct : P9730518709992422601.Spec := by
  intro n
  simp only [A255499]

end A255499

/-! ## A255499.P14697004226382303687

`n^3+C(n², 2)`
-/

namespace A255499.P14697004226382303687
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3 + Nat.choose (n ^ 2) 2

end

end A255499.P14697004226382303687

namespace A255499

/-- `n^3+C(n², 2)` -/
def P14697004226382303687.Spec : Prop :=
  ∀ n, (P14697004226382303687.a n : ℤ) = A255499 n

end A255499

/-! ## A255499.P10099968005999513692

`4*C(∑[n], 2)+n`
-/

namespace A255499.P10099968005999513692
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 + n

end

end A255499.P10099968005999513692

namespace A255499

/-- `4*C(∑[n], 2)+n` -/
def P10099968005999513692.Spec : Prop :=
  ∀ n, (P10099968005999513692.a n : ℤ) = A255499 n

end A255499

/-! ## A255499.P13124876261786366837

`lcm((n+1)²-2, n²)/2`
-/

namespace A255499.P13124876261786366837
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (((n + 1) ^ 2 : ℤ) - 2) (n ^ 2 : ℤ) : ℚ) / 2

end

end A255499.P13124876261786366837

namespace A255499

/-- `lcm((n+1)²-2, n²)/2` -/
def P13124876261786366837.Spec : Prop :=
  ∀ n, P13124876261786366837.a n = (A255499 n : ℚ)

end A255499

/-! ## A255499.P9275602916716603975

`n*((n+3)*C(n, 2)+n)`
-/

namespace A255499.P9275602916716603975
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * ((n + 3) * Nat.choose n 2 + n)

end

end A255499.P9275602916716603975

namespace A255499

/-- `n*((n+3)*C(n, 2)+n)` -/
def P9275602916716603975.Spec : Prop :=
  ∀ n, (P9275602916716603975.a n : ℤ) = A255499 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9275602916716603975.correct : P9275602916716603975.Spec := by
  sequence_tactic Tactics.keepers_merged [A255499] [A255499.P9275602916716603975.a, A255499.P9730518709992422601.a] []

end A255499

/-! ## A255499.P10029907060086791162

`n*∑[∑[a(n-1)+3]]` with `a(0)=0, a(1)=1, a(2)=5`
-/

namespace A255499.P10029907060086791162
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 5] fun n f2 =>
  f2 (n - 1) + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A255499.P10029907060086791162

namespace A255499

/-- `n*∑[∑[a(n-1)+3]]` -/
def P10029907060086791162.Spec : Prop :=
  ∀ n, (P10029907060086791162.a n : ℤ) = A255499 n

end A255499

/-! ## A255499.P17639922526038905389

`n*(1-∑[∑[a(n-1)-3]])` with `a(0)=1`
-/

namespace A255499.P17639922526038905389
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) - 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (1 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A255499.P17639922526038905389

namespace A255499

/-- `n*(1-∑[∑[a(n-1)-3]])` -/
def P17639922526038905389.Spec : Prop :=
  ∀ n, P17639922526038905389.a n = A255499 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17639922526038905389.correct : P17639922526038905389.Spec := by
  sequence_tactic Tactics.keepers_merged [A255499] [A255499.P17639922526038905389.f2, A255499.P17639922526038905389.f1, A255499.P17639922526038905389.a, A255499.P9730518709992422601.a] []

end A255499

/-! ## A255499.P10267899807367817821

`n²²-(a(n-1)+(n-1)²)` with `a(0)=0`
-/

namespace A255499.P10267899807367817821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((n ^ 2) ^ 2 : ℤ) - (a (n - 1) + ((n : ℤ) - 1) ^ 2)

end

end A255499.P10267899807367817821

namespace A255499

/-- `n²²-(a(n-1)+(n-1)²)` -/
def P10267899807367817821.Spec : Prop :=
  ∀ n, P10267899807367817821.a n = A255499 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10267899807367817821.correct : P10267899807367817821.Spec := by
  sequence_tactic Tactics.keepers_merged [A255499] [A255499.P10267899807367817821.a, A255499.P9730518709992422601.a] []

end A255499

/-! ## A255499.P3625810895678856114

`A163102(n)-n²`
-/

namespace A255499.P3625810895678856114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163102 n - (n ^ 2 : ℤ)

end

end A255499.P3625810895678856114

namespace A255499

/-- `A163102(n)-n²` -/
def P3625810895678856114.Spec : Prop :=
  ∀ n, P3625810895678856114.a n = A255499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3625810895678856114.correct : P3625810895678856114.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255499] [A255499.P3625810895678856114.a, A255499.P9730518709992422601.a] [A163102, A163102.P18078649972256092389.a]

end A255499

/-! ## A255499.P1518623381347694820

`n*(A006002(n)-n)`
-/

namespace A255499.P1518623381347694820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A006002 n - (n : ℤ))

end

end A255499.P1518623381347694820

namespace A255499

/-- `n*(A006002(n)-n)` -/
def P1518623381347694820.Spec : Prop :=
  ∀ n, P1518623381347694820.a n = A255499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1518623381347694820.correct : P1518623381347694820.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255499] [A255499.P1518623381347694820.a, A255499.P9730518709992422601.a] [A006002, A006002.P5274110491547706922.a]

end A255499

/-! ## A255499.P8155567647671894162

`A085740(n)+∑[n]²`
-/

namespace A255499.P8155567647671894162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085740 n + (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ)

end

end A255499.P8155567647671894162

namespace A255499

/-- `A085740(n)+∑[n]²` -/
def P8155567647671894162.Spec : Prop :=
  ∀ n, P8155567647671894162.a n = A255499 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8155567647671894162.correct : P8155567647671894162.Spec := by
  sequence_tactic Tactics.window7_closers_references [A255499] [A255499.P8155567647671894162.f1, A255499.P8155567647671894162.a, A255499.P9730518709992422601.a] [A085740, A085740.P12390223736004590739.a]

end A255499

/-! ## A255499.P13922317917955109427

`∑[A033431(n)]-n²`
-/

namespace A255499.P13922317917955109427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033431 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n ^ 2 : ℤ)

end

end A255499.P13922317917955109427

namespace A255499

/-- `∑[A033431(n)]-n²` -/
def P13922317917955109427.Spec : Prop :=
  ∀ n, P13922317917955109427.a n = A255499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13922317917955109427.correct : P13922317917955109427.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255499] [A255499.P13922317917955109427.f1, A255499.P13922317917955109427.a, A255499.P9730518709992422601.a] [A033431, A033431.P14261726496554658204.a]

end A255499

/-! ## A255499.P11324713612584803067

`n*(A212343(n+2)+n)`
-/

namespace A255499.P11324713612584803067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A212343 (n + 2) + (n : ℤ))

end

end A255499.P11324713612584803067

namespace A255499

/-- `n*(A212343(n+2)+n)` -/
def P11324713612584803067.Spec : Prop :=
  ∀ n, P11324713612584803067.a n = A255499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11324713612584803067.correct : P11324713612584803067.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255499] [A255499.P11324713612584803067.a, A255499.P9730518709992422601.a] [A212343, A212343.P2355075321523118121.a]

end A255499

/-! ## A255499.P6249704547827346928

`A060783(n)+A001107(n)`
-/

namespace A255499.P6249704547827346928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060783 n + A001107 n

end

end A255499.P6249704547827346928

namespace A255499

/-- `A060783(n)+A001107(n)` -/
def P6249704547827346928.Spec : Prop :=
  ∀ n, P6249704547827346928.a n = A255499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6249704547827346928.correct : P6249704547827346928.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255499] [A255499.P6249704547827346928.a, A255499.P9730518709992422601.a] [A001107, A001107.P15766833630772781234.a, A060783, A060783.P5662783339508338159.a]

end A255499

/-! ## A255499.P11129001077259677680

`A045991(n)+A037270(n)`
-/

namespace A255499.P11129001077259677680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045991 n + A037270 n

end

end A255499.P11129001077259677680

namespace A255499

/-- `A045991(n)+A037270(n)` -/
def P11129001077259677680.Spec : Prop :=
  ∀ n, P11129001077259677680.a n = A255499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11129001077259677680.correct : P11129001077259677680.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255499] [A255499.P11129001077259677680.a, A255499.P9730518709992422601.a] [A037270, A037270.P2151832567254615611.a, A045991, A045991.P16915764248010155243.a]

end A255499

/-! ## A255499.P5350008729937879789

`A160378(n)+A027441(n)`
-/

namespace A255499.P5350008729937879789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160378 n + A027441 n

end

end A255499.P5350008729937879789

namespace A255499

/-- `A160378(n)+A027441(n)` -/
def P5350008729937879789.Spec : Prop :=
  ∀ n, P5350008729937879789.a n = A255499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5350008729937879789.correct : P5350008729937879789.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255499] [A255499.P5350008729937879789.a, A255499.P9730518709992422601.a] [A027441, A027441.P15301790606305427808.a, A160378, A160378.P10733098556939573286.a]

end A255499

/-! ## A255499.P14660766577721666717

`A212135(n)+A059722(n)`
-/

namespace A255499.P14660766577721666717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212135 n + A059722 n

end

end A255499.P14660766577721666717

namespace A255499

/-- `A212135(n)+A059722(n)` -/
def P14660766577721666717.Spec : Prop :=
  ∀ n, P14660766577721666717.a n = A255499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14660766577721666717.correct : P14660766577721666717.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255499] [A255499.P14660766577721666717.a, A255499.P9730518709992422601.a] [A059722, A059722.P11059442351168334169.a, A212135, A212135.P13883141854860914440.a]

end A255499

