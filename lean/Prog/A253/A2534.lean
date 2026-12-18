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
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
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
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C011
import Seq.Opaque.C014
import Seq.Opaque.C015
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A253400: Number of (n+1)X(1+1) 0..2 arrays with every 2X2 subblock diagonal maximum plus antidiagonal minimum unequal to its neighbors horizontally, vertically and ne+sw antidiagonally.

The programs for A253400, there is no canonical definition to state claims against.
-/

/-! ## A253400.P8620487895571087132

`A253407(∑[n]+1)`
-/

namespace A253400.P8620487895571087132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253407 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A253400.P8620487895571087132

/-! ## A253400.P15125921456660396575

`record[A253407(n+1)/A013612(n)]`
-/

namespace A253400.P15125921456660396575
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253407 (n + 1) : ℚ) / (A013612 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253400.P15125921456660396575

/-! ## A253400.P6611116623838285125

`record[A253407(n+1)/A074909(n)]`
-/

namespace A253400.P6611116623838285125
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253407 (n + 1) : ℚ) / (A074909 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253400.P6611116623838285125

/-! ## A253400.P1684953376886429209

`record[A253407(n+1)/A254414(n)]`
-/

namespace A253400.P1684953376886429209
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253407 (n + 1) : ℚ) / (A254414 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253400.P1684953376886429209

/-! ## A253400.P11964273292059255447

`record[A253407(n+1)/A294761(n)]`
-/

namespace A253400.P11964273292059255447
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253407 (n + 1) : ℚ) / (A294761 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253400.P11964273292059255447

/-!
# A253401: Number of (n+1)X(2+1) 0..2 arrays with every 2X2 subblock diagonal maximum plus antidiagonal minimum unequal to its neighbors horizontally, vertically and ne+sw antidiagonally.

The programs for A253401, there is no canonical definition to state claims against.
-/

/-! ## A253401.P6945133035322592406

`A253407(∑[n+1]+2)`
-/

namespace A253401.P6945133035322592406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253407 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A253401.P6945133035322592406

/-!
# A253402: Number of (n+1)X(3+1) 0..2 arrays with every 2X2 subblock diagonal maximum plus antidiagonal minimum unequal to its neighbors horizontally, vertically and ne+sw antidiagonally.

The programs for A253402, there is no canonical definition to state claims against.
-/

/-! ## A253402.P7097697110719931796

`A253407(A167614(n+1))`
-/

namespace A253402.P7097697110719931796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253407 (A167614 (n + 1)).toNat

end

end A253402.P7097697110719931796

/-!
# A253403: Number of (n+1)X(4+1) 0..2 arrays with every 2X2 subblock diagonal maximum plus antidiagonal minimum unequal to its neighbors horizontally, vertically and ne+sw antidiagonally.

The programs for A253403, there is no canonical definition to state claims against.
-/

/-! ## A253403.P15759793389444028191

`A253407(A374004(n+1))`
-/

namespace A253403.P15759793389444028191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253407 (A374004 (n + 1)).toNat

end

end A253403.P15759793389444028191

/-! ## A253403.P17194259443572402538

`A253407(A141214(n+1))`
-/

namespace A253403.P17194259443572402538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253407 (A141214 (n + 1)).toNat

end

end A253403.P17194259443572402538

/-!
# A253404: Number of (n+1)X(5+1) 0..2 arrays with every 2X2 subblock diagonal maximum plus antidiagonal minimum unequal to its neighbors horizontally, vertically and ne+sw antidiagonally.

The programs for A253404, there is no canonical definition to state claims against.
-/

/-! ## A253404.P15495634448323956651

`A253407(A374005(n+1))`
-/

namespace A253404.P15495634448323956651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253407 (A374005 (n + 1)).toNat

end

end A253404.P15495634448323956651

/-! ## A253404.P16201241572783234327

`A253407(∑[n+5]+6)`
-/

namespace A253404.P16201241572783234327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253407 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A253404.P16201241572783234327

/-!
# A253405: Number of (n+1) X (6+1) 0..2 arrays with every 2 X 2 subblock diagonal maximum plus antidiagonal minimum unequal to its neighbors horizontally, vertically and ne+sw antidiagonally.

The programs for A253405, there is no canonical definition to state claims against.
-/

/-! ## A253405.P14073882567071595797

`A253407(A374007(n+1))`
-/

namespace A253405.P14073882567071595797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253407 (A374007 (n + 1)).toNat

end

end A253405.P14073882567071595797

/-!
# A253406: Number of (n+1)X(7+1) 0..2 arrays with every 2X2 subblock diagonal maximum plus antidiagonal minimum unequal to its neighbors horizontally, vertically and ne+sw antidiagonally.

The programs for A253406, there is no canonical definition to state claims against.
-/

/-! ## A253406.P13118685771728042197

`A253407(A374008(n+1))`
-/

namespace A253406.P13118685771728042197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253407 (A374008 (n + 1)).toNat

end

end A253406.P13118685771728042197

/-!
# A253408: Values of difference z-y that solve equation x^2 + y^2 = z^2 + 2.

The programs for A253408, there is no canonical definition to state claims against.
-/

/-! ## A253408.P6822916342237590094

`Δ[A058529(n-1)+a(n-1)]` with `a(0)=2, a(1)=1`
-/

namespace A253408.P6822916342237590094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  A058529 (n - 1) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A253408.P6822916342237590094

/-! ## A253408.P1122423620278817825

`∪[or(1, 2*(n²-1)), A058529(n+1)]`
-/

namespace A253408.P1122423620278817825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (2 * ((n ^ 2 : ℤ) - 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058529 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A253408.P1122423620278817825

/-! ## A253408.P5918342016581201183

`∪[A058529(1+n), A056220(n)]`
-/

namespace A253408.P5918342016581201183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058529 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056220 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A253408.P5918342016581201183

/-! ## A253408.P629504087083036778

`∪[A058529(n+1), A057769(n)]`
-/

namespace A253408.P629504087083036778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058529 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057769 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A253408.P629504087083036778

/-! ## A253408.P12542224247751523907

`∪[A058529(n+1), A165568(n)]`
-/

namespace A253408.P12542224247751523907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058529 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165568 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A253408.P12542224247751523907

/-! ## A253408.P16950741101257486562

`∪[A058529(n+1), A243132(n)]`
-/

namespace A253408.P16950741101257486562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058529 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243132 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A253408.P16950741101257486562

/-! ## A253408.P3305761155540051365

`A058529(A028310(n))-floor(acot(n)²)`
-/

namespace A253408.P3305761155540051365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058529 (A028310 n).toNat - ⌊SequenceMachineLib.acot (n : ℝ) ^ 2⌋

end

end A253408.P3305761155540051365

/-! ## A253408.P7691120248884681335

`∪[A058529(n+1), A093112(n+1)]`
-/

namespace A253408.P7691120248884681335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058529 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A253408.P7691120248884681335

/-! ## A253408.P1899577032454265936

`∪[A058529(n+1), A345702(n+1)]`
-/

namespace A253408.P1899577032454265936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058529 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345702 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A253408.P1899577032454265936

/-! ## A253408.P3759155578761711356

`record[-A001057(A057126(n+1))]`
-/

namespace A253408.P3759155578761711356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A001057 (A057126 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253408.P3759155578761711356

/-!
# A253409: The number of ways to write an n-bit binary string and then define each run of ones as an element in an equivalence relation, and each run of zeros as an element in a second equivalence relation.

The programs for A253409, there is no canonical definition to state claims against.
-/

/-! ## A253409.P5397719477477584126

`A306671(A000142(n))+A302646(n)`
-/

namespace A253409.P5397719477477584126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306671 (A000142 n).toNat + A302646 n

end

end A253409.P5397719477477584126

/-! ## A253409.P122901754232826972

`A364443(A175126(n+3)+A150050(n))`
-/

namespace A253409.P122901754232826972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364443 (A175126 (n + 3) + A150050 n).toNat

end

end A253409.P122901754232826972

/-! ## A253409.P9114867139660972581

`A344292(ceil(2^(n-1)))+ceil((13*n-6)/47)`
-/

namespace A253409.P9114867139660972581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344292 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat + ⌈((13 * n : ℤ) - 6 : ℚ) / 47⌉

end

end A253409.P9114867139660972581

/-!
# A253410: Indices of centered pentagonal numbers (A005891) which are also centered octagonal numbers (A016754).

The programs for A253410, there is no canonical definition to state claims against.
-/

/-! ## A253410.P17276557399056786943

`A254332(A014601(n)+1)`
-/

namespace A253410.P17276557399056786943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254332 (A014601 n + 1).toNat

end

end A253410.P17276557399056786943

/-!
# A253411: Indices of centered octagonal numbers (A016754) which are also centered pentagonal numbers (A005891).

The programs for A253411, there is no canonical definition to state claims against.
-/

/-! ## A253411.P11832419329299030762

`A078986(ceil(n/2))*A129557(n+1)`
-/

namespace A253411.P11832419329299030762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078986 ⌈(n : ℚ) / 2⌉.toNat * A129557 (n + 1)

end

end A253411.P11832419329299030762

/-! ## A253411.P1836945557318581460

`record[A253920(n+1)-A075836(2*n+1)]`
-/

namespace A253411.P1836945557318581460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253920 (n + 1) - A075836 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253411.P1836945557318581460

/-! ## A253411.P4839935077892514571

`record[ceil(A046196(n+1)/2)-A075836(2*n+1)]`
-/

namespace A253411.P4839935077892514571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A046196 (n + 1) : ℚ) / 2⌉ - A075836 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253411.P4839935077892514571

/-! ## A253411.P17086847235817274437

`record[A251927(n+1)/2+1-A075836(2*n+1)]`
-/

namespace A253411.P17086847235817274437
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A251927 (n + 1) : ℚ) / 2 + 1 - (A075836 (2 * n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253411.P17086847235817274437

/-! ## A253411.P4609489350791188590

`record[ceil(A075873(2*(n+1))/2)-A075836(2*n+1)]`
-/

namespace A253411.P4609489350791188590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A075873 (2 * (n + 1)) : ℚ) / 2⌉ - A075836 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253411.P4609489350791188590

/-!
# A253412: Number of n-bit legal binary words with maximal set of 1s.

The programs for A253412, the canonical program `A253412.P6199097095945039229` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253412 has offset 0).

The definition of A253412 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253412.P1898714474388978746

`ogf((1+x+x^2-x^5)/(1-x^2-x^3-x^4+x^6))`
-/

namespace A253412.P1898714474388978746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 0, 0, -1] [1, 0, -1, -1, -1, 0, 1] n

end

end A253412.P1898714474388978746

namespace A253412

/-- `ogf((1+x+x^2-x^5)/(1-x^2-x^3-x^4+x^6))` -/
def P1898714474388978746.Spec : Prop :=
  ∀ n, P1898714474388978746.a n = A253412 n

/-- Found by the tactic `generating_function`. -/
theorem P1898714474388978746.correct : P1898714474388978746.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253412, Nat.add_sub_cancel, A253412.P1898714474388978746.a, A253412.P6199097095945039229.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A253412

/-! ## A253412.P6199097095945039229

`a(n-2)+a(n-3)+a(n-4)-a(n-6)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2, a(4)=4, a(5)=4`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253412

/-- `a(n-2)+a(n-3)+a(n-4)-a(n-6)` -/
def P6199097095945039229.Spec : Prop :=
  ∀ n, P6199097095945039229.a n = A253412 n

theorem P6199097095945039229.correct : P6199097095945039229.Spec := by
  intro n
  simp only [A253412]

end A253412

/-! ## A253412.P17260945120596560033

`A143438(n)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A253412.P17260945120596560033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A143438 n + a (n - 2)

end

end A253412.P17260945120596560033

namespace A253412

/-- `A143438(n)+a(n-2)` -/
def P17260945120596560033.Spec : Prop :=
  ∀ n, P17260945120596560033.a n = A253412 n

end A253412

/-! ## A253412.P11710032299756975704

`A080013(n+1)+A080013(n+3)`
-/

namespace A253412.P11710032299756975704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080013 (n + 1) + A080013 (n + 3)

end

end A253412.P11710032299756975704

namespace A253412

/-- `A080013(n+1)+A080013(n+3)` -/
def P11710032299756975704.Spec : Prop :=
  ∀ n, P11710032299756975704.a n = A253412 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11710032299756975704.correct : P11710032299756975704.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253412] [A253412.P11710032299756975704.a, A253412.P6199097095945039229.a] [A080013, A080013.P14681329481030823303.a]

end A253412

/-! ## A253412.P8411059797561693153

`A080013(n)+Δ[A143438(n+4)]`
-/

namespace A253412.P8411059797561693153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143438 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080013 n + (f1 (n + 1) - f1 n)

end

end A253412.P8411059797561693153

namespace A253412

/-- `A080013(n)+Δ[A143438(n+4)]` -/
def P8411059797561693153.Spec : Prop :=
  ∀ n, P8411059797561693153.a n = A253412 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8411059797561693153.correct : P8411059797561693153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253412] [A253412.P8411059797561693153.f1, A253412.P8411059797561693153.a, A253412.P6199097095945039229.a] [A080013, A080013.P14681329481030823303.a, A143438, A143438.P11754367932249617540.a]

end A253412

/-! ## A253412.P13215035655712985367

`A290273(n+1)-A080013(A020705(n))`
-/

namespace A253412.P13215035655712985367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290273 (n + 1) - A080013 (A020705 n).toNat

end

end A253412.P13215035655712985367

namespace A253412

/-- `A290273(n+1)-A080013(A020705(n))` -/
def P13215035655712985367.Spec : Prop :=
  ∀ n, P13215035655712985367.a n = A253412 n

end A253412

/-!
# A253413: Number of n-bit legal circular binary words with maximal set of 1's.

The programs for A253413, the canonical program `A253413.P12360331439079474260` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253413 has offset 0).

The definition of A253413 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253413.P3388630698992766267

`ogf((1+x+x^2+x^3+2x^4-x^5-5x^6+x^7)/(1-x^2-x^3-x^4+x^6))`
-/

namespace A253413.P3388630698992766267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 1, 2, -1, -5, 1] [1, 0, -1, -1, -1, 0, 1] n

end

end A253413.P3388630698992766267

namespace A253413

/-- `ogf((1+x+x^2+x^3+2x^4-x^5-5x^6+x^7)/(1-x^2-x^3-x^4+x^6))` -/
def P3388630698992766267.Spec : Prop :=
  ∀ n, P3388630698992766267.a n = A253413 n

/-- Found by the tactic `generating_function`. -/
theorem P3388630698992766267.correct : P3388630698992766267.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253413, Nat.add_sub_cancel, A253413.P3388630698992766267.a, A253413.P12360331439079474260.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A253413

/-! ## A253413.P12360331439079474260

`a(n-2)+a(n-3)+a(n-4)-a(n-6)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=6, a(5)=5, a(6)=5, a(7)=14`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253413

/-- `a(n-2)+a(n-3)+a(n-4)-a(n-6)` -/
def P12360331439079474260.Spec : Prop :=
  ∀ n, P12360331439079474260.a n = A253413 n

theorem P12360331439079474260.correct : P12360331439079474260.Spec := by
  intro n
  simp only [A253413]

end A253413

/-!
# A253414: G.f. satisfies (1+x^2)*g(x) = 1 + x*g(x^2).

The programs for A253414, the canonical program `A253414.P8812429951265453479` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253414 has offset 0).

The definition of A253414 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A253414.P1297929122577679898

`Δ[a(floor(n/2))-a(n-2)]` with `a(0)=-1, a(1)=0`
-/

namespace A253414.P1297929122577679898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 0] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A253414.P1297929122577679898

namespace A253414

/-- `Δ[a(floor(n/2))-a(n-2)]` -/
def P1297929122577679898.Spec : Prop :=
  ∀ n, P1297929122577679898.a n = A253414 n

end A253414

/-! ## A253414.P4987555702916387643

`a(floor(n/2))*n%2-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A253414.P4987555702916387643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a ⌊(n : ℚ) / 2⌋.toNat * ((n % 2 : ℕ) : ℤ) - a (n - 2)

end

end A253414.P4987555702916387643

namespace A253414

/-- `a(floor(n/2))*n%2-a(n-2)` -/
def P4987555702916387643.Spec : Prop :=
  ∀ n, P4987555702916387643.a n = A253414 n

end A253414

/-! ## A253414.P10131675825450005359

`A014577(n)-char[A091072(n+1)+1]`
-/

namespace A253414.P10131675825450005359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091072 (n + 1) + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014577 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A253414.P10131675825450005359

namespace A253414

/-- `A014577(n)-char[A091072(n+1)+1]` -/
def P10131675825450005359.Spec : Prop :=
  ∀ n, P10131675825450005359.a n = A253414 n

end A253414

/-! ## A253414.P3062460627505254096

`1/2*(1+(-1)^(1/2*((n+1)/2^val(n+1, 2)-1)))-A082410(A028310(n))`
-/

namespace A253414.P3062460627505254096
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 2 : ℝ) * (1 + (-1 : ℝ) ^ ((1 : ℚ) / 2 * ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ) - 1) : ℝ)) - (A082410 (A028310 n).toNat : ℝ)

end

end A253414.P3062460627505254096

namespace A253414

/-- `1/2*(1+(-1)^(1/2*((n+1)/2^val(n+1, 2)-1)))-A082410(A028310(n))` -/
def P3062460627505254096.Spec : Prop :=
  ∀ n, P3062460627505254096.a n = (A253414 n : ℝ)

end A253414

/-! ## A253414.P13728605617514725075

`A014577(n)-A073089(A004280(n+1))`
-/

namespace A253414.P13728605617514725075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014577 n - A073089 (A004280 (n + 1)).toNat

end

end A253414.P13728605617514725075

namespace A253414

/-- `A014577(n)-A073089(A004280(n+1))` -/
def P13728605617514725075.Spec : Prop :=
  ∀ n, P13728605617514725075.a n = A253414 n

end A253414

/-! ## A253414.P16535537330424958532

`A014577(n)-A073089(A014681(n+1))`
-/

namespace A253414.P16535537330424958532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014577 n - A073089 (A014681 (n + 1)).toNat

end

end A253414.P16535537330424958532

namespace A253414

/-- `A014577(n)-A073089(A014681(n+1))` -/
def P16535537330424958532.Spec : Prop :=
  ∀ n, P16535537330424958532.a n = A253414 n

end A253414

/-! ## A253414.P18263756037475425544

`A014577(n)-A073089(A114112(n+1))`
-/

namespace A253414.P18263756037475425544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014577 n - A073089 (A114112 (n + 1)).toNat

end

end A253414.P18263756037475425544

namespace A253414

/-- `A014577(n)-A073089(A114112(n+1))` -/
def P18263756037475425544.Spec : Prop :=
  ∀ n, P18263756037475425544.a n = A253414 n

end A253414

/-! ## A253414.P8812429951265453479

`A073089(2*n+3)-A073089(A014681(n+1))`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A253414

/-- `A073089(2*n+3)-A073089(A014681(n+1))` -/
def P8812429951265453479.Spec : Prop :=
  ∀ n, P8812429951265453479.a n = A253414 n

theorem P8812429951265453479.correct : P8812429951265453479.Spec := by
  intro n
  simp only [A253414]

end A253414

/-! ## A253414.P12019697996080526620

`Δ[A073089(A004280(n+1))-A089013(n)]`
-/

namespace A253414.P12019697996080526620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073089 (A004280 (n + 1)).toNat - A089013 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A253414.P12019697996080526620

namespace A253414

/-- `Δ[A073089(A004280(n+1))-A089013(n)]` -/
def P12019697996080526620.Spec : Prop :=
  ∀ n, P12019697996080526620.a n = A253414 n

end A253414

/-! ## A253414.P17560521437692739034

`A082410(n+2)-A082410(2-A040000(n)+n)`
-/

namespace A253414.P17560521437692739034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082410 (n + 2) - A082410 (2 - A040000 n + (n : ℤ)).toNat

end

end A253414.P17560521437692739034

namespace A253414

/-- `A082410(n+2)-A082410(2-A040000(n)+n)` -/
def P17560521437692739034.Spec : Prop :=
  ∀ n, P17560521437692739034.a n = A253414 n

end A253414

/-! ## A253414.P17414913637103228136

`A089013(A165754(n))-A089013(n+1)`
-/

namespace A253414.P17414913637103228136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089013 (A165754 n).toNat - A089013 (n + 1)

end

end A253414.P17414913637103228136

namespace A253414

/-- `A089013(A165754(n))-A089013(n+1)` -/
def P17414913637103228136.Spec : Prop :=
  ∀ n, P17414913637103228136.a n = A253414 n

end A253414

/-! ## A253414.P15454421240280333662

`char[(n+1)*A089013(n)]-A089013(n+1)`
-/

namespace A253414.P15454421240280333662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A089013 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - A089013 (n + 1)

end

end A253414.P15454421240280333662

namespace A253414

/-- `char[(n+1)*A089013(n)]-A089013(n+1)` -/
def P15454421240280333662.Spec : Prop :=
  ∀ n, P15454421240280333662.a n = A253414 n

end A253414

/-! ## A253414.P2741740349310330767

`char[1]-A301849(n)`
-/

namespace A253414.P2741740349310330767
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - A301849 n

end

end A253414.P2741740349310330767

namespace A253414

/-- `char[1]-A301849(n)` -/
def P2741740349310330767.Spec : Prop :=
  ∀ n, P2741740349310330767.a n = A253414 n

end A253414

/-! ## A253414.P14166972880451236271

`or(-A301849(n), A063524(n))`
-/

namespace A253414.P14166972880451236271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (-A301849 n) (A063524 n)

end

end A253414.P14166972880451236271

namespace A253414

/-- `or(-A301849(n), A063524(n))` -/
def P14166972880451236271.Spec : Prop :=
  ∀ n, P14166972880451236271.a n = A253414 n

end A253414

/-!
# A253416: Number of (n+2)X(n+2) nonnegative integer arrays with all values the knight distance from the upper left minus as much as 1, with successive minimum path knight move differences either 0 or +1, and any unreachable value zero.

The programs for A253416, there is no canonical definition to state claims against.
-/

/-! ## A253416.P2282379804109610420

`A253424((n+1)²+n²)`
-/

namespace A253416.P2282379804109610420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253424 ((n + 1) ^ 2 + n ^ 2)

end

end A253416.P2282379804109610420

/-! ## A253416.P4848391076443250159

`record[gcd(A114327(n), A253424(n+1))]`
-/

namespace A253416.P4848391076443250159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A253424 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253416.P4848391076443250159

/-! ## A253416.P2356331725853524195

`record[A203994(n+1)*A253424(n+1)]`
-/

namespace A253416.P2356331725853524195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203994 (n + 1) * A253424 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253416.P2356331725853524195

/-!
# A253417: Number of (n+2)X(1+2) nonnegative integer arrays with all values the knight distance from the upper left minus as much as 1, with successive minimum path knight move differences either 0 or +1, and any unreachable value zero.

The programs for A253417, there is no canonical definition to state claims against.
-/

/-! ## A253417.P6282755344319385587

`A253424(∑[n]+1)`
-/

namespace A253417.P6282755344319385587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253424 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A253417.P6282755344319385587

/-! ## A253417.P3234518914655828248

`record[A010054(n)*A253424(n+1)]`
-/

namespace A253417.P3234518914655828248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A253424 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253417.P3234518914655828248

/-! ## A253417.P12607901950708326601

`record[A253424(n+1)/A260613(n)]`
-/

namespace A253417.P12607901950708326601
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253424 (n + 1) : ℚ) / (A260613 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253417.P12607901950708326601

/-! ## A253417.P16376808209445035494

`record[gcd(A002262(n), A253424(n+1))]`
-/

namespace A253417.P16376808209445035494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A253424 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253417.P16376808209445035494

/-! ## A253417.P17383249190583604019

`record[(1-A262881(n))*A253424(n+1)]`
-/

namespace A253417.P17383249190583604019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A262881 n) * A253424 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253417.P17383249190583604019

/-!
# A253418: Number of (n+2)X(2+2) nonnegative integer arrays with all values the knight distance from the upper left minus as much as 1, with successive minimum path knight move differences either 0 or +1, and any unreachable value zero.

The programs for A253418, there is no canonical definition to state claims against.
-/

/-! ## A253418.P11643000808093687708

`A253424(∑[n+1]+2)`
-/

namespace A253418.P11643000808093687708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253424 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A253418.P11643000808093687708

/-! ## A253418.P7940642495783039757

`record[A010054(n)*A253424(n+2)]`
-/

namespace A253418.P7940642495783039757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A253424 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253418.P7940642495783039757

/-! ## A253418.P14479236397792164806

`record[gcd(A002262(n), A253424(n+2))]`
-/

namespace A253418.P14479236397792164806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A253424 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253418.P14479236397792164806

/-! ## A253418.P6799846698818651457

`record[A253424(gcd(n+2, A262881(n)))]`
-/

namespace A253418.P6799846698818651457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253424 (Int.gcd (n + 2 : ℤ) (A262881 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253418.P6799846698818651457

/-!
# A253419: Number of (n+2)X(3+2) nonnegative integer arrays with all values the knight distance from the upper left minus as much as 1, with successive minimum path knight move differences either 0 or +1, and any unreachable value zero.

The programs for A253419, there is no canonical definition to state claims against.
-/

/-! ## A253419.P2014453966292739823

`A253424(∑[n+2]+4)`
-/

namespace A253419.P2014453966292739823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253424 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A253419.P2014453966292739823

/-!
# A253420: Number of (n+2)X(4+2) nonnegative integer arrays with all values the knight distance from the upper left minus as much as 1, with successive minimum path knight move differences either 0 or +1, and any unreachable value zero.

The programs for A253420, there is no canonical definition to state claims against.
-/

/-! ## A253420.P11194955000509004952

`A253424(A374004(n+1))`
-/

namespace A253420.P11194955000509004952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253424 (A374004 (n + 1)).toNat

end

end A253420.P11194955000509004952

/-!
# A253421: Number of (n+2)X(5+2) nonnegative integer arrays with all values the knight distance from the upper left minus as much as 1, with successive minimum path knight move differences either 0 or +1, and any unreachable value zero.

The programs for A253421, there is no canonical definition to state claims against.
-/

/-! ## A253421.P6481730120813260222

`A253424(A374005(n+1))`
-/

namespace A253421.P6481730120813260222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253424 (A374005 (n + 1)).toNat

end

end A253421.P6481730120813260222

/-!
# A253422: Number of (n+2)X(6+2) nonnegative integer arrays with all values the knight distance from the upper left minus as much as 1, with successive minimum path knight move differences either 0 or +1, and any unreachable value zero.

The programs for A253422, there is no canonical definition to state claims against.
-/

/-! ## A253422.P10497452880888578197

`A253424(A374007(n+1))`
-/

namespace A253422.P10497452880888578197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253424 (A374007 (n + 1)).toNat

end

end A253422.P10497452880888578197

/-!
# A253423: Number of (n+2)X(7+2) nonnegative integer arrays with all values the knight distance from the upper left minus as much as 1, with successive minimum path knight move differences either 0 or +1, and any unreachable value zero.

The programs for A253423, there is no canonical definition to state claims against.
-/

/-! ## A253423.P4830905236579549954

`A253424(A374008(n+1))`
-/

namespace A253423.P4830905236579549954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253424 (A374008 (n + 1)).toNat

end

end A253423.P4830905236579549954

/-!
# A253425: Lengths of runs of identical terms in A253415.

The programs for A253425, there is no canonical definition to state claims against.
-/

/-! ## A253425.P16849487435837046221

`runs[A253415(n+2)]`
-/

namespace A253425.P16849487435837046221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253415 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A253425.P16849487435837046221

/-!
# A253426: Reusable Paper Tape Numbers: Maximum number of symbols that can be encoded on an n-hole paper tape, such that a used paper tape can always be reused at least once.

The programs for A253426, there is no canonical definition to state claims against.
-/

/-! ## A253426.P15517763094614434658

`A035001(A353848(n))`
-/

namespace A253426.P15517763094614434658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035001 (A353848 n).toNat

end

end A253426.P15517763094614434658

/-! ## A253426.P11398051847820788869

`record[A035002(A099627(n))]`
-/

namespace A253426.P11398051847820788869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035002 (A099627 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253426.P11398051847820788869

/-! ## A253426.P4282617098113906563

`record[A050363(A118246(n))]`
-/

namespace A253426.P4282617098113906563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050363 (A118246 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253426.P4282617098113906563

/-! ## A253426.P6463037567823167729

`record[A132802(A133280(n))]`
-/

namespace A253426.P6463037567823167729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132802 (A133280 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253426.P6463037567823167729

/-! ## A253426.P14481373214977111540

`record[A035002(A310132(n))]`
-/

namespace A253426.P14481373214977111540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035002 (A310132 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253426.P14481373214977111540

/-!
# A253427: Number of left-truncatable n-digit primes with least significant digit 7.

The programs for A253427, there is no canonical definition to state claims against.
-/

/-! ## A253427.P9750252646994507094

`A325371(∑[A310734(n)])`
-/

namespace A253427.P9750252646994507094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310734 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325371 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A253427.P9750252646994507094

/-! ## A253427.P14094369707982510067

`A134545(A365187(n))+A016742(n)`
-/

namespace A253427.P14094369707982510067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134545 (A365187 n).toNat + A016742 n

end

end A253427.P14094369707982510067

/-!
# A253428: Number of (n+1)X(n+1) 0..1 arrays with every 2X2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253428, the canonical program `A253428.P10269967115711693171` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253428 has offset 1).

The definition of A253428 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 328 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A253428.P10269967115711693171

`3*a(n-1)-2*a(n-2)` with `a(0)=16, a(1)=58, a(2)=85, a(3)=156, a(4)=300`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253428

/-- `3*a(n-1)-2*a(n-2)` -/
def P10269967115711693171.Spec : Prop :=
  ∀ n, P10269967115711693171.a n = A253428 (n + 1)

theorem P10269967115711693171.correct : P10269967115711693171.Spec := by
  intro n
  simp only [A253428, Nat.add_sub_cancel]

end A253428

/-! ## A253428.P16625247854024332154

`A253435(∑[4*n]+1)`
-/

namespace A253428.P16625247854024332154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253435 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A253428.P16625247854024332154

namespace A253428

/-- `A253435(∑[4*n]+1)` -/
def P16625247854024332154.Spec : Prop :=
  ∀ n, P16625247854024332154.a n = A253428 (n + 1)

end A253428

/-! ## A253428.P9495849821914419739

`record[A003982(n)*A253435(n+1)]`
-/

namespace A253428.P9495849821914419739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A253435 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253428.P9495849821914419739

namespace A253428

/-- `record[A003982(n)*A253435(n+1)]` -/
def P9495849821914419739.Spec : Prop :=
  ∀ n, P9495849821914419739.a n = A253428 (n + 1)

end A253428

/-! ## A253428.P15666790197010154304

`record[gcd(A037012(n), A253435(n+1))]`
-/

namespace A253428.P15666790197010154304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037012 n) (A253435 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253428.P15666790197010154304

namespace A253428

/-- `record[gcd(A037012(n), A253435(n+1))]` -/
def P15666790197010154304.Spec : Prop :=
  ∀ n, (P15666790197010154304.a n : ℤ) = A253428 (n + 1)

end A253428

/-!
# A253429: Number of (n+1) X (2+1) 0..1 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253429, the canonical program `A253429.P1132042505421493149` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253429 has offset 1).

The definition of A253429 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 329 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A253429.P16164570797310163126

`ogf((39-59x-23x^2+5x^3+2x^4)/(1-3x+2x^2))`
-/

namespace A253429.P16164570797310163126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [39, -59, -23, 5, 2] [1, -3, 2] n

end

end A253429.P16164570797310163126

namespace A253429

/-- `ogf((39-59x-23x^2+5x^3+2x^4)/(1-3x+2x^2))` -/
def P16164570797310163126.Spec : Prop :=
  ∀ n, P16164570797310163126.a n = A253429 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16164570797310163126.correct : P16164570797310163126.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253429, Nat.add_sub_cancel, A253429.P16164570797310163126.a, A253429.P1132042505421493149.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A253429

/-! ## A253429.P1132042505421493149

`3*a(n-1)-2*a(n-2)` with `a(0)=39, a(1)=58, a(2)=73, a(3)=108, a(4)=180`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253429

/-- `3*a(n-1)-2*a(n-2)` -/
def P1132042505421493149.Spec : Prop :=
  ∀ n, P1132042505421493149.a n = A253429 (n + 1)

theorem P1132042505421493149.correct : P1132042505421493149.Spec := by
  intro n
  simp only [A253429, Nat.add_sub_cancel]

end A253429

/-! ## A253429.P8780125281821789000

`A253435(∑[2+n])`
-/

namespace A253429.P8780125281821789000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253435 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A253429.P8780125281821789000

namespace A253429

/-- `A253435(∑[2+n])` -/
def P8780125281821789000.Spec : Prop :=
  ∀ n, P8780125281821789000.a n = A253429 (n + 1)

end A253429

/-! ## A253429.P3345486742836973650

`record[A253435(A000096(A028920(n)))]`
-/

namespace A253429.P3345486742836973650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253435 (A000096 (A028920 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253429.P3345486742836973650

namespace A253429

/-- `record[A253435(A000096(A028920(n)))]` -/
def P3345486742836973650.Spec : Prop :=
  ∀ n, P3345486742836973650.a n = A253429 (n + 1)

end A253429

/-! ## A253429.P17703991870930840812

`record[A253435(A000096(A101504(n)))]`
-/

namespace A253429.P17703991870930840812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253435 (A000096 (A101504 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253429.P17703991870930840812

namespace A253429

/-- `record[A253435(A000096(A101504(n)))]` -/
def P17703991870930840812.Spec : Prop :=
  ∀ n, P17703991870930840812.a n = A253429 (n + 1)

end A253429

/-!
# A253430: Number of (n+1) X (3+1) 0..1 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253430, the canonical program `A253430.P7384033265099240551` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253430 has offset 1).

The definition of A253430 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 329 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A253430.P379177017182200569

`ogf((69-137x+13x^2+6x^3)/(1-3x+2x^2))`
-/

namespace A253430.P379177017182200569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [69, -137, 13, 6] [1, -3, 2] n

end

end A253430.P379177017182200569

namespace A253430

/-- `ogf((69-137x+13x^2+6x^3)/(1-3x+2x^2))` -/
def P379177017182200569.Spec : Prop :=
  ∀ n, P379177017182200569.a n = A253430 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P379177017182200569.correct : P379177017182200569.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253430, Nat.add_sub_cancel, A253430.P379177017182200569.a, A253430.P7384033265099240551.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A253430

/-! ## A253430.P7384033265099240551

`3*a(n-1)-2*a(n-2)` with `a(0)=69, a(1)=70, a(2)=85, a(3)=121`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253430

/-- `3*a(n-1)-2*a(n-2)` -/
def P7384033265099240551.Spec : Prop :=
  ∀ n, P7384033265099240551.a n = A253430 (n + 1)

theorem P7384033265099240551.correct : P7384033265099240551.Spec := by
  intro n
  simp only [A253430, Nat.add_sub_cancel]

end A253430

/-! ## A253430.P16878283603777458974

`A253154(n+1)+A253431(n+1)-A253155(n+1)`
-/

namespace A253430.P16878283603777458974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253154 (n + 1) + (A253431 (n + 1) - A253155 (n + 1))

end

end A253430.P16878283603777458974

namespace A253430

/-- `A253154(n+1)+A253431(n+1)-A253155(n+1)` -/
def P16878283603777458974.Spec : Prop :=
  ∀ n, P16878283603777458974.a n = A253430 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16878283603777458974.correct : P16878283603777458974.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253430] [A253430.P16878283603777458974.a, A253430.P7384033265099240551.a] [A253154, A253154.P12421161502209169653.a, A253155, A253155.P408897868571646331.a, A253431, A253431.P10925287623896163552.a]

end A253430

/-! ## A253430.P17145567216936789493

`A253154(n+1)+A253432(n+1)-A253156(n+1)`
-/

namespace A253430.P17145567216936789493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253154 (n + 1) + (A253432 (n + 1) - A253156 (n + 1))

end

end A253430.P17145567216936789493

namespace A253430

/-- `A253154(n+1)+A253432(n+1)-A253156(n+1)` -/
def P17145567216936789493.Spec : Prop :=
  ∀ n, P17145567216936789493.a n = A253430 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17145567216936789493.correct : P17145567216936789493.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253430] [A253430.P17145567216936789493.a, A253430.P7384033265099240551.a] [A253154, A253154.P12421161502209169653.a, A253156, A253156.P13647116672860416168.a, A253432, A253432.P3197369354590611943.a, A253155, A253155.P408897868571646331.a, A253431, A253431.P10925287623896163552.a]

end A253430

/-! ## A253430.P12939817123523808420

`A253154(n+1)+A253433(n+1)-A253157(n+1)`
-/

namespace A253430.P12939817123523808420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253154 (n + 1) + (A253433 (n + 1) - A253157 (n + 1))

end

end A253430.P12939817123523808420

namespace A253430

/-- `A253154(n+1)+A253433(n+1)-A253157(n+1)` -/
def P12939817123523808420.Spec : Prop :=
  ∀ n, P12939817123523808420.a n = A253430 (n + 1)

end A253430

/-! ## A253430.P9993231117013885107

`A253154(n+1)+A253434(n+1)-A253158(n+1)`
-/

namespace A253430.P9993231117013885107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253154 (n + 1) + (A253434 (n + 1) - A253158 (n + 1))

end

end A253430.P9993231117013885107

namespace A253430

/-- `A253154(n+1)+A253434(n+1)-A253158(n+1)` -/
def P9993231117013885107.Spec : Prop :=
  ∀ n, P9993231117013885107.a n = A253430 (n + 1)

end A253430

/-! ## A253430.P14105629849927239077

`A253154(n+1)+A253433(n+1)-(A253155(n+1)+root(6, 1/3))`
-/

namespace A253430.P14105629849927239077
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A253154 (n + 1) : ℝ) + ((A253433 (n + 1) : ℝ) - ((A253155 (n + 1) : ℝ) + (6 : ℝ) ^ (1 / ((1 : ℚ) / 3 : ℝ))))

end

end A253430.P14105629849927239077

namespace A253430

/-- `A253154(n+1)+A253433(n+1)-(A253155(n+1)+root(6, 1/3))` -/
def P14105629849927239077.Spec : Prop :=
  ∀ n, P14105629849927239077.a n = (A253430 (n + 1) : ℝ)

end A253430

/-!
# A253431: Number of (n+1) X (4+1) 0..1 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253431, the canonical program `A253431.P10925287623896163552` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253431 has offset 1).

The definition of A253431 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 329 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A253431.P13273353883543686315

`ogf((109-225x+32x^2)/(1-3x+2x^2))`
-/

namespace A253431.P13273353883543686315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [109, -225, 32] [1, -3, 2] n

end

end A253431.P13273353883543686315

namespace A253431

/-- `ogf((109-225x+32x^2)/(1-3x+2x^2))` -/
def P13273353883543686315.Spec : Prop :=
  ∀ n, P13273353883543686315.a n = A253431 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13273353883543686315.correct : P13273353883543686315.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253431, Nat.add_sub_cancel, A253431.P13273353883543686315.a, A253431.P10925287623896163552.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A253431

/-! ## A253431.P10925287623896163552

`3*a(n-1)-2*a(n-2)` with `a(0)=109, a(1)=102, a(2)=120`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253431

/-- `3*a(n-1)-2*a(n-2)` -/
def P10925287623896163552.Spec : Prop :=
  ∀ n, P10925287623896163552.a n = A253431 (n + 1)

theorem P10925287623896163552.correct : P10925287623896163552.Spec := by
  intro n
  simp only [A253431, Nat.add_sub_cancel]

end A253431

/-! ## A253431.P4076874722357218592

`A253432(n+1)-72`
-/

namespace A253431.P4076874722357218592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253432 (n + 1) - 72

end

end A253431.P4076874722357218592

namespace A253431

/-- `A253432(n+1)-72` -/
def P4076874722357218592.Spec : Prop :=
  ∀ n, P4076874722357218592.a n = A253431 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4076874722357218592.correct : P4076874722357218592.Spec := by
  intro n
  simp only [A253431, Nat.add_sub_cancel, A253431.P4076874722357218592.a, A253431.P10925287623896163552.a, A253432, A253432.P3197369354590611943.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A253431

/-! ## A253431.P6220481599799635490

`A253155(n+1)+A253434(n+1)-A253158(n+1)`
-/

namespace A253431.P6220481599799635490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253155 (n + 1) + (A253434 (n + 1) - A253158 (n + 1))

end

end A253431.P6220481599799635490

namespace A253431

/-- `A253155(n+1)+A253434(n+1)-A253158(n+1)` -/
def P6220481599799635490.Spec : Prop :=
  ∀ n, P6220481599799635490.a n = A253431 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6220481599799635490.correct : P6220481599799635490.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253431] [A253431.P6220481599799635490.a, A253431.P10925287623896163552.a] [A253155, A253155.P408897868571646331.a, A253158, A253158.P3809926021678167397.a, A253434, A253434.P10769492078062955156.a, A253157, A253157.P9736188220329097692.a, A253433, A253433.P16463016892243520887.a, A253156, A253156.P13647116672860416168.a, A253432, A253432.P3197369354590611943.a]

end A253431

/-! ## A253431.P12303097105346773120

`(A253438(n+1)+A253432(n+1))%A253439(n+1)`
-/

namespace A253431.P12303097105346773120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A253438 (n + 1) + A253432 (n + 1)) (A253439 (n + 1))

end

end A253431.P12303097105346773120

namespace A253431

/-- `(A253438(n+1)+A253432(n+1))%A253439(n+1)` -/
def P12303097105346773120.Spec : Prop :=
  ∀ n, P12303097105346773120.a n = A253431 (n + 1)

end A253431

/-!
# A253432: Number of (n+1) X (5+1) 0..1 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253432, the canonical program `A253432.P3197369354590611943` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253432 has offset 1).

The definition of A253432 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 330 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A253432.P8433643848059230880

`ogf((181-369x+32x^2)/(1-3x+2x^2))`
-/

namespace A253432.P8433643848059230880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [181, -369, 32] [1, -3, 2] n

end

end A253432.P8433643848059230880

namespace A253432

/-- `ogf((181-369x+32x^2)/(1-3x+2x^2))` -/
def P8433643848059230880.Spec : Prop :=
  ∀ n, P8433643848059230880.a n = A253432 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8433643848059230880.correct : P8433643848059230880.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253432, Nat.add_sub_cancel, A253432.P8433643848059230880.a, A253432.P3197369354590611943.a, A253431, A253431.P10925287623896163552.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [181, -369, 32] [1, -3, 2] [1] [1, -3, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A253432

/-! ## A253432.P18398050624365024643

`3*a(n-1)-2*a(n-2)` with `a(0)=181, a(1)=174, a(2)=192`
-/

namespace A253432.P18398050624365024643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [181, 174, 192] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A253432.P18398050624365024643

namespace A253432

/-- `3*a(n-1)-2*a(n-2)` -/
def P18398050624365024643.Spec : Prop :=
  ∀ n, P18398050624365024643.a n = A253432 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18398050624365024643.correct : P18398050624365024643.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253432] [A253432.P18398050624365024643.a, A253432.P3197369354590611943.a] [A253431, A253431.P10925287623896163552.a]

end A253432

/-! ## A253432.P3197369354590611943

`A253431(n+1)+72`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A253432

/-- `A253431(n+1)+72` -/
def P3197369354590611943.Spec : Prop :=
  ∀ n, P3197369354590611943.a n = A253432 (n + 1)

theorem P3197369354590611943.correct : P3197369354590611943.Spec := by
  intro n
  simp only [A253432, Nat.add_sub_cancel]

end A253432

/-! ## A253432.P5391445843343143567

`A253433(n+1)-144`
-/

namespace A253432.P5391445843343143567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253433 (n + 1) - 144

end

end A253432.P5391445843343143567

namespace A253432

/-- `A253433(n+1)-144` -/
def P5391445843343143567.Spec : Prop :=
  ∀ n, P5391445843343143567.a n = A253432 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5391445843343143567.correct : P5391445843343143567.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253432] [A253432.P5391445843343143567.a, A253432.P3197369354590611943.a] [A253431, A253431.P10925287623896163552.a, A253433, A253433.P16463016892243520887.a]

end A253432

/-!
# A253433: Number of (n+1) X (6+1) 0..1 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253433, the canonical program `A253433.P16463016892243520887` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253433 has offset 1).

The definition of A253433 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 330 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A253433.P3255260191134471931

`ogf((325-657x+32x^2)/(1-3x+2x^2))`
-/

namespace A253433.P3255260191134471931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [325, -657, 32] [1, -3, 2] n

end

end A253433.P3255260191134471931

namespace A253433

/-- `ogf((325-657x+32x^2)/(1-3x+2x^2))` -/
def P3255260191134471931.Spec : Prop :=
  ∀ n, P3255260191134471931.a n = A253433 (n + 1)

end A253433

/-! ## A253433.P15305826753352631208

`3*a(n-1)-2*a(n-2)` with `a(0)=325, a(1)=318, a(2)=336`
-/

namespace A253433.P15305826753352631208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [325, 318, 336] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A253433.P15305826753352631208

namespace A253433

/-- `3*a(n-1)-2*a(n-2)` -/
def P15305826753352631208.Spec : Prop :=
  ∀ n, P15305826753352631208.a n = A253433 (n + 1)

end A253433

/-! ## A253433.P16463016892243520887

`A253432(1+n)+144`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A253433

/-- `A253432(1+n)+144` -/
def P16463016892243520887.Spec : Prop :=
  ∀ n, P16463016892243520887.a n = A253433 (n + 1)

theorem P16463016892243520887.correct : P16463016892243520887.Spec := by
  intro n
  simp only [A253433, Nat.add_sub_cancel]

end A253433

/-! ## A253433.P5008976731516222814

`A253431(n+1)+216`
-/

namespace A253433.P5008976731516222814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253431 (n + 1) + 216

end

end A253433.P5008976731516222814

namespace A253433

/-- `A253431(n+1)+216` -/
def P5008976731516222814.Spec : Prop :=
  ∀ n, P5008976731516222814.a n = A253433 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5008976731516222814.correct : P5008976731516222814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253433] [A253433.P5008976731516222814.a, A253433.P16463016892243520887.a] [A253431, A253431.P10925287623896163552.a, A253432, A253432.P3197369354590611943.a]

end A253433

/-!
# A253434: Number of (n+1) X (7+1) 0..1 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253434, the canonical program `A253434.P10769492078062955156` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253434 has offset 1).

The definition of A253434 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 330 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A253434.P16484566218549548196

`3*a(n-1)-2*a(n-2)` with `a(0)=613, a(1)=606, a(2)=624`
-/

namespace A253434.P16484566218549548196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [613, 606, 624] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A253434.P16484566218549548196

namespace A253434

/-- `3*a(n-1)-2*a(n-2)` -/
def P16484566218549548196.Spec : Prop :=
  ∀ n, P16484566218549548196.a n = A253434 (n + 1)

end A253434

/-! ## A253434.P10769492078062955156

`A253433(n+1)+288`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A253434

/-- `A253433(n+1)+288` -/
def P10769492078062955156.Spec : Prop :=
  ∀ n, P10769492078062955156.a n = A253434 (n + 1)

theorem P10769492078062955156.correct : P10769492078062955156.Spec := by
  intro n
  simp only [A253434, Nat.add_sub_cancel]

end A253434

/-! ## A253434.P10955304758326706153

`A253432(n+1)+432`
-/

namespace A253434.P10955304758326706153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253432 (n + 1) + 432

end

end A253434.P10955304758326706153

namespace A253434

/-- `A253432(n+1)+432` -/
def P10955304758326706153.Spec : Prop :=
  ∀ n, P10955304758326706153.a n = A253434 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10955304758326706153.correct : P10955304758326706153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253434] [A253434.P10955304758326706153.a, A253434.P10769492078062955156.a] [A253432, A253432.P3197369354590611943.a, A253433, A253433.P16463016892243520887.a, A253431, A253431.P10925287623896163552.a]

end A253434

/-! ## A253434.P18430619550621617177

`A253431(n+1)+504`
-/

namespace A253434.P18430619550621617177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253431 (n + 1) + 504

end

end A253434.P18430619550621617177

namespace A253434

/-- `A253431(n+1)+504` -/
def P18430619550621617177.Spec : Prop :=
  ∀ n, P18430619550621617177.a n = A253434 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18430619550621617177.correct : P18430619550621617177.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253434] [A253434.P18430619550621617177.a, A253434.P10769492078062955156.a] [A253431, A253431.P10925287623896163552.a, A253433, A253433.P16463016892243520887.a, A253432, A253432.P3197369354590611943.a]

end A253434

/-!
# A253435: T(n,k)=Number of (n+1)X(k+1) 0..1 arrays with every 2X2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253435, there is no canonical definition to state claims against.
-/

/-! ## A253435.P6833234574203765428

`A253159(n+1)-A339559(A022173(n))`
-/

namespace A253435.P6833234574203765428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253159 (n + 1) - A339559 (A022173 n).toNat

end

end A253435.P6833234574203765428

/-! ## A253435.P13440292176906609117

`A253159(n+1)-A339559(A157641(n))`
-/

namespace A253435.P13440292176906609117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253159 (n + 1) - A339559 (A157641 n).toNat

end

end A253435.P13440292176906609117

/-! ## A253435.P11151412738852752888

`A253159(n+1)-A258239(A166979(n+1))`
-/

namespace A253435.P11151412738852752888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253159 (n + 1) - A258239 (A166979 (n + 1)).toNat

end

end A253435.P11151412738852752888

/-!
# A253436: Number of (2+1) X (n+1) 0..1 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253436, the canonical program `A253436.P3134358337529874478` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253436 has offset 1).

The definition of A253436 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 329 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A253436.P13008348925370270847

`ogf((39-59x-26x^2+8x^3+8x^4)/(1-3x+2x^2))`
-/

namespace A253436.P13008348925370270847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [39, -59, -26, 8, 8] [1, -3, 2] n

end

end A253436.P13008348925370270847

namespace A253436

/-- `ogf((39-59x-26x^2+8x^3+8x^4)/(1-3x+2x^2))` -/
def P13008348925370270847.Spec : Prop :=
  ∀ n, P13008348925370270847.a n = A253436 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13008348925370270847.correct : P13008348925370270847.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253436, Nat.add_sub_cancel, A253436.P13008348925370270847.a, A253436.P3134358337529874478.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A253436

/-! ## A253436.P3134358337529874478

`3*a(n-1)-2*a(n-2)` with `a(0)=39, a(1)=58, a(2)=70, a(3)=102, a(4)=174`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253436

/-- `3*a(n-1)-2*a(n-2)` -/
def P3134358337529874478.Spec : Prop :=
  ∀ n, P3134358337529874478.a n = A253436 (n + 1)

theorem P3134358337529874478.correct : P3134358337529874478.Spec := by
  intro n
  simp only [A253436, Nat.add_sub_cancel]

end A253436

/-! ## A253436.P14816689590952758237

`A253435(∑[n+1]+2)`
-/

namespace A253436.P14816689590952758237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253435 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A253436.P14816689590952758237

namespace A253436

/-- `A253435(∑[n+1]+2)` -/
def P14816689590952758237.Spec : Prop :=
  ∀ n, P14816689590952758237.a n = A253436 (n + 1)

end A253436

/-! ## A253436.P13149580163153071920

`filter[A253435(n+3), A021913(#)]`
-/

namespace A253436.P13149580163153071920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253435 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A021913 (f1 j).toNat = 1) n)

end

end A253436.P13149580163153071920

namespace A253436

/-- `filter[A253435(n+3), A021913(#)]` -/
def P13149580163153071920.Spec : Prop :=
  ∀ n, P13149580163153071920.a n = A253436 (n + 1)

end A253436

/-!
# A253437: Number of (3+1) X (n+1) 0..1 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253437, the canonical program `A253437.P16750587170438061742` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253437 has offset 1).

The definition of A253437 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 329 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A253437.P5894728991430077684

`ogf((69-134x+4x^2+11x^3+2x^4)/(1-3x+2x^2))`
-/

namespace A253437.P5894728991430077684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [69, -134, 4, 11, 2] [1, -3, 2] n

end

end A253437.P5894728991430077684

namespace A253437

/-- `ogf((69-134x+4x^2+11x^3+2x^4)/(1-3x+2x^2))` -/
def P5894728991430077684.Spec : Prop :=
  ∀ n, P5894728991430077684.a n = A253437 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5894728991430077684.correct : P5894728991430077684.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253437, Nat.add_sub_cancel, A253437.P5894728991430077684.a, A253437.P16750587170438061742.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A253437

/-! ## A253437.P16750587170438061742

`3*a(n-1)-2*a(n-2)` with `a(0)=69, a(1)=73, a(2)=85, a(3)=120, a(4)=192`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253437

/-- `3*a(n-1)-2*a(n-2)` -/
def P16750587170438061742.Spec : Prop :=
  ∀ n, P16750587170438061742.a n = A253437 (n + 1)

theorem P16750587170438061742.correct : P16750587170438061742.Spec := by
  intro n
  simp only [A253437, Nat.add_sub_cancel]

end A253437

/-! ## A253437.P11831478188563913057

`A253435(∑[n+2]+4)`
-/

namespace A253437.P11831478188563913057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253435 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A253437.P11831478188563913057

namespace A253437

/-- `A253435(∑[n+2]+4)` -/
def P11831478188563913057.Spec : Prop :=
  ∀ n, P11831478188563913057.a n = A253437 (n + 1)

end A253437

/-!
# A253438: Number of (4+1) X (n+1) 0..1 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253438, the canonical program `A253438.P14887730657470701227` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253438 has offset 1).

The definition of A253438 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 329 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A253438.P15547315901315454737

`ogf((109-219x+15x^2+9x^3+2x^4)/(1-3x+2x^2))`
-/

namespace A253438.P15547315901315454737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [109, -219, 15, 9, 2] [1, -3, 2] n

end

end A253438.P15547315901315454737

namespace A253438

/-- `ogf((109-219x+15x^2+9x^3+2x^4)/(1-3x+2x^2))` -/
def P15547315901315454737.Spec : Prop :=
  ∀ n, P15547315901315454737.a n = A253438 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15547315901315454737.correct : P15547315901315454737.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253438, Nat.add_sub_cancel, A253438.P15547315901315454737.a, A253438.P14887730657470701227.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A253438

/-! ## A253438.P14887730657470701227

`3*a(n-1)-2*a(n-2)` with `a(0)=109, a(1)=108, a(2)=121, a(3)=156, a(4)=228`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253438

/-- `3*a(n-1)-2*a(n-2)` -/
def P14887730657470701227.Spec : Prop :=
  ∀ n, P14887730657470701227.a n = A253438 (n + 1)

theorem P14887730657470701227.correct : P14887730657470701227.Spec := by
  intro n
  simp only [A253438, Nat.add_sub_cancel]

end A253438

/-! ## A253438.P11839440719495395664

`A253439(1+n)-72`
-/

namespace A253438.P11839440719495395664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253439 (1 + n) - 72

end

end A253438.P11839440719495395664

namespace A253438

/-- `A253439(1+n)-72` -/
def P11839440719495395664.Spec : Prop :=
  ∀ n, P11839440719495395664.a n = A253438 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11839440719495395664.correct : P11839440719495395664.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253438] [A253438.P11839440719495395664.a, A253438.P14887730657470701227.a] [A253439, A253439.P15114041342093129535.a]

end A253438

/-! ## A253438.P10477905093010779768

`A253155(n+1)+A253441(n+1)-A253158(n+1)`
-/

namespace A253438.P10477905093010779768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253155 (n + 1) + (A253441 (n + 1) - A253158 (n + 1))

end

end A253438.P10477905093010779768

namespace A253438

/-- `A253155(n+1)+A253441(n+1)-A253158(n+1)` -/
def P10477905093010779768.Spec : Prop :=
  ∀ n, P10477905093010779768.a n = A253438 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10477905093010779768.correct : P10477905093010779768.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253438] [A253438.P10477905093010779768.a, A253438.P14887730657470701227.a] [A253155, A253155.P408897868571646331.a, A253158, A253158.P3809926021678167397.a, A253441, A253441.P1164569711511454163.a, A253157, A253157.P9736188220329097692.a, A253440, A253440.P4273520143167882441.a, A253156, A253156.P13647116672860416168.a]

end A253438

/-! ## A253438.P9673056206629764761

`A253431(n+1)+A253440(n+1)-A253433(n+1)`
-/

namespace A253438.P9673056206629764761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253431 (n + 1) + (A253440 (n + 1) - A253433 (n + 1))

end

end A253438.P9673056206629764761

namespace A253438

/-- `A253431(n+1)+A253440(n+1)-A253433(n+1)` -/
def P9673056206629764761.Spec : Prop :=
  ∀ n, P9673056206629764761.a n = A253438 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9673056206629764761.correct : P9673056206629764761.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253438] [A253438.P9673056206629764761.a, A253438.P14887730657470701227.a] [A253431, A253431.P10925287623896163552.a, A253433, A253433.P16463016892243520887.a, A253440, A253440.P4273520143167882441.a, A253155, A253155.P408897868571646331.a, A253157, A253157.P9736188220329097692.a, A253432, A253432.P3197369354590611943.a, A253156, A253156.P13647116672860416168.a]

end A253438

/-! ## A253438.P18417677046116942125

`A253431(n+1)+A253441(n+1)-A253434(n+1)`
-/

namespace A253438.P18417677046116942125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253431 (n + 1) + (A253441 (n + 1) - A253434 (n + 1))

end

end A253438.P18417677046116942125

namespace A253438

/-- `A253431(n+1)+A253441(n+1)-A253434(n+1)` -/
def P18417677046116942125.Spec : Prop :=
  ∀ n, P18417677046116942125.a n = A253438 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18417677046116942125.correct : P18417677046116942125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253438] [A253438.P18417677046116942125.a, A253438.P14887730657470701227.a] [A253431, A253431.P10925287623896163552.a, A253434, A253434.P10769492078062955156.a, A253441, A253441.P1164569711511454163.a, A253433, A253433.P16463016892243520887.a, A253440, A253440.P4273520143167882441.a, A253155, A253155.P408897868571646331.a, A253157, A253157.P9736188220329097692.a, A253432, A253432.P3197369354590611943.a, A253156, A253156.P13647116672860416168.a]

end A253438

/-! ## A253438.P11410567916505152515

`A253431(n+1)+A253439(n+1)%A253432(n+1)`
-/

namespace A253438.P11410567916505152515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253431 (n + 1) + Int.tmod (A253439 (n + 1)) (A253432 (n + 1))

end

end A253438.P11410567916505152515

namespace A253438

/-- `A253431(n+1)+A253439(n+1)%A253432(n+1)` -/
def P11410567916505152515.Spec : Prop :=
  ∀ n, P11410567916505152515.a n = A253438 (n + 1)

end A253438

/-!
# A253439: Number of (5+1) X (n+1) 0..1 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253439, the canonical program `A253439.P15114041342093129535` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253439 has offset 1).

The definition of A253439 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 330 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A253439.P1774469336395757849

`ogf((181-363x+15x^2+9x^3+2x^4)/(1-3x+2x^2))`
-/

namespace A253439.P1774469336395757849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [181, -363, 15, 9, 2] [1, -3, 2] n

end

end A253439.P1774469336395757849

namespace A253439

/-- `ogf((181-363x+15x^2+9x^3+2x^4)/(1-3x+2x^2))` -/
def P1774469336395757849.Spec : Prop :=
  ∀ n, P1774469336395757849.a n = A253439 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P1774469336395757849.correct : P1774469336395757849.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253439, Nat.add_sub_cancel, A253439.P1774469336395757849.a, A253439.P15114041342093129535.a, A253438, A253438.P14887730657470701227.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [181, -363, 15, 9, 2] [1, -3, 2] [1] [1, -3, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A253439

/-! ## A253439.P16848953771613762549

`3*a(n-1)-2*a(n-2)` with `a(0)=181, a(1)=180, a(2)=193, a(3)=228, a(4)=300`
-/

namespace A253439.P16848953771613762549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [181, 180, 193, 228, 300] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A253439.P16848953771613762549

namespace A253439

/-- `3*a(n-1)-2*a(n-2)` -/
def P16848953771613762549.Spec : Prop :=
  ∀ n, P16848953771613762549.a n = A253439 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16848953771613762549.correct : P16848953771613762549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253439] [A253439.P16848953771613762549.a, A253439.P15114041342093129535.a] [A253438, A253438.P14887730657470701227.a]

end A253439

/-! ## A253439.P15114041342093129535

`A253438(n+1)+72`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A253439

/-- `A253438(n+1)+72` -/
def P15114041342093129535.Spec : Prop :=
  ∀ n, P15114041342093129535.a n = A253439 (n + 1)

theorem P15114041342093129535.correct : P15114041342093129535.Spec := by
  intro n
  simp only [A253439, Nat.add_sub_cancel]

end A253439

/-! ## A253439.P15226995815835451384

`A253440(1+n)-144`
-/

namespace A253439.P15226995815835451384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253440 (1 + n) - 144

end

end A253439.P15226995815835451384

namespace A253439

/-- `A253440(1+n)-144` -/
def P15226995815835451384.Spec : Prop :=
  ∀ n, P15226995815835451384.a n = A253439 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15226995815835451384.correct : P15226995815835451384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253439] [A253439.P15226995815835451384.a, A253439.P15114041342093129535.a] [A253438, A253438.P14887730657470701227.a, A253440, A253440.P4273520143167882441.a, A253155, A253155.P408897868571646331.a, A253157, A253157.P9736188220329097692.a, A253156, A253156.P13647116672860416168.a]

end A253439

/-! ## A253439.P2398614349590977912

`A253432(n+1)+A253441(n+1)-A253434(n+1)`
-/

namespace A253439.P2398614349590977912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253432 (n + 1) + (A253441 (n + 1) - A253434 (n + 1))

end

end A253439.P2398614349590977912

namespace A253439

/-- `A253432(n+1)+A253441(n+1)-A253434(n+1)` -/
def P2398614349590977912.Spec : Prop :=
  ∀ n, P2398614349590977912.a n = A253439 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2398614349590977912.correct : P2398614349590977912.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253439] [A253439.P2398614349590977912.a, A253439.P15114041342093129535.a] [A253432, A253432.P3197369354590611943.a, A253434, A253434.P10769492078062955156.a, A253438, A253438.P14887730657470701227.a, A253441, A253441.P1164569711511454163.a, A253431, A253431.P10925287623896163552.a, A253433, A253433.P16463016892243520887.a, A253440, A253440.P4273520143167882441.a, A253155, A253155.P408897868571646331.a, A253157, A253157.P9736188220329097692.a, A253156, A253156.P13647116672860416168.a]

end A253439

/-!
# A253440: Number of (6+1) X (n+1) 0..1 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253440, the canonical program `A253440.P4273520143167882441` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253440 has offset 1).

The definition of A253440 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 330 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A253440.P8905571865430161914

`ogf((325-651x+15x^2+9x^3+2x^4)/(1-3x+2x^2))`
-/

namespace A253440.P8905571865430161914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [325, -651, 15, 9, 2] [1, -3, 2] n

end

end A253440.P8905571865430161914

namespace A253440

/-- `ogf((325-651x+15x^2+9x^3+2x^4)/(1-3x+2x^2))` -/
def P8905571865430161914.Spec : Prop :=
  ∀ n, P8905571865430161914.a n = A253440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8905571865430161914.correct : P8905571865430161914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253440] [A253440.P8905571865430161914.a, A253440.P4273520143167882441.a] [A253155, A253155.P408897868571646331.a, A253157, A253157.P9736188220329097692.a, A253438, A253438.P14887730657470701227.a, A253156, A253156.P13647116672860416168.a]

end A253440

/-! ## A253440.P632998872247164053

`3*a(n-1)-2*a(n-2)` with `a(0)=325, a(1)=324, a(2)=337, a(3)=372, a(4)=444`
-/

namespace A253440.P632998872247164053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [325, 324, 337, 372, 444] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A253440.P632998872247164053

namespace A253440

/-- `3*a(n-1)-2*a(n-2)` -/
def P632998872247164053.Spec : Prop :=
  ∀ n, P632998872247164053.a n = A253440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P632998872247164053.correct : P632998872247164053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253440] [A253440.P632998872247164053.a, A253440.P4273520143167882441.a] [A253155, A253155.P408897868571646331.a, A253157, A253157.P9736188220329097692.a, A253438, A253438.P14887730657470701227.a, A253156, A253156.P13647116672860416168.a]

end A253440

/-! ## A253440.P8241095613361626059

`A253441(1+n)-288`
-/

namespace A253440.P8241095613361626059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253441 (1 + n) - 288

end

end A253440.P8241095613361626059

namespace A253440

/-- `A253441(1+n)-288` -/
def P8241095613361626059.Spec : Prop :=
  ∀ n, P8241095613361626059.a n = A253440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8241095613361626059.correct : P8241095613361626059.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253440] [A253440.P8241095613361626059.a, A253440.P4273520143167882441.a] [A253155, A253155.P408897868571646331.a, A253157, A253157.P9736188220329097692.a, A253438, A253438.P14887730657470701227.a, A253441, A253441.P1164569711511454163.a, A253156, A253156.P13647116672860416168.a]

end A253440

/-! ## A253440.P13160057584425127408

`A253439(n+1)+4/(1/6)²`
-/

namespace A253440.P13160057584425127408
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253439 (n + 1) : ℚ) + 4 / ((1 : ℚ) / 6) ^ 2

end

end A253440.P13160057584425127408

namespace A253440

/-- `A253439(n+1)+4/(1/6)²` -/
def P13160057584425127408.Spec : Prop :=
  ∀ n, P13160057584425127408.a n = (A253440 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13160057584425127408.correct : P13160057584425127408.Spec := by
  intro n
  simp only [A253440, Nat.add_sub_cancel, A253440.P13160057584425127408.a, A253440.P4273520143167882441.a, A253155, A253155.P408897868571646331.a, A253157, A253157.P9736188220329097692.a, A253438, A253438.P14887730657470701227.a, A253439, A253439.P15114041342093129535.a, A253156, A253156.P13647116672860416168.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A253440

/-! ## A253440.P4273520143167882441

`A253157(n+1)+A253438(n+1)-A253155(n+1)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A253440

/-- `A253157(n+1)+A253438(n+1)-A253155(n+1)` -/
def P4273520143167882441.Spec : Prop :=
  ∀ n, P4273520143167882441.a n = A253440 (n + 1)

theorem P4273520143167882441.correct : P4273520143167882441.Spec := by
  intro n
  simp only [A253440, Nat.add_sub_cancel]

end A253440

/-! ## A253440.P12219658535290095263

`A253433(n+1)+A253438(n+1)-A253431(n+1)`
-/

namespace A253440.P12219658535290095263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253433 (n + 1) + (A253438 (n + 1) - A253431 (n + 1))

end

end A253440.P12219658535290095263

namespace A253440

/-- `A253433(n+1)+A253438(n+1)-A253431(n+1)` -/
def P12219658535290095263.Spec : Prop :=
  ∀ n, P12219658535290095263.a n = A253440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12219658535290095263.correct : P12219658535290095263.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253440] [A253440.P12219658535290095263.a, A253440.P4273520143167882441.a] [A253155, A253155.P408897868571646331.a, A253157, A253157.P9736188220329097692.a, A253431, A253431.P10925287623896163552.a, A253433, A253433.P16463016892243520887.a, A253438, A253438.P14887730657470701227.a, A253156, A253156.P13647116672860416168.a, A253432, A253432.P3197369354590611943.a]

end A253440

/-! ## A253440.P17948952583112518801

`A253433(n+1)+A253439(n+1)-A253432(n+1)`
-/

namespace A253440.P17948952583112518801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253433 (n + 1) + (A253439 (n + 1) - A253432 (n + 1))

end

end A253440.P17948952583112518801

namespace A253440

/-- `A253433(n+1)+A253439(n+1)-A253432(n+1)` -/
def P17948952583112518801.Spec : Prop :=
  ∀ n, P17948952583112518801.a n = A253440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17948952583112518801.correct : P17948952583112518801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253440] [A253440.P17948952583112518801.a, A253440.P4273520143167882441.a] [A253155, A253155.P408897868571646331.a, A253157, A253157.P9736188220329097692.a, A253432, A253432.P3197369354590611943.a, A253433, A253433.P16463016892243520887.a, A253438, A253438.P14887730657470701227.a, A253439, A253439.P15114041342093129535.a, A253156, A253156.P13647116672860416168.a, A253431, A253431.P10925287623896163552.a]

end A253440

/-!
# A253441: Number of (7+1) X (n+1) 0..1 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253441, the canonical program `A253441.P1164569711511454163` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253441 has offset 1).

The definition of A253441 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 330 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A253441.P18090984644588529980

`3*a(n-1)-2*a(n-2)` with `a(0)=613, a(1)=612, a(2)=625, a(3)=660, a(4)=732`
-/

namespace A253441.P18090984644588529980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [613, 612, 625, 660, 732] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A253441.P18090984644588529980

namespace A253441

/-- `3*a(n-1)-2*a(n-2)` -/
def P18090984644588529980.Spec : Prop :=
  ∀ n, P18090984644588529980.a n = A253441 (n + 1)

end A253441

/-! ## A253441.P1164569711511454163

`A253440(1+n)+288`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A253441

/-- `A253440(1+n)+288` -/
def P1164569711511454163.Spec : Prop :=
  ∀ n, P1164569711511454163.a n = A253441 (n + 1)

theorem P1164569711511454163.correct : P1164569711511454163.Spec := by
  intro n
  simp only [A253441, Nat.add_sub_cancel]

end A253441

/-! ## A253441.P763075248015956411

`A253158(n+1)+A253438(n+1)-A253155(n+1)`
-/

namespace A253441.P763075248015956411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253158 (n + 1) + (A253438 (n + 1) - A253155 (n + 1))

end

end A253441.P763075248015956411

namespace A253441

/-- `A253158(n+1)+A253438(n+1)-A253155(n+1)` -/
def P763075248015956411.Spec : Prop :=
  ∀ n, P763075248015956411.a n = A253441 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P763075248015956411.correct : P763075248015956411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253441] [A253441.P763075248015956411.a, A253441.P1164569711511454163.a] [A253155, A253155.P408897868571646331.a, A253158, A253158.P3809926021678167397.a, A253438, A253438.P14887730657470701227.a, A253440, A253440.P4273520143167882441.a, A253157, A253157.P9736188220329097692.a, A253156, A253156.P13647116672860416168.a]

end A253441

/-! ## A253441.P1091400088709970978

`A253434(n+1)+A253438(n+1)-A253431(n+1)`
-/

namespace A253441.P1091400088709970978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253434 (n + 1) + (A253438 (n + 1) - A253431 (n + 1))

end

end A253441.P1091400088709970978

namespace A253441

/-- `A253434(n+1)+A253438(n+1)-A253431(n+1)` -/
def P1091400088709970978.Spec : Prop :=
  ∀ n, P1091400088709970978.a n = A253441 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1091400088709970978.correct : P1091400088709970978.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253441] [A253441.P1091400088709970978.a, A253441.P1164569711511454163.a] [A253431, A253431.P10925287623896163552.a, A253434, A253434.P10769492078062955156.a, A253438, A253438.P14887730657470701227.a, A253440, A253440.P4273520143167882441.a, A253155, A253155.P408897868571646331.a, A253157, A253157.P9736188220329097692.a, A253433, A253433.P16463016892243520887.a, A253156, A253156.P13647116672860416168.a, A253432, A253432.P3197369354590611943.a]

end A253441

/-! ## A253441.P646002357690040968

`A253434(n+1)+A253439(n+1)-A253432(n+1)`
-/

namespace A253441.P646002357690040968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253434 (n + 1) + (A253439 (n + 1) - A253432 (n + 1))

end

end A253441.P646002357690040968

namespace A253441

/-- `A253434(n+1)+A253439(n+1)-A253432(n+1)` -/
def P646002357690040968.Spec : Prop :=
  ∀ n, P646002357690040968.a n = A253441 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P646002357690040968.correct : P646002357690040968.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253441] [A253441.P646002357690040968.a, A253441.P1164569711511454163.a] [A253432, A253432.P3197369354590611943.a, A253434, A253434.P10769492078062955156.a, A253439, A253439.P15114041342093129535.a, A253440, A253440.P4273520143167882441.a, A253155, A253155.P408897868571646331.a, A253157, A253157.P9736188220329097692.a, A253431, A253431.P10925287623896163552.a, A253433, A253433.P16463016892243520887.a, A253438, A253438.P14887730657470701227.a, A253156, A253156.P13647116672860416168.a]

end A253441

/-!
# A253442: Expansion of x * (96 - 816*x) / ((1 - x) * (1 - 1442*x + x^2)) in powers of x.

The programs for A253442, there is no canonical definition to state claims against.
-/

/-! ## A253442.P7061151188535524431

`A253410(2*(n+1))`
-/

namespace A253442.P7061151188535524431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253410 (2 * (n + 1))

end

end A253442.P7061151188535524431

/-! ## A253442.P12409733378177236689

`A254332(4*(n+1))`
-/

namespace A253442.P12409733378177236689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254332 (4 * (n + 1))

end

end A253442.P12409733378177236689

/-! ## A253442.P5553097688912648378

`A129556(A004767(n)+1)+1`
-/

namespace A253442.P5553097688912648378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129556 (A004767 n + 1).toNat + 1

end

end A253442.P5553097688912648378

/-!
# A253444: Lengths of runs of identical terms in A253443.

The programs for A253444, there is no canonical definition to state claims against.
-/

/-! ## A253444.P3038903212193767640

`Δ[record[A109736(n+3)]]`
-/

namespace A253444.P3038903212193767640
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109736 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A253444.P3038903212193767640

/-! ## A253444.P6376520508198210897

`record[A109736(n+4)]-record[A109736(n+3)]`
-/

namespace A253444.P6376520508198210897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109736 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109736 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

end

end A253444.P6376520508198210897

/-! ## A253444.P14266445735874326482

`runs[A253443(n+4)]`
-/

namespace A253444.P14266445735874326482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253443 (n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A253444.P14266445735874326482

/-! ## A253444.P14710835336053480077

`Δ[lt[A109890(n+3), A253443(n+4)]]`
-/

namespace A253444.P14710835336053480077
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109890 (n + 3)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253443 (n + 4)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A253444.P14710835336053480077

/-! ## A253444.P12038601512368537153

`Δ[record[A094341(n+3)]]`
-/

namespace A253444.P12038601512368537153
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094341 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A253444.P12038601512368537153

/-!
# A253445: a(n) = concatenation of n^2 with itself.

The programs for A253445, the canonical program `A253445.P3990577317114025195` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253445 has offset 1).

The definition of A253445 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253445.P3990577317114025195

`A020338((n+1)²)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A253445

/-- `A020338((n+1)²)` -/
def P3990577317114025195.Spec : Prop :=
  ∀ n, P3990577317114025195.a n = A253445 (n + 1)

theorem P3990577317114025195.correct : P3990577317114025195.Spec := by
  intro n
  simp only [A253445, Nat.add_sub_cancel]

end A253445

/-! ## A253445.P13495600821694110180

`(n+1)²*(1+10^(1+A004216((n+1)²)))`
-/

namespace A253445.P13495600821694110180
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) * (1 + (10 : ℚ) ^ (1 + A004216 ((n + 1) ^ 2) : ℤ))

end

end A253445.P13495600821694110180

namespace A253445

/-- `(n+1)²*(1+10^(1+A004216((n+1)²)))` -/
def P13495600821694110180.Spec : Prop :=
  ∀ n, P13495600821694110180.a n = (A253445 (n + 1) : ℚ)

end A253445

/-! ## A253445.P12022600650281215413

`(n+1)*(A053061(n+1)-(n²+n))`
-/

namespace A253445.P12022600650281215413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A053061 (n + 1) - (n ^ 2 + n : ℤ))

end

end A253445.P12022600650281215413

namespace A253445

/-- `(n+1)*(A053061(n+1)-(n²+n))` -/
def P12022600650281215413.Spec : Prop :=
  ∀ n, P12022600650281215413.a n = A253445 (n + 1)

end A253445

/-! ## A253445.P12035248970199348733

`A002378(n)+A239461(n+1)/(n+1)`
-/

namespace A253445.P12035248970199348733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002378 n : ℚ) + (A239461 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A253445.P12035248970199348733

namespace A253445

/-- `A002378(n)+A239461(n+1)/(n+1)` -/
def P12035248970199348733.Spec : Prop :=
  ∀ n, P12035248970199348733.a n = (A253445 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12035248970199348733.correct : P12035248970199348733.Spec := by
  intro n
  simp only [A253445, Nat.add_sub_cancel, A253445.P12035248970199348733.a, A253445.P3990577317114025195.a, A002378, A002378.P6342434596694243671.a, A020338, A020338.P4106658568687796505.a, A239461, A239461.P12041808004721065073.a, A004216, A004216.P11701108540860389608.a, A055642, A055642.P2478179801723442865.a, A196563, A196563.P12192156625480906411.a, A196564, A196564.P8945567313368503187.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A253445

/-! ## A253445.P1766064348766944483

`(n+1)*(A239464(n+1)+n)`
-/

namespace A253445.P1766064348766944483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A239464 (n + 1) + (n : ℤ))

end

end A253445.P1766064348766944483

namespace A253445

/-- `(n+1)*(A239464(n+1)+n)` -/
def P1766064348766944483.Spec : Prop :=
  ∀ n, P1766064348766944483.a n = A253445 (n + 1)

end A253445

/-! ## A253445.P11063689451783710488

`A002378(n)+lcm(n+1, A239464(n+1))`
-/

namespace A253445.P11063689451783710488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n + (Int.lcm (n + 1 : ℤ) (A239464 (n + 1)) : ℤ)

end

end A253445.P11063689451783710488

namespace A253445

/-- `A002378(n)+lcm(n+1, A239464(n+1))` -/
def P11063689451783710488.Spec : Prop :=
  ∀ n, P11063689451783710488.a n = A253445 (n + 1)

end A253445

/-! ## A253445.P3468328075425889967

`record[A020338(A133310(n)²)]`
-/

namespace A253445.P3468328075425889967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020338 (A133310 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253445.P3468328075425889967

namespace A253445

/-- `record[A020338(A133310(n)²)]` -/
def P3468328075425889967.Spec : Prop :=
  ∀ n, P3468328075425889967.a n = A253445 (n + 1)

end A253445

/-! ## A253445.P14723222165726137893

`record[A020338(A328399(n)²)]`
-/

namespace A253445.P14723222165726137893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020338 (A328399 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253445.P14723222165726137893

namespace A253445

/-- `record[A020338(A328399(n)²)]` -/
def P14723222165726137893.Spec : Prop :=
  ∀ n, P14723222165726137893.a n = A253445 (n + 1)

end A253445

/-!
# A253446: Indices of centered heptagonal numbers (A069099) which are also centered octagonal numbers (A016754).

The programs for A253446, the canonical program `A253446.P5688199344253049094` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253446 has offset 1).

The definition of A253446 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253446.P8986148951473097734

`ogf((1-15x)/(1-31x+31x^2-x^3))`
-/

namespace A253446.P8986148951473097734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -15] [1, -31, 31, -1] n

end

end A253446.P8986148951473097734

namespace A253446

/-- `ogf((1-15x)/(1-31x+31x^2-x^3))` -/
def P8986148951473097734.Spec : Prop :=
  ∀ n, P8986148951473097734.a n = A253446 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8986148951473097734.correct : P8986148951473097734.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253446, Nat.add_sub_cancel, A253446.P8986148951473097734.a, A253446.P5688199344253049094.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A253446

/-! ## A253446.P5688199344253049094

`31*a(n-1)-31*a(n-2)+a(n-3)` with `a(0)=1, a(1)=16, a(2)=465`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253446

/-- `31*a(n-1)-31*a(n-2)+a(n-3)` -/
def P5688199344253049094.Spec : Prop :=
  ∀ n, P5688199344253049094.a n = A253446 (n + 1)

theorem P5688199344253049094.correct : P5688199344253049094.Spec := by
  intro n
  simp only [A253446, Nat.add_sub_cancel]

end A253446

/-! ## A253446.P13679417986169023548

`∑[30*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=15`
-/

namespace A253446.P13679417986169023548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n f1 =>
  30 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253446.P13679417986169023548

namespace A253446

/-- `∑[30*a(n-1)-a(n-2)]` -/
def P13679417986169023548.Spec : Prop :=
  ∀ n, P13679417986169023548.a n = A253446 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13679417986169023548.correct : P13679417986169023548.Spec := by
  sequence_tactic Tactics.keepers_merged [A253446] [A253446.P13679417986169023548.f1, A253446.P13679417986169023548.a, A253446.P5688199344253049094.a] []

end A253446

/-! ## A253446.P6996927334259889593

`∑[A068203(n)]`
-/

namespace A253446.P6996927334259889593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068203 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253446.P6996927334259889593

namespace A253446

/-- `∑[A068203(n)]` -/
def P6996927334259889593.Spec : Prop :=
  ∀ n, P6996927334259889593.a n = A253446 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6996927334259889593.correct : P6996927334259889593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253446] [A253446.P6996927334259889593.f1, A253446.P6996927334259889593.a, A253446.P5688199344253049094.a] [A068203, A068203.P6636843592554519852.a]

end A253446

/-! ## A253446.P7841873686219597029

`ceil(A157878(n+1)/2)`
-/

namespace A253446.P7841873686219597029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157878 (n + 1) : ℚ) / 2⌉

end

end A253446.P7841873686219597029

namespace A253446

/-- `ceil(A157878(n+1)/2)` -/
def P7841873686219597029.Spec : Prop :=
  ∀ n, P7841873686219597029.a n = A253446 (n + 1)

end A253446

/-! ## A253446.P11306200948790795553

`∑[2*A322709(n)+1]`
-/

namespace A253446.P11306200948790795553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A322709 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253446.P11306200948790795553

namespace A253446

/-- `∑[2*A322709(n)+1]` -/
def P11306200948790795553.Spec : Prop :=
  ∀ n, P11306200948790795553.a n = A253446 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11306200948790795553.correct : P11306200948790795553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253446] [A253446.P11306200948790795553.f1, A253446.P11306200948790795553.a, A253446.P5688199344253049094.a] [A322709, A322709.P8172770795328590569.a]

end A253446

/-! ## A253446.P147712454591192134

`(A041096(2*n)/7+1)/2`
-/

namespace A253446.P147712454591192134
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A041096 (2 * n) : ℚ) / 7 + 1) / 2

end

end A253446.P147712454591192134

namespace A253446

/-- `(A041096(2*n)/7+1)/2` -/
def P147712454591192134.Spec : Prop :=
  ∀ n, P147712454591192134.a n = (A253446 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P147712454591192134.correct : P147712454591192134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253446] [A253446.P147712454591192134.a, A253446.P5688199344253049094.a] [A041096, A041096.P9941777180535196383.a]

end A253446

/-! ## A253446.P11555513888352895885

`(A295336(2*n+1)-A295336(2*n))*A295337(2*n+1)`
-/

namespace A253446.P11555513888352895885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A295336 (2 * n + 1) - A295336 (2 * n)) * A295337 (2 * n + 1)

end

end A253446.P11555513888352895885

namespace A253446

/-- `(A295336(2*n+1)-A295336(2*n))*A295337(2*n+1)` -/
def P11555513888352895885.Spec : Prop :=
  ∀ n, P11555513888352895885.a n = A253446 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11555513888352895885.correct : P11555513888352895885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253446] [A253446.P11555513888352895885.a, A253446.P5688199344253049094.a] [A295336, A295336.P15889697906651063616.a, A295337, A295337.P1952045544295321698.a]

end A253446

/-!
# A253447: Indices of centered octagonal numbers (A016754) which are also centered heptagonal numbers (A069099).

The programs for A253447, the canonical program `A253447.P3647515596551212490` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253447 has offset 1).

The definition of A253447 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253447.P14808503913003919687

`ogf((1-16x+x^2)/(1-31x+31x^2-x^3))`
-/

namespace A253447.P14808503913003919687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -16, 1] [1, -31, 31, -1] n

end

end A253447.P14808503913003919687

namespace A253447

/-- `ogf((1-16x+x^2)/(1-31x+31x^2-x^3))` -/
def P14808503913003919687.Spec : Prop :=
  ∀ n, P14808503913003919687.a n = A253447 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14808503913003919687.correct : P14808503913003919687.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253447, Nat.add_sub_cancel, A253447.P14808503913003919687.a, A253447.P3647515596551212490.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A253447

/-! ## A253447.P3647515596551212490

`31*a(n-1)-31*a(n-2)+a(n-3)` with `a(0)=1, a(1)=15, a(2)=435`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253447

/-- `31*a(n-1)-31*a(n-2)+a(n-3)` -/
def P3647515596551212490.Spec : Prop :=
  ∀ n, P3647515596551212490.a n = A253447 (n + 1)

theorem P3647515596551212490.correct : P3647515596551212490.Spec := by
  intro n
  simp only [A253447, Nat.add_sub_cancel]

end A253447

/-! ## A253447.P10103933770227229678

`ceil(A157877(n+1)/2)`
-/

namespace A253447.P10103933770227229678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157877 (n + 1) : ℚ) / 2⌉

end

end A253447.P10103933770227229678

namespace A253447

/-- `ceil(A157877(n+1)/2)` -/
def P10103933770227229678.Spec : Prop :=
  ∀ n, P10103933770227229678.a n = A253447 (n + 1)

end A253447

/-! ## A253447.P9902328600097523612

`round(A041097(2*n)/2)`
-/

namespace A253447.P9902328600097523612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A041097 (2 * n) : ℚ) / 2)

end

end A253447.P9902328600097523612

namespace A253447

/-- `round(A041097(2*n)/2)` -/
def P9902328600097523612.Spec : Prop :=
  ∀ n, P9902328600097523612.a n = A253447 (n + 1)

end A253447

/-! ## A253447.P12295358829707851414

`round(A041419(2*n)/2)`
-/

namespace A253447.P12295358829707851414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A041419 (2 * n) : ℚ) / 2)

end

end A253447.P12295358829707851414

namespace A253447

/-- `round(A041419(2*n)/2)` -/
def P12295358829707851414.Spec : Prop :=
  ∀ n, P12295358829707851414.a n = A253447 (n + 1)

end A253447

/-! ## A253447.P6329996761358349327

`A068203(n)+1-a(n-1)` with `a(0)=1`
-/

namespace A253447.P6329996761358349327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A068203 n + (1 - a (n - 1))

end

end A253447.P6329996761358349327

namespace A253447

/-- `A068203(n)+1-a(n-1)` -/
def P6329996761358349327.Spec : Prop :=
  ∀ n, P6329996761358349327.a n = A253447 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6329996761358349327.correct : P6329996761358349327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253447] [A253447.P6329996761358349327.a, A253447.P3647515596551212490.a] [A068203, A068203.P6636843592554519852.a]

end A253447

/-!
# A253448: Number of (n+1)X(n+1) 0..2 arrays with every 2X2 subblock diagonal minus antidiagonal sum nondecreasing horizontally and vertically.

The programs for A253448, there is no canonical definition to state claims against.
-/

/-! ## A253448.P11037479183884612778

`A253456(∑[4*n]+1)`
-/

namespace A253448.P11037479183884612778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253456 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A253448.P11037479183884612778

/-! ## A253448.P15952187069889888928

`record[A003982(n)*A253456(n+1)]`
-/

namespace A253448.P15952187069889888928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A253456 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253448.P15952187069889888928

/-! ## A253448.P2553468897631275358

`record[A214505(n)*A253456(n+1)]`
-/

namespace A253448.P2553468897631275358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214505 n * A253456 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253448.P2553468897631275358

/-! ## A253448.P16742648522496283442

`record[gcd(A003987(n), A253456(n+1))]`
-/

namespace A253448.P16742648522496283442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A253456 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253448.P16742648522496283442

/-!
# A253449: Number of (n+1) X (1+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally and vertically.

The programs for A253449, there is no canonical definition to state claims against.
-/

/-! ## A253449.P4455920258525817004

`A253456(1+∑[n])`
-/

namespace A253449.P4455920258525817004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253456 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A253449.P4455920258525817004

/-! ## A253449.P15566302100941289612

`A253495(1+∑[n])`
-/

namespace A253449.P15566302100941289612
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253495 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A253449.P15566302100941289612

/-! ## A253449.P1375567987680964440

`record[A253495(n+1)]`
-/

namespace A253449.P1375567987680964440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253495 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253449.P1375567987680964440

/-! ## A253449.P17663444673804030986

`record[A253456(A056534(n+1))]`
-/

namespace A253449.P17663444673804030986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253456 (A056534 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253449.P17663444673804030986

/-! ## A253449.P9448107913014897012

`record[A253456(A254052(n+1))]`
-/

namespace A253449.P9448107913014897012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253456 (A254052 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253449.P9448107913014897012

/-!
# A253450: Number of (n+1) X (2+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally and vertically.

The programs for A253450, there is no canonical definition to state claims against.
-/

/-! ## A253450.P7642819028039804756

`A253456(2+∑[n+1])`
-/

namespace A253450.P7642819028039804756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253456 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A253450.P7642819028039804756

/-! ## A253450.P4429579929508929583

`record[A253456(A008795(n)+2)]`
-/

namespace A253450.P4429579929508929583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253456 (A008795 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253450.P4429579929508929583

/-! ## A253450.P13866221150592021475

`record[A010054(n)*A253456(n+2)]`
-/

namespace A253450.P13866221150592021475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A253456 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253450.P13866221150592021475

/-! ## A253450.P14452029713168773243

`record[root(A253456(n+2), A263643(n+1))]`
-/

namespace A253450.P14452029713168773243
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A253456 (n + 2) : ℝ) ^ (1 / (A263643 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253450.P14452029713168773243

/-!
# A253451: Number of (n+1) X (3+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally and vertically.

The programs for A253451, there is no canonical definition to state claims against.
-/

/-! ## A253451.P11392276261550304377

`A253456(∑[n+2]+4)`
-/

namespace A253451.P11392276261550304377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253456 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A253451.P11392276261550304377

/-! ## A253451.P16631563953008648738

`record[A253456(A008795(n)+3)]`
-/

namespace A253451.P16631563953008648738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253456 (A008795 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253451.P16631563953008648738

/-! ## A253451.P8276064062990884083

`record[A054525(n+1)*A253456(n+4)]`
-/

namespace A253451.P8276064062990884083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054525 (n + 1) * A253456 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253451.P8276064062990884083

/-!
# A253452: Number of (n+1) X (4+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally and vertically.

The programs for A253452, there is no canonical definition to state claims against.
-/

/-! ## A253452.P14786453417470260845

`A253456(∑[n+3]+7)`
-/

namespace A253452.P14786453417470260845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253456 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A253452.P14786453417470260845

/-!
# A253453: Number of (n+1) X (5+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally and vertically.

The programs for A253453, there is no canonical definition to state claims against.
-/

/-! ## A253453.P8150953051970492278

`A253456(∑[n+4]+11)`
-/

namespace A253453.P8150953051970492278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253456 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A253453.P8150953051970492278

/-! ## A253453.P6001148076764637781

`record[A253456(A167499(col(n)+3))]`
-/

namespace A253453.P6001148076764637781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253456 (A167499 (SequenceMachineLib.triCol n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253453.P6001148076764637781

/-!
# A253454: Number of (n+1) X (6+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally and vertically.

The programs for A253454, there is no canonical definition to state claims against.
-/

/-! ## A253454.P9846315090378746220

`A253456(C(n+6, 2)+6)`
-/

namespace A253454.P9846315090378746220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253456 (Nat.choose (n + 6) 2 + 6)

end

end A253454.P9846315090378746220

/-!
# A253455: Number of (n+1) X (7+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally and vertically.

The programs for A253455, there is no canonical definition to state claims against.
-/

/-! ## A253455.P17346620698605629476

`A253456(A374008(n+1))`
-/

namespace A253455.P17346620698605629476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253456 (A374008 (n + 1)).toNat

end

end A253455.P17346620698605629476

/-!
# A253457: Indices of centered hexagonal numbers (A003215) which are also centered heptagonal numbers (A069099).

The programs for A253457, the canonical program `A253457.P18356821852052065236` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253457 has offset 1).

The definition of A253457 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253457.P10114201765718075165

`ogf((1-13x)/(1-27x+27x^2-x^3))`
-/

namespace A253457.P10114201765718075165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -13] [1, -27, 27, -1] n

end

end A253457.P10114201765718075165

namespace A253457

/-- `ogf((1-13x)/(1-27x+27x^2-x^3))` -/
def P10114201765718075165.Spec : Prop :=
  ∀ n, P10114201765718075165.a n = A253457 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10114201765718075165.correct : P10114201765718075165.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253457, Nat.add_sub_cancel, A253457.P10114201765718075165.a, A253457.P18356821852052065236.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A253457

/-! ## A253457.P18356821852052065236

`27*a(n-1)-27*a(n-2)+a(n-3)` with `a(0)=1, a(1)=14, a(2)=351`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253457

/-- `27*a(n-1)-27*a(n-2)+a(n-3)` -/
def P18356821852052065236.Spec : Prop :=
  ∀ n, P18356821852052065236.a n = A253457 (n + 1)

theorem P18356821852052065236.correct : P18356821852052065236.Spec := by
  intro n
  simp only [A253457, Nat.add_sub_cancel]

end A253457

/-! ## A253457.P17106315247964957492

`∑[26*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=13`
-/

namespace A253457.P17106315247964957492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 13] fun n f1 =>
  26 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253457.P17106315247964957492

namespace A253457

/-- `∑[26*a(n-1)-a(n-2)]` -/
def P17106315247964957492.Spec : Prop :=
  ∀ n, P17106315247964957492.a n = A253457 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17106315247964957492.correct : P17106315247964957492.Spec := by
  sequence_tactic Tactics.keepers_merged [A253457] [A253457.P17106315247964957492.f1, A253457.P17106315247964957492.a, A253457.P18356821852052065236.a] []

end A253457

/-! ## A253457.P8936099112776087967

`∑[A097308(n)]`
-/

namespace A253457.P8936099112776087967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097308 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253457.P8936099112776087967

namespace A253457

/-- `∑[A097308(n)]` -/
def P8936099112776087967.Spec : Prop :=
  ∀ n, P8936099112776087967.a n = A253457 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8936099112776087967.correct : P8936099112776087967.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253457] [A253457.P8936099112776087967.f1, A253457.P8936099112776087967.a, A253457.P18356821852052065236.a] [A097308, A097308.P16571362007131473664.a]

end A253457

/-! ## A253457.P9885786340911736228

`∑[A090247(n)/2]`
-/

namespace A253457.P9885786340911736228
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090247 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253457.P9885786340911736228

namespace A253457

/-- `∑[A090247(n)/2]` -/
def P9885786340911736228.Spec : Prop :=
  ∀ n, P9885786340911736228.a n = (A253457 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9885786340911736228.correct : P9885786340911736228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253457] [A253457.P9885786340911736228.f1, A253457.P9885786340911736228.a, A253457.P18356821852052065236.a] [A090247, A090247.P9842007902395926973.a]

end A253457

/-! ## A253457.P15895070354441736586

`round(A157461(n+1)/2)`
-/

namespace A253457.P15895070354441736586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A157461 (n + 1) : ℚ) / 2)

end

end A253457.P15895070354441736586

namespace A253457

/-- `round(A157461(n+1)/2)` -/
def P15895070354441736586.Spec : Prop :=
  ∀ n, P15895070354441736586.a n = A253457 (n + 1)

end A253457

/-! ## A253457.P1632174112929421957

`ceil(A041070(2*n)/12)`
-/

namespace A253457.P1632174112929421957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A041070 (2 * n) : ℚ) / 12⌉

end

end A253457.P1632174112929421957

namespace A253457

/-- `ceil(A041070(2*n)/12)` -/
def P1632174112929421957.Spec : Prop :=
  ∀ n, P1632174112929421957.a n = A253457 (n + 1)

end A253457

/-! ## A253457.P14418903788386690402

`∑[round((4*A322708(n)+1)/2)]`
-/

namespace A253457.P14418903788386690402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((4 * A322708 n + 1 : ℚ) / 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253457.P14418903788386690402

namespace A253457

/-- `∑[round((4*A322708(n)+1)/2)]` -/
def P14418903788386690402.Spec : Prop :=
  ∀ n, P14418903788386690402.a n = A253457 (n + 1)

end A253457

/-!
# A253458: Indices of centered heptagonal numbers (A069099) which are also centered hexagonal numbers (A003215).

The programs for A253458, the canonical program `A253458.P8123019171078557188` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253458 has offset 1).

The definition of A253458 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253458.P1897453307214647617

`ogf((1-14x+x^2)/(1-27x+27x^2-x^3))`
-/

namespace A253458.P1897453307214647617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -14, 1] [1, -27, 27, -1] n

end

end A253458.P1897453307214647617

namespace A253458

/-- `ogf((1-14x+x^2)/(1-27x+27x^2-x^3))` -/
def P1897453307214647617.Spec : Prop :=
  ∀ n, P1897453307214647617.a n = A253458 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1897453307214647617.correct : P1897453307214647617.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253458, Nat.add_sub_cancel, A253458.P1897453307214647617.a, A253458.P8123019171078557188.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A253458

/-! ## A253458.P8123019171078557188

`27*a(n-1)-27*a(n-2)+a(n-3)` with `a(0)=1, a(1)=13, a(2)=325`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253458

/-- `27*a(n-1)-27*a(n-2)+a(n-3)` -/
def P8123019171078557188.Spec : Prop :=
  ∀ n, P8123019171078557188.a n = A253458 (n + 1)

theorem P8123019171078557188.correct : P8123019171078557188.Spec := by
  intro n
  simp only [A253458, Nat.add_sub_cancel]

end A253458

/-! ## A253458.P17900830275155505365

`ceil(A153111(n+1)/2)`
-/

namespace A253458.P17900830275155505365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A153111 (n + 1) : ℚ) / 2⌉

end

end A253458.P17900830275155505365

namespace A253458

/-- `ceil(A153111(n+1)/2)` -/
def P17900830275155505365.Spec : Prop :=
  ∀ n, P17900830275155505365.a n = A253458 (n + 1)

end A253458

/-! ## A253458.P942367516457465154

`ceil(A041071(2*n)/2)`
-/

namespace A253458.P942367516457465154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A041071 (2 * n) : ℚ) / 2⌉

end

end A253458.P942367516457465154

namespace A253458

/-- `ceil(A041071(2*n)/2)` -/
def P942367516457465154.Spec : Prop :=
  ∀ n, P942367516457465154.a n = A253458 (n + 1)

end A253458

/-! ## A253458.P1668421863010500708

`(A041311(2*n)+1)/2`
-/

namespace A253458.P1668421863010500708
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041311 (2 * n) + 1 : ℚ) / 2

end

end A253458.P1668421863010500708

namespace A253458

/-- `(A041311(2*n)+1)/2` -/
def P1668421863010500708.Spec : Prop :=
  ∀ n, P1668421863010500708.a n = (A253458 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1668421863010500708.correct : P1668421863010500708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253458] [A253458.P1668421863010500708.a, A253458.P8123019171078557188.a] [A041311, A041311.P2325186195107379565.a]

end A253458

/-! ## A253458.P9827171396074670693

`A097308(n)+1-a(n-1)` with `a(0)=1`
-/

namespace A253458.P9827171396074670693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097308 n + (1 - a (n - 1))

end

end A253458.P9827171396074670693

namespace A253458

/-- `A097308(n)+1-a(n-1)` -/
def P9827171396074670693.Spec : Prop :=
  ∀ n, P9827171396074670693.a n = A253458 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9827171396074670693.correct : P9827171396074670693.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253458] [A253458.P9827171396074670693.a, A253458.P8123019171078557188.a] [A097308, A097308.P16571362007131473664.a]

end A253458

/-!
# A253459: Indices of centered square numbers (A001844) which are also centered heptagonal numbers (A069099).

The programs for A253459, the canonical program `A253459.P12446217733785915186` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253459 has offset 1).

The definition of A253459 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253459.P12446217733785915186

`ogf((1+20x-127x^2-20x^3)/(1-x-254x^2+254x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253459

/-- `ogf((1+20x-127x^2-20x^3)/(1-x-254x^2+254x^3+x^4-x^5))` -/
def P12446217733785915186.Spec : Prop :=
  ∀ n, P12446217733785915186.a n = A253459 (n + 1)

theorem P12446217733785915186.correct : P12446217733785915186.Spec := by
  intro n
  simp only [A253459, Nat.add_sub_cancel]

end A253459

/-! ## A253459.P9983825207524133712

`ceil(A294972(2*n)/2)`
-/

namespace A253459.P9983825207524133712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A294972 (2 * n) : ℚ) / 2⌉

end

end A253459.P9983825207524133712

namespace A253459

/-- `ceil(A294972(2*n)/2)` -/
def P9983825207524133712.Spec : Prop :=
  ∀ n, P9983825207524133712.a n = A253459 (n + 1)

end A253459

/-! ## A253459.P11194342595267059378

`A294972(3*n-n)/2+1/2`
-/

namespace A253459.P11194342595267059378
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A294972 (3 * n - n) : ℚ) / 2 + (1 : ℚ) / 2

end

end A253459.P11194342595267059378

namespace A253459

/-- `A294972(3*n-n)/2+1/2` -/
def P11194342595267059378.Spec : Prop :=
  ∀ n, P11194342595267059378.a n = (A253459 (n + 1) : ℚ)

end A253459

/-!
# A253460: Indices of centered heptagonal numbers (A069099) which are also centered square numbers (A001844).

The programs for A253460, the canonical program `A253460.P16781986845170335512` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253460 has offset 1).

The definition of A253460 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253460.P16781986845170335512

`ogf((1+15x-158x^2+15x^3+x^4)/(1-x-254x^2+254x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253460

/-- `ogf((1+15x-158x^2+15x^3+x^4)/(1-x-254x^2+254x^3+x^4-x^5))` -/
def P16781986845170335512.Spec : Prop :=
  ∀ n, P16781986845170335512.a n = A253460 (n + 1)

theorem P16781986845170335512.correct : P16781986845170335512.Spec := by
  intro n
  simp only [A253460, Nat.add_sub_cancel]

end A253460

/-! ## A253460.P1995004233092408977

`A105040(n+1)+1`
-/

namespace A253460.P1995004233092408977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105040 (n + 1) + 1

end

end A253460.P1995004233092408977

namespace A253460

/-- `A105040(n+1)+1` -/
def P1995004233092408977.Spec : Prop :=
  ∀ n, P1995004233092408977.a n = A253460 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P1995004233092408977.correct : P1995004233092408977.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253460, Nat.add_sub_cancel, A253460.P1995004233092408977.a, A253460.P16781986845170335512.a, A105040, A105040.P10641202004524992493.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 15, -158, 15, 1] [1, -1, -254, 254, 1, -1] [1] [1, -1, -254, 254, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 15, 96, 15] [1, -1, -254, 254, 1, -1] [1] [1, -1, -254, 254, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A253460

/-! ## A253460.P15757601500050461931

`A105051(2+n)+1`
-/

namespace A253460.P15757601500050461931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105051 (2 + n) + 1

end

end A253460.P15757601500050461931

namespace A253460

/-- `A105051(2+n)+1` -/
def P15757601500050461931.Spec : Prop :=
  ∀ n, P15757601500050461931.a n = A253460 (n + 1)

end A253460

/-! ## A253460.P9008857899376102885

`ceil(A294973(2*n)/2)`
-/

namespace A253460.P9008857899376102885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A294973 (2 * n) : ℚ) / 2⌉

end

end A253460.P9008857899376102885

namespace A253460

/-- `ceil(A294973(2*n)/2)` -/
def P9008857899376102885.Spec : Prop :=
  ∀ n, P9008857899376102885.a n = A253460 (n + 1)

end A253460

/-!
# A253461: Number of (n+1) X (n+1) 0..2 arrays with every 2 X 2 subblock diagonal maximum minus antidiagonal minimum unequal to its neighbors horizontally, vertically, diagonally and antidiagonally.

The programs for A253461, there is no canonical definition to state claims against.
-/

/-! ## A253461.P5994906643836557310

`A253468((n+1)²+n²)`
-/

namespace A253461.P5994906643836557310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253468 ((n + 1) ^ 2 + n ^ 2)

end

end A253461.P5994906643836557310

/-!
# A253462: Number of (n+1) X (1+1) 0..2 arrays with every 2 X 2 subblock diagonal maximum minus antidiagonal minimum unequal to its neighbors horizontally, vertically, diagonally and antidiagonally.

The programs for A253462, the canonical program `A253462.P11887850087971755410` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253462 has offset 1).

The definition of A253462 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A253462.P11887850087971755410

`ogf((81+378x+373x^2-82x^3-313x^4-916x^5-709x^6-156x^7)/(1-2x-27x^2-30x^3+7x^4+8x^5+75x^6+48x^7+16x^8))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253462

/-- `ogf((81+378x+373x^2-82x^3-313x^4-916x^5-709x^6-156x^7)/(1-2x-27x^2-30x^3+7x^4+8x^5+75x^6+48x^7+16x^8))` -/
def P11887850087971755410.Spec : Prop :=
  ∀ n, P11887850087971755410.a n = A253462 (n + 1)

theorem P11887850087971755410.correct : P11887850087971755410.Spec := by
  intro n
  simp only [A253462, Nat.add_sub_cancel]

end A253462

/-! ## A253462.P4476212290628848391

`A253468(1+∑[n])`
-/

namespace A253462.P4476212290628848391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253468 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A253462.P4476212290628848391

namespace A253462

/-- `A253468(1+∑[n])` -/
def P4476212290628848391.Spec : Prop :=
  ∀ n, P4476212290628848391.a n = A253462 (n + 1)

end A253462

/-! ## A253462.P5781836091265084199

`record[A253468(1+n)]`
-/

namespace A253462.P5781836091265084199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253468 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253462.P5781836091265084199

namespace A253462

/-- `record[A253468(1+n)]` -/
def P5781836091265084199.Spec : Prop :=
  ∀ n, P5781836091265084199.a n = A253462 (n + 1)

end A253462

/-!
# A253463: Number of (n+1) X (2+1) 0..2 arrays with every 2 X 2 subblock diagonal maximum minus antidiagonal minimum unequal to its neighbors horizontally, vertically, diagonally and antidiagonally.

The programs for A253463, there is no canonical definition to state claims against.
-/

/-! ## A253463.P11139942955848721217

`A253468(∑[n+1]+2)`
-/

namespace A253463.P11139942955848721217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253468 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A253463.P11139942955848721217

/-! ## A253463.P2517639750700263348

`record[A253468(A133263(A008611(n)))]`
-/

namespace A253463.P2517639750700263348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253468 (A133263 (A008611 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253463.P2517639750700263348

/-!
# A253464: Number of (n+1) X (3+1) 0..2 arrays with every 2 X 2 subblock diagonal maximum minus antidiagonal minimum unequal to its neighbors horizontally, vertically, diagonally and antidiagonally.

The programs for A253464, there is no canonical definition to state claims against.
-/

/-! ## A253464.P8510679296132507489

`A253468(A167614(n+1))`
-/

namespace A253464.P8510679296132507489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253468 (A167614 (n + 1)).toNat

end

end A253464.P8510679296132507489

/-! ## A253464.P4613599606893029842

`A253468(∑[n+3]+1)`
-/

namespace A253464.P4613599606893029842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253468 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A253464.P4613599606893029842

/-!
# A253465: Number of (n+1) X (4+1) 0..2 arrays with every 2 X 2 subblock diagonal maximum minus antidiagonal minimum unequal to its neighbors horizontally, vertically, diagonally and antidiagonally.

The programs for A253465, there is no canonical definition to state claims against.
-/

/-! ## A253465.P4075904657385388847

`A253468(∑[n+3]+7)`
-/

namespace A253465.P4075904657385388847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253468 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A253465.P4075904657385388847

/-!
# A253466: Number of (n+1) X (5+1) 0..2 arrays with every 2 X 2 subblock diagonal maximum minus antidiagonal minimum unequal to its neighbors horizontally, vertically, diagonally and antidiagonally.

The programs for A253466, there is no canonical definition to state claims against.
-/

/-! ## A253466.P6530890277344778201

`A253468(A167499(n+3))`
-/

namespace A253466.P6530890277344778201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253468 (A167499 (n + 3)).toNat

end

end A253466.P6530890277344778201

/-! ## A253466.P1637920063902134535

`A253468(Δ[A264443(n)])`
-/

namespace A253466.P1637920063902134535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253468 (f1 (n + 1) - f1 n).toNat

end

end A253466.P1637920063902134535

/-!
# A253467: Number of (n+1) X (6+1) 0..2 arrays with every 2 X 2 subblock diagonal maximum minus antidiagonal minimum unequal to its neighbors horizontally, vertically, diagonally and antidiagonally.

The programs for A253467, there is no canonical definition to state claims against.
-/

/-! ## A253467.P14843194982857297602

`A253468(eq[7, A131818(n+1)])`
-/

namespace A253467.P14843194982857297602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253468 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A253467.P14843194982857297602

/-! ## A253467.P4910508618406123061

`A253468(A374007(n+1))`
-/

namespace A253467.P4910508618406123061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253468 (A374007 (n + 1)).toNat

end

end A253467.P4910508618406123061

/-!
# A253469: Number of (n+1) X (7+1) 0..2 arrays with every 2 X 2 subblock diagonal maximum minus antidiagonal minimum unequal to its neighbors horizontally, vertically, diagonally and antidiagonally.

The programs for A253469, there is no canonical definition to state claims against.
-/

/-! ## A253469.P9908900716775214940

`A253468(eq[8, A131818(n+1)])`
-/

namespace A253469.P9908900716775214940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253468 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A253469.P9908900716775214940

/-! ## A253469.P10632379162256118594

`A253468(A374008(n+1))`
-/

namespace A253469.P10632379162256118594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253468 (A374008 (n + 1)).toNat

end

end A253469.P10632379162256118594

/-!
# A253470: Indices of centered triangular numbers (A005448) which are also centered pentagonal numbers (A005891).

The programs for A253470, the canonical program `A253470.P11777615646132955038` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253470 has offset 1).

The definition of A253470 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253470.P12591674132068972163

`ogf((1-4x)/(1-9x+9x^2-x^3))`
-/

namespace A253470.P12591674132068972163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4] [1, -9, 9, -1] n

end

end A253470.P12591674132068972163

namespace A253470

/-- `ogf((1-4x)/(1-9x+9x^2-x^3))` -/
def P12591674132068972163.Spec : Prop :=
  ∀ n, P12591674132068972163.a n = A253470 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12591674132068972163.correct : P12591674132068972163.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253470, Nat.add_sub_cancel, A253470.P12591674132068972163.a, A253470.P11777615646132955038.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A253470

/-! ## A253470.P11777615646132955038

`9*a(n-1)-9*a(n-2)+a(n-3)` with `a(0)=1, a(1)=5, a(2)=36`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253470

/-- `9*a(n-1)-9*a(n-2)+a(n-3)` -/
def P11777615646132955038.Spec : Prop :=
  ∀ n, P11777615646132955038.a n = A253470 (n + 1)

theorem P11777615646132955038.correct : P11777615646132955038.Spec := by
  intro n
  simp only [A253470, Nat.add_sub_cancel]

end A253470

/-! ## A253470.P9063065040895729962

`∑[ogf((1-4x)/(1-8x+x^2))]`
-/

namespace A253470.P9063065040895729962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4] [1, -8, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253470.P9063065040895729962

namespace A253470

/-- `∑[ogf((1-4x)/(1-8x+x^2))]` -/
def P9063065040895729962.Spec : Prop :=
  ∀ n, P9063065040895729962.a n = A253470 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9063065040895729962.correct : P9063065040895729962.Spec := by
  sequence_tactic Tactics.keepers_merged [A253470] [A253470.P9063065040895729962.f1, A253470.P9063065040895729962.a, A253470.P11777615646132955038.a] []

end A253470

/-! ## A253470.P16200986483249567956

`∑[8*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=4`
-/

namespace A253470.P16200986483249567956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  8 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253470.P16200986483249567956

namespace A253470

/-- `∑[8*a(n-1)-a(n-2)]` -/
def P16200986483249567956.Spec : Prop :=
  ∀ n, P16200986483249567956.a n = A253470 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16200986483249567956.correct : P16200986483249567956.Spec := by
  sequence_tactic Tactics.keepers_merged [A253470] [A253470.P16200986483249567956.f1, A253470.P16200986483249567956.a, A253470.P11777615646132955038.a] []

end A253470

/-! ## A253470.P11381069484191458856

`8*a(n-1)-(a(n-2)+3)` with `a(0)=1, a(1)=5`
-/

namespace A253470.P11381069484191458856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  8 * a (n - 1) - (a (n - 2) + 3)

end

end A253470.P11381069484191458856

namespace A253470

/-- `8*a(n-1)-(a(n-2)+3)` -/
def P11381069484191458856.Spec : Prop :=
  ∀ n, P11381069484191458856.a n = A253470 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11381069484191458856.correct : P11381069484191458856.Spec := by
  sequence_tactic Tactics.keepers_merged [A253470] [A253470.P11381069484191458856.a, A253470.P11777615646132955038.a] []

end A253470

/-! ## A253470.P10009136357734318818

`8*a(n-1)-3-a(n-2)` with `a(0)=1, a(1)=5`
-/

namespace A253470.P10009136357734318818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  8 * a (n - 1) - 3 - a (n - 2)

end

end A253470.P10009136357734318818

namespace A253470

/-- `8*a(n-1)-3-a(n-2)` -/
def P10009136357734318818.Spec : Prop :=
  ∀ n, P10009136357734318818.a n = A253470 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10009136357734318818.correct : P10009136357734318818.Spec := by
  sequence_tactic Tactics.keepers_merged [A253470] [A253470.P10009136357734318818.a, A253470.P11777615646132955038.a] []

end A253470

/-! ## A253470.P4260587621798748539

`∑[A001091(n)]`
-/

namespace A253470.P4260587621798748539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001091 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253470.P4260587621798748539

namespace A253470

/-- `∑[A001091(n)]` -/
def P4260587621798748539.Spec : Prop :=
  ∀ n, P4260587621798748539.a n = A253470 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4260587621798748539.correct : P4260587621798748539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253470] [A253470.P4260587621798748539.f1, A253470.P4260587621798748539.a, A253470.P11777615646132955038.a] [A001091, A001091.P16201814864229132762.a]

end A253470

/-! ## A253470.P2310519298724998091

`ceil(A057080(n)/2)`
-/

namespace A253470.P2310519298724998091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A057080 n : ℚ) / 2⌉

end

end A253470.P2310519298724998091

namespace A253470

/-- `ceil(A057080(n)/2)` -/
def P2310519298724998091.Spec : Prop :=
  ∀ n, P2310519298724998091.a n = A253470 (n + 1)

end A253470

/-! ## A253470.P17802778745623555138

`∑[A080871(2*n)]`
-/

namespace A253470.P17802778745623555138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080871 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253470.P17802778745623555138

namespace A253470

/-- `∑[A080871(2*n)]` -/
def P17802778745623555138.Spec : Prop :=
  ∀ n, P17802778745623555138.a n = A253470 (n + 1)

end A253470

/-! ## A253470.P12086386858126763267

`∑[A086903(n)/2]`
-/

namespace A253470.P12086386858126763267
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086903 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253470.P12086386858126763267

namespace A253470

/-- `∑[A086903(n)/2]` -/
def P12086386858126763267.Spec : Prop :=
  ∀ n, P12086386858126763267.a n = (A253470 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12086386858126763267.correct : P12086386858126763267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253470] [A253470.P12086386858126763267.f1, A253470.P12086386858126763267.a, A253470.P11777615646132955038.a] [A086903, A086903.P9577980893199714492.a]

end A253470

/-! ## A253470.P5330373389669967502

`A145607(n+1)+1`
-/

namespace A253470.P5330373389669967502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145607 (n + 1) + 1

end

end A253470.P5330373389669967502

namespace A253470

/-- `A145607(n+1)+1` -/
def P5330373389669967502.Spec : Prop :=
  ∀ n, P5330373389669967502.a n = A253470 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5330373389669967502.correct : P5330373389669967502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253470] [A253470.P5330373389669967502.a, A253470.P11777615646132955038.a] [A145607, A145607.P56969428198288111.a]

end A253470

/-! ## A253470.P9031229206072859017

`record[ceil(A177187(n+1)/2)]`
-/

namespace A253470.P9031229206072859017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A177187 (n + 1) : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253470.P9031229206072859017

namespace A253470

/-- `record[ceil(A177187(n+1)/2)]` -/
def P9031229206072859017.Spec : Prop :=
  ∀ n, P9031229206072859017.a n = A253470 (n + 1)

end A253470

/-! ## A253470.P9945241454246761163

`ceil(A177187(2*n+1)/2)`
-/

namespace A253470.P9945241454246761163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A177187 (2 * n + 1) : ℚ) / 2⌉

end

end A253470.P9945241454246761163

namespace A253470

/-- `ceil(A177187(2*n+1)/2)` -/
def P9945241454246761163.Spec : Prop :=
  ∀ n, P9945241454246761163.a n = A253470 (n + 1)

end A253470

/-! ## A253470.P1382427360327881875

`ceil(A322780(2*n+1)/2)`
-/

namespace A253470.P1382427360327881875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A322780 (2 * n + 1) : ℚ) / 2⌉

end

end A253470.P1382427360327881875

namespace A253470

/-- `ceil(A322780(2*n+1)/2)` -/
def P1382427360327881875.Spec : Prop :=
  ∀ n, P1382427360327881875.a n = A253470 (n + 1)

end A253470

/-! ## A253470.P14422078020180165034

`A080871(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A253470.P14422078020180165034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A080871 (n + n) + a (n - 1)

end

end A253470.P14422078020180165034

namespace A253470

/-- `A080871(n+n)+a(n-1)` -/
def P14422078020180165034.Spec : Prop :=
  ∀ n, P14422078020180165034.a n = A253470 (n + 1)

end A253470

/-! ## A253470.P352266995978499366

`A182432(n)+A001090(n)`
-/

namespace A253470.P352266995978499366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182432 n + A001090 n

end

end A253470.P352266995978499366

namespace A253470

/-- `A182432(n)+A001090(n)` -/
def P352266995978499366.Spec : Prop :=
  ∀ n, P352266995978499366.a n = A253470 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P352266995978499366.correct : P352266995978499366.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253470] [A253470.P352266995978499366.a, A253470.P11777615646132955038.a] [A001090, A001090.P18442934862726773041.a, A182432, A182432.P3115205228624983578.a]

end A253470

/-! ## A253470.P16297687099393804549

`∑[A144479(n)+A001090(n)]`
-/

namespace A253470.P16297687099393804549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144479 n + A001090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253470.P16297687099393804549

namespace A253470

/-- `∑[A144479(n)+A001090(n)]` -/
def P16297687099393804549.Spec : Prop :=
  ∀ n, P16297687099393804549.a n = A253470 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16297687099393804549.correct : P16297687099393804549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253470] [A253470.P16297687099393804549.f1, A253470.P16297687099393804549.a, A253470.P11777615646132955038.a] [A001090, A001090.P18442934862726773041.a, A144479, A144479.P3142805812909204977.a]

end A253470

/-! ## A253470.P5638266767489045494

`A001090(n)+A145608(n)+1`
-/

namespace A253470.P5638266767489045494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001090 n + (A145608 n + 1)

end

end A253470.P5638266767489045494

namespace A253470

/-- `A001090(n)+A145608(n)+1` -/
def P5638266767489045494.Spec : Prop :=
  ∀ n, P5638266767489045494.a n = A253470 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5638266767489045494.correct : P5638266767489045494.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253470] [A253470.P5638266767489045494.a, A253470.P11777615646132955038.a] [A001090, A001090.P18442934862726773041.a, A145608, A145608.P15793203225573079035.a]

end A253470

/-! ## A253470.P3986425815299785744

`∑[2*A077246(n)-A077244(n)]`
-/

namespace A253470.P3986425815299785744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A077246 n - A077244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253470.P3986425815299785744

namespace A253470

/-- `∑[2*A077246(n)-A077244(n)]` -/
def P3986425815299785744.Spec : Prop :=
  ∀ n, P3986425815299785744.a n = A253470 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3986425815299785744.correct : P3986425815299785744.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253470] [A253470.P3986425815299785744.f1, A253470.P3986425815299785744.a, A253470.P11777615646132955038.a] [A077244, A077244.P7143022164104243357.a, A077246, A077246.P3618304788169520106.a]

end A253470

/-! ## A253470.P6422337682882973309

`∑[A341927(n)-2*A001090(n)]`
-/

namespace A253470.P6422337682882973309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341927 n - 2 * A001090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253470.P6422337682882973309

namespace A253470

/-- `∑[A341927(n)-2*A001090(n)]` -/
def P6422337682882973309.Spec : Prop :=
  ∀ n, P6422337682882973309.a n = A253470 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6422337682882973309.correct : P6422337682882973309.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253470] [A253470.P6422337682882973309.f1, A253470.P6422337682882973309.a, A253470.P11777615646132955038.a] [A001090, A001090.P18442934862726773041.a, A341927, A341927.P4772011857449521180.a]

end A253470

/-!
# A253472: Square Pairs: Numbers n such that 1, 2, ..., 2n can be partitioned into n pairs, where each pair adds up to a perfect square.

The programs for A253472, the canonical program `A253472.P9062169102128409263` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253472 has offset 1).

The definition of A253472 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253472.P9062169102128409263

`ogf((4-x-2x^2+2x^4-2x^5)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253472

/-- `ogf((4-x-2x^2+2x^4-2x^5)/(1-2x+x^2))` -/
def P9062169102128409263.Spec : Prop :=
  ∀ n, P9062169102128409263.a n = A253472 (n + 1)

theorem P9062169102128409263.correct : P9062169102128409263.Spec := by
  intro n
  simp only [A253472, Nat.add_sub_cancel]

end A253472

/-!
# A253473: a(n) = phi(c(n)) - tau(phi(c(n))), where c(n) is the n-th composite number.

The programs for A253473, the canonical program `A253473.P17226977604656821504` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253473 has offset 1).

The definition of A253473 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253473.P7271976026304042529

`A000010(A002808(n+1))-A000005(A000010(A002808(n+1)))`
-/

namespace A253473.P7271976026304042529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A002808 (n + 1)).toNat - A000005 (A000010 (A002808 (n + 1)).toNat).toNat

end

end A253473.P7271976026304042529

namespace A253473

/-- `A000010(A002808(n+1))-A000005(A000010(A002808(n+1)))` -/
def P7271976026304042529.Spec : Prop :=
  ∀ n, P7271976026304042529.a n = A253473 (n + 1)

end A253473

/-! ## A253473.P17226977604656821504

`A049820(A073256(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A253473

/-- `A049820(A073256(n+1))` -/
def P17226977604656821504.Spec : Prop :=
  ∀ n, P17226977604656821504.a n = A253473 (n + 1)

theorem P17226977604656821504.correct : P17226977604656821504.Spec := by
  intro n
  simp only [A253473, Nat.add_sub_cancel]

end A253473

/-! ## A253473.P7401920235853419927

`∑{d}[A000010(A002808(n+1)), A000010(#)-1]`
-/

namespace A253473.P7401920235853419927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A002808 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (A000010 d - 1)

end

end A253473.P7401920235853419927

namespace A253473

/-- `∑{d}[A000010(A002808(n+1)), A000010(#)-1]` -/
def P7401920235853419927.Spec : Prop :=
  ∀ n, P7401920235853419927.a n = A253473 (n + 1)

end A253473

/-! ## A253473.P10474563873086147209

`∑{d}[A000010(A018252(n+2)), A000010(#)-1]`
-/

namespace A253473.P10474563873086147209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A018252 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (A000010 d - 1)

end

end A253473.P10474563873086147209

namespace A253473

/-- `∑{d}[A000010(A018252(n+2)), A000010(#)-1]` -/
def P10474563873086147209.Spec : Prop :=
  ∀ n, P10474563873086147209.a n = A253473 (n + 1)

end A253473

/-!
# A253474: Numbers n such that the difference between n^2 and largest prime less than n^2 is not prime.

The programs for A253474, there is no canonical definition to state claims against.
-/

/-! ## A253474.P1253756294072273879

`A106563(n+1)+A000007(A001787(n))`
-/

namespace A253474.P1253756294072273879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106563 (n + 1) + A000007 (A001787 n).toNat

end

end A253474.P1253756294072273879

/-! ## A253474.P13240411879759221452

`A106563(n+1)+A047999(A033486(n))`
-/

namespace A253474.P13240411879759221452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106563 (n + 1) + A047999 (A033486 n).toNat

end

end A253474.P13240411879759221452

/-! ## A253474.P17843364671629607905

`A240467(A001654(n))+A106563(n+1)`
-/

namespace A253474.P17843364671629607905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240467 (A001654 n).toNat + A106563 (n + 1)

end

end A253474.P17843364671629607905

/-! ## A253474.P14291269679628652383

`A382799(A000217(n))+A106563(n+1)`
-/

namespace A253474.P14291269679628652383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382799 (A000217 n).toNat + A106563 (n + 1)

end

end A253474.P14291269679628652383

/-! ## A253474.P5601713404629437997

`A391502(A163129(n))+A106563(n+1)`
-/

namespace A253474.P5601713404629437997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391502 (A163129 n).toNat + A106563 (n + 1)

end

end A253474.P5601713404629437997

/-!
# A253475: Indices of centered square numbers (A001844) which are also centered hexagonal numbers (A003215).

The programs for A253475, the canonical program `A253475.P14838698873027762290` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253475 has offset 1).

The definition of A253475 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253475.P2855133252612839365

`ogf((1-5x)/(1-11x+11x^2-x^3))`
-/

namespace A253475.P2855133252612839365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5] [1, -11, 11, -1] n

end

end A253475.P2855133252612839365

namespace A253475

/-- `ogf((1-5x)/(1-11x+11x^2-x^3))` -/
def P2855133252612839365.Spec : Prop :=
  ∀ n, P2855133252612839365.a n = A253475 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2855133252612839365.correct : P2855133252612839365.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A253475, Nat.add_sub_cancel, A253475.P2855133252612839365.a, A253475.P14838698873027762290.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A253475

/-! ## A253475.P14838698873027762290

`11*a(n-1)-11*a(n-2)+a(n-3)` with `a(0)=1, a(1)=6, a(2)=55`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253475

/-- `11*a(n-1)-11*a(n-2)+a(n-3)` -/
def P14838698873027762290.Spec : Prop :=
  ∀ n, P14838698873027762290.a n = A253475 (n + 1)

theorem P14838698873027762290.correct : P14838698873027762290.Spec := by
  intro n
  simp only [A253475, Nat.add_sub_cancel]

end A253475

/-! ## A253475.P6590223995099748087

`∑[ogf((1-5x)/(1-10x+x^2))]`
-/

namespace A253475.P6590223995099748087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5] [1, -10, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253475.P6590223995099748087

namespace A253475

/-- `∑[ogf((1-5x)/(1-10x+x^2))]` -/
def P6590223995099748087.Spec : Prop :=
  ∀ n, P6590223995099748087.a n = A253475 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6590223995099748087.correct : P6590223995099748087.Spec := by
  sequence_tactic Tactics.keepers_merged [A253475] [A253475.P6590223995099748087.f1, A253475.P6590223995099748087.a, A253475.P14838698873027762290.a] []

end A253475

/-! ## A253475.P18307990411617506063

`∑[10*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=5`
-/

namespace A253475.P18307990411617506063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  10 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253475.P18307990411617506063

namespace A253475

/-- `∑[10*a(n-1)-a(n-2)]` -/
def P18307990411617506063.Spec : Prop :=
  ∀ n, P18307990411617506063.a n = A253475 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P18307990411617506063.correct : P18307990411617506063.Spec := by
  sequence_tactic Tactics.keepers_merged [A253475] [A253475.P18307990411617506063.f1, A253475.P18307990411617506063.a, A253475.P14838698873027762290.a] []

end A253475

/-! ## A253475.P12325561844027205778

`10*a(n-1)-a(n-2)-4` with `a(0)=1, a(1)=6`
-/

namespace A253475.P12325561844027205778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  10 * a (n - 1) - a (n - 2) - 4

end

end A253475.P12325561844027205778

namespace A253475

/-- `10*a(n-1)-a(n-2)-4` -/
def P12325561844027205778.Spec : Prop :=
  ∀ n, P12325561844027205778.a n = A253475 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12325561844027205778.correct : P12325561844027205778.Spec := by
  sequence_tactic Tactics.keepers_merged [A253475] [A253475.P12325561844027205778.a, A253475.P14838698873027762290.a] []

end A253475

/-! ## A253475.P1144567490743592683

`∑[A001079(n)]`
-/

namespace A253475.P1144567490743592683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253475.P1144567490743592683

namespace A253475

/-- `∑[A001079(n)]` -/
def P1144567490743592683.Spec : Prop :=
  ∀ n, P1144567490743592683.a n = A253475 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1144567490743592683.correct : P1144567490743592683.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253475] [A253475.P1144567490743592683.f1, A253475.P1144567490743592683.a, A253475.P14838698873027762290.a] [A001079, A001079.P5709941662240548588.a]

end A253475

/-! ## A253475.P1544020128365852192

`A087125(n)+1`
-/

namespace A253475.P1544020128365852192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087125 n + 1

end

end A253475.P1544020128365852192

namespace A253475

/-- `A087125(n)+1` -/
def P1544020128365852192.Spec : Prop :=
  ∀ n, P1544020128365852192.a n = A253475 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1544020128365852192.correct : P1544020128365852192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253475] [A253475.P1544020128365852192.a, A253475.P14838698873027762290.a] [A087125, A087125.P11782252485001232573.a]

end A253475

/-! ## A253475.P5230028977316726127

`∑[abs(A146311(n))]`
-/

namespace A253475.P5230028977316726127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A146311 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253475.P5230028977316726127

namespace A253475

/-- `∑[abs(A146311(n))]` -/
def P5230028977316726127.Spec : Prop :=
  ∀ n, P5230028977316726127.a n = A253475 (n + 1)

end A253475

/-! ## A253475.P12839854677326667727

`ceil(A054320(n)/2)`
-/

namespace A253475.P12839854677326667727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A054320 n : ℚ) / 2⌉

end

end A253475.P12839854677326667727

namespace A253475

/-- `ceil(A054320(n)/2)` -/
def P12839854677326667727.Spec : Prop :=
  ∀ n, P12839854677326667727.a n = A253475 (n + 1)

end A253475

/-! ## A253475.P12346027502386305872

`∑[A080872(2*n)]`
-/

namespace A253475.P12346027502386305872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080872 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253475.P12346027502386305872

namespace A253475

/-- `∑[A080872(2*n)]` -/
def P12346027502386305872.Spec : Prop :=
  ∀ n, P12346027502386305872.a n = A253475 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12346027502386305872.correct : P12346027502386305872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253475] [A253475.P12346027502386305872.f1, A253475.P12346027502386305872.a, A253475.P14838698873027762290.a] [A080872, A080872.P4709834132088589509.a]

end A253475

/-! ## A253475.P8502685631058288772

`∑[A087799(n)/2]`
-/

namespace A253475.P8502685631058288772
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087799 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253475.P8502685631058288772

namespace A253475

/-- `∑[A087799(n)/2]` -/
def P8502685631058288772.Spec : Prop :=
  ∀ n, P8502685631058288772.a n = (A253475 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8502685631058288772.correct : P8502685631058288772.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253475] [A253475.P8502685631058288772.f1, A253475.P8502685631058288772.a, A253475.P14838698873027762290.a] [A087799, A087799.P5309062738963451992.a]

end A253475

/-! ## A253475.P16842977701688635971

`A157084(n)/2+1`
-/

namespace A253475.P16842977701688635971
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157084 n : ℚ) / 2 + 1

end

end A253475.P16842977701688635971

namespace A253475

/-- `A157084(n)/2+1` -/
def P16842977701688635971.Spec : Prop :=
  ∀ n, P16842977701688635971.a n = (A253475 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16842977701688635971.correct : P16842977701688635971.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253475] [A253475.P16842977701688635971.a, A253475.P14838698873027762290.a] [A157084, A157084.P1974733518547052363.a]

end A253475

/-! ## A253475.P11458430295464285115

`(A350965(n)+2)/4`
-/

namespace A253475.P11458430295464285115
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350965 n + 2 : ℚ) / 4

end

end A253475.P11458430295464285115

namespace A253475

/-- `(A350965(n)+2)/4` -/
def P11458430295464285115.Spec : Prop :=
  ∀ n, P11458430295464285115.a n = (A253475 (n + 1) : ℚ)

end A253475

/-! ## A253475.P233379480394064424

`ceil(A259594(2*n)/2)`
-/

namespace A253475.P233379480394064424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A259594 (2 * n) : ℚ) / 2⌉

end

end A253475.P233379480394064424

namespace A253475

/-- `ceil(A259594(2*n)/2)` -/
def P233379480394064424.Spec : Prop :=
  ∀ n, P233379480394064424.a n = A253475 (n + 1)

end A253475

/-! ## A253475.P13926376517051915783

`∑[2*A132596(n)+1]`
-/

namespace A253475.P13926376517051915783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A132596 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253475.P13926376517051915783

namespace A253475

/-- `∑[2*A132596(n)+1]` -/
def P13926376517051915783.Spec : Prop :=
  ∀ n, P13926376517051915783.a n = A253475 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13926376517051915783.correct : P13926376517051915783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253475] [A253475.P13926376517051915783.f1, A253475.P13926376517051915783.a, A253475.P14838698873027762290.a] [A132596, A132596.P16382786537045356623.a]

end A253475

/-! ## A253475.P12855582260484004024

`(Δ[A098297(n)]+1)/2`
-/

namespace A253475.P12855582260484004024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098297 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n + 1 : ℚ) / 2

end

end A253475.P12855582260484004024

namespace A253475

/-- `(Δ[A098297(n)]+1)/2` -/
def P12855582260484004024.Spec : Prop :=
  ∀ n, P12855582260484004024.a n = (A253475 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12855582260484004024.correct : P12855582260484004024.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253475] [A253475.P12855582260484004024.f1, A253475.P12855582260484004024.a, A253475.P14838698873027762290.a] [A098297, A098297.P14684059027801318015.a]

end A253475

/-! ## A253475.P759219536495311060

`(A142238(2*n)+1)/2`
-/

namespace A253475.P759219536495311060
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A142238 (2 * n) + 1 : ℚ) / 2

end

end A253475.P759219536495311060

namespace A253475

/-- `(A142238(2*n)+1)/2` -/
def P759219536495311060.Spec : Prop :=
  ∀ n, P759219536495311060.a n = (A253475 (n + 1) : ℚ)

end A253475

/-! ## A253475.P16907152958891573914

`∑[2*A171640(n+1)-1]`
-/

namespace A253475.P16907152958891573914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A171640 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253475.P16907152958891573914

namespace A253475

/-- `∑[2*A171640(n+1)-1]` -/
def P16907152958891573914.Spec : Prop :=
  ∀ n, P16907152958891573914.a n = A253475 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16907152958891573914.correct : P16907152958891573914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253475] [A253475.P16907152958891573914.f1, A253475.P16907152958891573914.a, A253475.P14838698873027762290.a] [A171640, A171640.P4488203020588999958.a]

end A253475

/-! ## A253475.P12071084486249814644

`∑[A204518(2*n+n+2)]`
-/

namespace A253475.P12071084486249814644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204518 (2 * n + (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253475.P12071084486249814644

namespace A253475

/-- `∑[A204518(2*n+n+2)]` -/
def P12071084486249814644.Spec : Prop :=
  ∀ n, P12071084486249814644.a n = A253475 (n + 1)

end A253475

/-! ## A253475.P14378627616276005127

`(A085376(2*n+1)+1)/2`
-/

namespace A253475.P14378627616276005127
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085376 (2 * n + 1) + 1 : ℚ) / 2

end

end A253475.P14378627616276005127

namespace A253475

/-- `(A085376(2*n+1)+1)/2` -/
def P14378627616276005127.Spec : Prop :=
  ∀ n, P14378627616276005127.a n = (A253475 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14378627616276005127.correct : P14378627616276005127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A253475] [A253475.P14378627616276005127.a, A253475.P14838698873027762290.a] [A085376, A085376.P7463115759885819397.a]

end A253475

/-!
# A253476: Indices of centered triangular numbers (A005448) which are also centered heptagonal numbers (A069099).

The programs for A253476, the canonical program `A253476.P9780938354483797569` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253476 has offset 1).

The definition of A253476 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253476.P9780938354483797569

`ogf((1+14x-55x^2-14x^3)/(1-x-110x^2+110x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253476

/-- `ogf((1+14x-55x^2-14x^3)/(1-x-110x^2+110x^3+x^4-x^5))` -/
def P9780938354483797569.Spec : Prop :=
  ∀ n, P9780938354483797569.a n = A253476 (n + 1)

theorem P9780938354483797569.correct : P9780938354483797569.Spec := by
  intro n
  simp only [A253476, Nat.add_sub_cancel]

end A253476

/-! ## A253476.P11813792307236521786

`ceil(A030221(ceil(3/2*n))/2)`
-/

namespace A253476.P11813792307236521786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A030221 ⌈(3 : ℚ) / 2 * (n : ℚ)⌉.toNat : ℚ) / 2⌉

end

end A253476.P11813792307236521786

namespace A253476

/-- `ceil(A030221(ceil(3/2*n))/2)` -/
def P11813792307236521786.Spec : Prop :=
  ∀ n, P11813792307236521786.a n = A253476 (n + 1)

end A253476

/-! ## A253476.P4301822697193054037

`∑[∪[A145693(n+1), A114049(n)]]`
-/

namespace A253476.P4301822697193054037
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145693 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114049 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253476.P4301822697193054037

namespace A253476

/-- `∑[∪[A145693(n+1), A114049(n)]]` -/
def P4301822697193054037.Spec : Prop :=
  ∀ n, (P4301822697193054037.a n : ℤ) = A253476 (n + 1)

end A253476

/-! ## A253476.P12983955101039199898

`∑[∪[A041350(4*n+1), A114049(n)]]`
-/

namespace A253476.P12983955101039199898
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041350 (4 * n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114049 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253476.P12983955101039199898

namespace A253476

/-- `∑[∪[A041350(4*n+1), A114049(n)]]` -/
def P12983955101039199898.Spec : Prop :=
  ∀ n, (P12983955101039199898.a n : ℤ) = A253476 (n + 1)

end A253476

/-! ## A253476.P10749551555326146555

`∑[∪[14*A144930(n+1), A114049(n)]]`
-/

namespace A253476.P10749551555326146555
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  14 * A144930 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114049 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253476.P10749551555326146555

namespace A253476

/-- `∑[∪[14*A144930(n+1), A114049(n)]]` -/
def P10749551555326146555.Spec : Prop :=
  ∀ n, (P10749551555326146555.a n : ℤ) = A253476 (n + 1)

end A253476

/-! ## A253476.P9197799291563705027

`(1+A030221(A004526(3*n+1)))/2`
-/

namespace A253476.P9197799291563705027
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + A030221 (A004526 (3 * n + 1)).toNat : ℚ) / 2

end

end A253476.P9197799291563705027

namespace A253476

/-- `(1+A030221(A004526(3*n+1)))/2` -/
def P9197799291563705027.Spec : Prop :=
  ∀ n, P9197799291563705027.a n = (A253476 (n + 1) : ℚ)

end A253476

/-! ## A253476.P10333889475553007011

`∑[A041350(2*n+1)-A041350(2*n)]`
-/

namespace A253476.P10333889475553007011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041350 (2 * n + 1) - A041350 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253476.P10333889475553007011

namespace A253476

/-- `∑[A041350(2*n+1)-A041350(2*n)]` -/
def P10333889475553007011.Spec : Prop :=
  ∀ n, P10333889475553007011.a n = A253476 (n + 1)

end A253476

/-!
# A253477: Indices of centered heptagonal numbers (A069099) which are also centered triangular numbers (A005448).

The programs for A253477, the canonical program `A253477.P9506439919860883505` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253477 has offset 1).

The definition of A253477 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253477.P9506439919860883505

`ogf((1+9x-74x^2+9x^3+x^4)/(1-x-110x^2+110x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A253477

/-- `ogf((1+9x-74x^2+9x^3+x^4)/(1-x-110x^2+110x^3+x^4-x^5))` -/
def P9506439919860883505.Spec : Prop :=
  ∀ n, P9506439919860883505.a n = A253477 (n + 1)

theorem P9506439919860883505.correct : P9506439919860883505.Spec := by
  intro n
  simp only [A253477, Nat.add_sub_cancel]

end A253477

/-! ## A253477.P12793692161157006891

`ceil(A136210(A007310(n+1))/2)`
-/

namespace A253477.P12793692161157006891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A136210 (A007310 (n + 1)).toNat : ℚ) / 2⌉

end

end A253477.P12793692161157006891

namespace A253477

/-- `ceil(A136210(A007310(n+1))/2)` -/
def P12793692161157006891.Spec : Prop :=
  ∀ n, P12793692161157006891.a n = A253477 (n + 1)

end A253477

/-!
# A253478: Number of (n+1)X(2+1) 0..2 arrays with every 2X2 subblock ne-sw antidiagonal difference unequal to its neighbors horizontally and nw+se diagonal sum unequal to its neighbors vertically.

The programs for A253478, there is no canonical definition to state claims against.
-/

/-! ## A253478.P1955442746680880890

`A253482(∑[n+2])`
-/

namespace A253478.P1955442746680880890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253482 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A253478.P1955442746680880890

/-! ## A253478.P14839598513343892809

`record[A253482(A165157(n)+2)]`
-/

namespace A253478.P14839598513343892809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253482 (A165157 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253478.P14839598513343892809

/-! ## A253478.P16317170301900916815

`record[A253482(lt[A013612(n+1), n])]`
-/

namespace A253478.P16317170301900916815
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013612 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253482 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253478.P16317170301900916815

/-!
# A253479: Number of (n+1)X(3+1) 0..2 arrays with every 2X2 subblock ne-sw antidiagonal difference unequal to its neighbors horizontally and nw+se diagonal sum unequal to its neighbors vertically.

The programs for A253479, there is no canonical definition to state claims against.
-/

/-! ## A253479.P16597052691352295105

`A253482(∑[n+3]+1)`
-/

namespace A253479.P16597052691352295105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253482 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A253479.P16597052691352295105

/-! ## A253479.P1378930532988181298

`record[A253482(lt[A013609(n+2), n])]`
-/

namespace A253479.P1378930532988181298
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013609 (n + 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253482 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253479.P1378930532988181298

/-!
# A253480: Number of (n+1)X(4+1) 0..2 arrays with every 2X2 subblock ne-sw antidiagonal difference unequal to its neighbors horizontally and nw+se diagonal sum unequal to its neighbors vertically.

The programs for A253480, there is no canonical definition to state claims against.
-/

/-! ## A253480.P11326951685189986719

`A253482(∑[n+4]+3)`
-/

namespace A253480.P11326951685189986719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253482 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A253480.P11326951685189986719

/-!
# A253481: Number of (n+1)X(5+1) 0..2 arrays with every 2X2 subblock ne-sw antidiagonal difference unequal to its neighbors horizontally and nw+se diagonal sum unequal to its neighbors vertically.

The programs for A253481, there is no canonical definition to state claims against.
-/

/-! ## A253481.P2898949177216448901

`A253482(Δ[A264443(n)])`
-/

namespace A253481.P2898949177216448901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253482 (f1 (n + 1) - f1 n).toNat

end

end A253481.P2898949177216448901

/-!
# A253483: Number of (2+1)X(n+1) 0..2 arrays with every 2X2 subblock ne-sw antidiagonal difference unequal to its neighbors horizontally and nw+se diagonal sum unequal to its neighbors vertically.

The programs for A253483, there is no canonical definition to state claims against.
-/

/-! ## A253483.P17295638491711834784

`A253482(∑[n+1]+2)`
-/

namespace A253483.P17295638491711834784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253482 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A253483.P17295638491711834784

/-! ## A253483.P9897345455124032732

`record[A010054(n)*A253482(n+2)]`
-/

namespace A253483.P9897345455124032732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A253482 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253483.P9897345455124032732

/-!
# A253484: Number of (3+1)X(n+1) 0..2 arrays with every 2X2 subblock ne-sw antidiagonal difference unequal to its neighbors horizontally and nw+se diagonal sum unequal to its neighbors vertically.

The programs for A253484, there is no canonical definition to state claims against.
-/

/-! ## A253484.P13367238720977098245

`A253482(∑[n+2]+4)`
-/

namespace A253484.P13367238720977098245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253482 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A253484.P13367238720977098245

/-! ## A253484.P16692650199209413290

`record[A110324(n)*A253482(n+4)]`
-/

namespace A253484.P16692650199209413290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110324 n * A253482 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253484.P16692650199209413290

/-!
# A253485: Number of (4+1)X(n+1) 0..2 arrays with every 2X2 subblock ne-sw antidiagonal difference unequal to its neighbors horizontally and nw+se diagonal sum unequal to its neighbors vertically.

The programs for A253485, there is no canonical definition to state claims against.
-/

/-! ## A253485.P6175565213149197124

`A253482(∑[n+3]+7)`
-/

namespace A253485.P6175565213149197124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253482 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A253485.P6175565213149197124

/-!
# A253486: Number of (5+1)X(n+1) 0..2 arrays with every 2X2 subblock ne-sw antidiagonal difference unequal to its neighbors horizontally and nw+se diagonal sum unequal to its neighbors vertically.

The programs for A253486, there is no canonical definition to state claims against.
-/

/-! ## A253486.P2129569495327151896

`A253482(A167499(n+3))`
-/

namespace A253486.P2129569495327151896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253482 (A167499 (n + 3)).toNat

end

end A253486.P2129569495327151896

/-!
# A253487: Number of lattice paths of 2*n+2 steps in the first quadrant from (0,0) to (n,n).

The programs for A253487, the canonical program `A253487.P6679940990735206685` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A253487 has offset 0).

The definition of A253487 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A253487.P6679940990735206685

`2*A110609(n+1)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A253487

/-- `2*A110609(n+1)` -/
def P6679940990735206685.Spec : Prop :=
  ∀ n, P6679940990735206685.a n = A253487 n

theorem P6679940990735206685.correct : P6679940990735206685.Spec := by
  intro n
  simp only [A253487]

end A253487

/-! ## A253487.P12220931538641154476

`(4*n+4)*(2*n+1)*C(2*n, n)/(n+2)`
-/

namespace A253487.P12220931538641154476
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * n + 4) * (2 * n + 1) * Nat.choose (2 * n) n : ℚ) / (n + 2 : ℚ)

end

end A253487.P12220931538641154476

namespace A253487

/-- `(4*n+4)*(2*n+1)*C(2*n, n)/(n+2)` -/
def P12220931538641154476.Spec : Prop :=
  ∀ n, P12220931538641154476.a n = (A253487 n : ℚ)

end A253487

/-! ## A253487.P14500477419773251371

`2*(n+1)*∑{#}[n, C(n+1, #+1)*C(n+1, #)]`
-/

namespace A253487.P14500477419773251371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1) * (∑ k ∈ Finset.range (f1 n + 1), Nat.choose (n + 1) (k + 1) * Nat.choose (n + 1) k)

end

end A253487.P14500477419773251371

namespace A253487

/-- `2*(n+1)*∑{#}[n, C(n+1, #+1)*C(n+1, #)]` -/
def P14500477419773251371.Spec : Prop :=
  ∀ n, (P14500477419773251371.a n : ℤ) = A253487 n

end A253487

/-! ## A253487.P6201770756475348970

`2*(n+5)*(n+1)*a(n-1)/(n*(n+2))+(8*n-4)*a(n-2)/(n+2)` with `a(0)=2, a(1)=16`
-/

namespace A253487.P6201770756475348970
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 16] fun n a =>
  2 * ((n + 5 : ℚ) * ((n + 1 : ℚ) * (a (n - 1) / (n * (n + 2) : ℚ)))) + ((8 * n : ℤ) - 4 : ℚ) * (a (n - 2) / (n + 2 : ℚ))

end

end A253487.P6201770756475348970

namespace A253487

/-- `2*(n+5)*(n+1)*a(n-1)/(n*(n+2))+(8*n-4)*a(n-2)/(n+2)` -/
def P6201770756475348970.Spec : Prop :=
  ∀ n, P6201770756475348970.a n = (A253487 n : ℚ)

end A253487

/-! ## A253487.P12073525953133876604

`∑[2*Δ[A110609(n)]]`
-/

namespace A253487.P12073525953133876604
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110609 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A253487.P12073525953133876604

namespace A253487

/-- `∑[2*Δ[A110609(n)]]` -/
def P12073525953133876604.Spec : Prop :=
  ∀ n, P12073525953133876604.a n = A253487 n

end A253487

/-! ## A253487.P8171344023619027802

`record[Δ[A237884(n+2)]]`
-/

namespace A253487.P8171344023619027802
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237884 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253487.P8171344023619027802

namespace A253487

/-- `record[Δ[A237884(n+2)]]` -/
def P8171344023619027802.Spec : Prop :=
  ∀ n, P8171344023619027802.a n = A253487 n

end A253487

/-! ## A253487.P7589342122637178982

`2*A191522(2*n+3)`
-/

namespace A253487.P7589342122637178982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A191522 (2 * n + 3)

end

end A253487.P7589342122637178982

namespace A253487

/-- `2*A191522(2*n+3)` -/
def P7589342122637178982.Spec : Prop :=
  ∀ n, P7589342122637178982.a n = A253487 n

end A253487

/-! ## A253487.P16746764395622990631

`(n+1)*A162551(n+1)`
-/

namespace A253487.P16746764395622990631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A162551 (n + 1)

end

end A253487.P16746764395622990631

namespace A253487

/-- `(n+1)*A162551(n+1)` -/
def P16746764395622990631.Spec : Prop :=
  ∀ n, P16746764395622990631.a n = A253487 n

/-- Found by the tactic `unfold_references`. -/
theorem P16746764395622990631.correct : P16746764395622990631.Spec := by
  intro n
  simp only [A253487, Nat.add_sub_cancel, A253487.P16746764395622990631.a, A253487.P6679940990735206685.a, A110609, A110609.P15836528026083436779.a, A162551, A162551.P10524967716150044895.a, A000108, A000108.P17551949696095299361.a, A001791, A001791.P9713013280951293137.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A253487

/-! ## A253487.P15786293172461804364

`(n+1)*A026023(Δ[n²])`
-/

namespace A253487.P15786293172461804364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A026023 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A253487.P15786293172461804364

namespace A253487

/-- `(n+1)*A026023(Δ[n²])` -/
def P15786293172461804364.Spec : Prop :=
  ∀ n, P15786293172461804364.a n = A253487 n

end A253487

/-! ## A253487.P4610390909747122447

`(n+1)*A239453(Δ[n²])`
-/

namespace A253487.P4610390909747122447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A239453 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A253487.P4610390909747122447

namespace A253487

/-- `(n+1)*A239453(Δ[n²])` -/
def P4610390909747122447.Spec : Prop :=
  ∀ n, P4610390909747122447.a n = A253487 n

end A253487

/-! ## A253487.P9909250208864166636

`(n+1)²*A068875(n+1)`
-/

namespace A253487.P9909250208864166636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A068875 (n + 1)

end

end A253487.P9909250208864166636

namespace A253487

/-- `(n+1)²*A068875(n+1)` -/
def P9909250208864166636.Spec : Prop :=
  ∀ n, P9909250208864166636.a n = A253487 n

end A253487

/-! ## A253487.P12573460854678360886

`(n+1)²*A262543(n+2)`
-/

namespace A253487.P12573460854678360886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A262543 (n + 2)

end

end A253487.P12573460854678360886

namespace A253487

/-- `(n+1)²*A262543(n+2)` -/
def P12573460854678360886.Spec : Prop :=
  ∀ n, P12573460854678360886.a n = A253487 n

end A253487

/-! ## A253487.P7727328673707229225

`(n+1)*Δ[A281593(n+1)]`
-/

namespace A253487.P7727328673707229225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281593 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n)

end

end A253487.P7727328673707229225

namespace A253487

/-- `(n+1)*Δ[A281593(n+1)]` -/
def P7727328673707229225.Spec : Prop :=
  ∀ n, P7727328673707229225.a n = A253487 n

end A253487

/-! ## A253487.P1434751218362379868

`2*(n+1)*A001791(n+1)`
-/

namespace A253487.P1434751218362379868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℤ) * A001791 (n + 1))

end

end A253487.P1434751218362379868

namespace A253487

/-- `2*(n+1)*A001791(n+1)` -/
def P1434751218362379868.Spec : Prop :=
  ∀ n, P1434751218362379868.a n = A253487 n

/-- Found by the tactic `unfold_references`. -/
theorem P1434751218362379868.correct : P1434751218362379868.Spec := by
  intro n
  simp only [A253487, Nat.add_sub_cancel, A253487.P1434751218362379868.a, A253487.P6679940990735206685.a, A001791, A001791.P9713013280951293137.a, A110609, A110609.P15836528026083436779.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A253487

/-! ## A253487.P7924731149358354630

`(n+1)*A238452(2*(n+1))`
-/

namespace A253487.P7924731149358354630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A238452 (2 * (n + 1))

end

end A253487.P7924731149358354630

namespace A253487

/-- `(n+1)*A238452(2*(n+1))` -/
def P7924731149358354630.Spec : Prop :=
  ∀ n, P7924731149358354630.a n = A253487 n

end A253487

/-! ## A253487.P6527867910962910248

`(n+1)/2*A128650(n+3)`
-/

namespace A253487.P6527867910962910248
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A128650 (n + 3) : ℚ)

end

end A253487.P6527867910962910248

namespace A253487

/-- `(n+1)/2*A128650(n+3)` -/
def P6527867910962910248.Spec : Prop :=
  ∀ n, P6527867910962910248.a n = (A253487 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6527867910962910248.correct : P6527867910962910248.Spec := by
  intro n
  simp only [A253487, Nat.add_sub_cancel, A253487.P6527867910962910248.a, A253487.P6679940990735206685.a, A110609, A110609.P15836528026083436779.a, A128650, A128650.P16731929856799845103.a, A000108, A000108.P17551949696095299361.a, A001791, A001791.P9713013280951293137.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A253487

/-! ## A253487.P16135815855730894075

`(n+1)/(n+2)*A002011(n)`
-/

namespace A253487.P16135815855730894075
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (n + 2 : ℚ) * (A002011 n : ℚ)

end

end A253487.P16135815855730894075

namespace A253487

/-- `(n+1)/(n+2)*A002011(n)` -/
def P16135815855730894075.Spec : Prop :=
  ∀ n, P16135815855730894075.a n = (A253487 n : ℚ)

end A253487

/-! ## A253487.P6777480866725274148

`2*(n+1)²*A000108(n+1)`
-/

namespace A253487.P6777480866725274148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (((n + 1) ^ 2 : ℤ) * A000108 (n + 1))

end

end A253487.P6777480866725274148

namespace A253487

/-- `2*(n+1)²*A000108(n+1)` -/
def P6777480866725274148.Spec : Prop :=
  ∀ n, P6777480866725274148.a n = A253487 n

/-- Found by the tactic `unfold_references`. -/
theorem P6777480866725274148.correct : P6777480866725274148.Spec := by
  intro n
  simp only [A253487, Nat.add_sub_cancel, A253487.P6777480866725274148.a, A253487.P6679940990735206685.a, A000108, A000108.P17551949696095299361.a, A110609, A110609.P15836528026083436779.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A253487

/-! ## A253487.P6939949441125173009

`(n+1)²*A104722(2*n+1)`
-/

namespace A253487.P6939949441125173009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A104722 (2 * n + 1)

end

end A253487.P6939949441125173009

namespace A253487

/-- `(n+1)²*A104722(2*n+1)` -/
def P6939949441125173009.Spec : Prop :=
  ∀ n, P6939949441125173009.a n = A253487 n

end A253487

/-!
# A253488: Number of (n+1)X(n+1) 0..2 arrays with every 2X2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253488, there is no canonical definition to state claims against.
-/

/-! ## A253488.P18029034236695061038

`A253495(∑[4*n]+1)`
-/

namespace A253488.P18029034236695061038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253495 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A253488.P18029034236695061038

/-! ## A253488.P15339160808228310168

`record[A003982(n)*A253495(n+1)]`
-/

namespace A253488.P15339160808228310168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A253495 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253488.P15339160808228310168

/-! ## A253488.P8640440567970206360

`record[A214505(n)*A253495(n+1)]`
-/

namespace A253488.P8640440567970206360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214505 n * A253495 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253488.P8640440567970206360

/-! ## A253488.P15680954202546352585

`record[gcd(A003987(n), A253495(n+1))]`
-/

namespace A253488.P15680954202546352585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A253495 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253488.P15680954202546352585

/-!
# A253489: Number of (n+1) X (2+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253489, there is no canonical definition to state claims against.
-/

/-! ## A253489.P16177521407573891312

`A253495(∑[2+n])`
-/

namespace A253489.P16177521407573891312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253495 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A253489.P16177521407573891312

/-! ## A253489.P17249430189306436252

`record[A253495(abs(A201163(n)))]`
-/

namespace A253489.P17249430189306436252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253495 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253489.P17249430189306436252

/-!
# A253490: Number of (n+1) X (3+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253490, there is no canonical definition to state claims against.
-/

/-! ## A253490.P1132379585134311311

`A253495(∑[n+3]+1)`
-/

namespace A253490.P1132379585134311311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253495 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A253490.P1132379585134311311

/-! ## A253490.P17680248584802705322

`record[A253495(A198464(n+1))]`
-/

namespace A253490.P17680248584802705322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253495 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253490.P17680248584802705322

/-!
# A253491: Number of (n+1) X (4+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253491, there is no canonical definition to state claims against.
-/

/-! ## A253491.P2729420118666700162

`A253495(∑[n+4]+3)`
-/

namespace A253491.P2729420118666700162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253495 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A253491.P2729420118666700162

/-!
# A253492: Number of (n+1) X (5+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253492, there is no canonical definition to state claims against.
-/

/-! ## A253492.P2027870173524423091

`A253495(∑[n+5]+6)`
-/

namespace A253492.P2027870173524423091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253495 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A253492.P2027870173524423091

/-!
# A253493: Number of (n+1) X (6+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253493, there is no canonical definition to state claims against.
-/

/-! ## A253493.P13682369561950907192

`A253495(A052905(n+3))`
-/

namespace A253493.P13682369561950907192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253495 (A052905 (n + 3)).toNat

end

end A253493.P13682369561950907192

/-!
# A253494: Number of (n+1) X (7+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253494, there is no canonical definition to state claims against.
-/

/-! ## A253494.P6623716334119541155

`A253495(A055999(n+4))`
-/

namespace A253494.P6623716334119541155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253495 (A055999 (n + 4)).toNat

end

end A253494.P6623716334119541155

/-!
# A253496: Number of (2+1) X (n+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253496, there is no canonical definition to state claims against.
-/

/-! ## A253496.P15900992981610028007

`A253495(∑[1+n]+2)`
-/

namespace A253496.P15900992981610028007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253495 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A253496.P15900992981610028007

/-! ## A253496.P1884907038320094291

`record[A005369(2*n)*A253495(n+2)]`
-/

namespace A253496.P1884907038320094291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005369 (2 * n) * A253495 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253496.P1884907038320094291

/-!
# A253497: Number of (3+1) X (n+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253497, there is no canonical definition to state claims against.
-/

/-! ## A253497.P14742798052547965524

`A253495(∑[n+2]+4)`
-/

namespace A253497.P14742798052547965524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253495 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A253497.P14742798052547965524

/-! ## A253497.P11984568528109626980

`record[A129360(n+1)*A253495(n+4)]`
-/

namespace A253497.P11984568528109626980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129360 (n + 1) * A253495 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253497.P11984568528109626980

/-! ## A253497.P6074085670480853068

`record[A253495(n+4)/A154926(n+1)]`
-/

namespace A253497.P6074085670480853068
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253495 (n + 4) : ℚ) / (A154926 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A253497.P6074085670480853068

/-!
# A253498: Number of (4+1) X (n+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253498, there is no canonical definition to state claims against.
-/

/-! ## A253498.P15433512608761599381

`A253495(∑[n+3]+7)`
-/

namespace A253498.P15433512608761599381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253495 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A253498.P15433512608761599381

/-!
# A253499: Number of (5+1) X (n+1) 0..2 arrays with every 2 X 2 subblock diagonal minus antidiagonal sum nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A253499, there is no canonical definition to state claims against.
-/

/-! ## A253499.P4580127601634464629

`A253495(A167499(n+3))`
-/

namespace A253499.P4580127601634464629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253495 (A167499 (n + 3)).toNat

end

end A253499.P4580127601634464629

