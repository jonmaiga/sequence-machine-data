import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A377902: First differences of A377898.

The programs for A377902, the canonical program `A377902.P10934479624454164712` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377902 has offset 1).

The definition of A377902 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 126 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377902.P10934479624454164712

`Δ[comp[(n%2)^n*A002808(n+1)]]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A377902

/-- `Δ[comp[(n%2)^n*A002808(n+1)]]` -/
def P10934479624454164712.Spec : Prop :=
  ∀ n, P10934479624454164712.a n = A377902 (n + 1)

theorem P10934479624454164712.correct : P10934479624454164712.Spec := by
  intro n
  simp only [A377902, Nat.add_sub_cancel]

end A377902

/-! ## A377902.P1910145010773667707

`Δ[lt[A004275(n), A121053(n+1)]]`
-/

namespace A377902.P1910145010773667707
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121053 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377902.P1910145010773667707

namespace A377902

/-- `Δ[lt[A004275(n), A121053(n+1)]]` -/
def P1910145010773667707.Spec : Prop :=
  ∀ n, P1910145010773667707.a n = A377902 (n + 1)

end A377902

/-! ## A377902.P6859980765431151980

`Δ[lt[A377900(n+1), A121053(n+1)]]`
-/

namespace A377902.P6859980765431151980
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377900 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121053 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377902.P6859980765431151980

namespace A377902

/-- `Δ[lt[A377900(n+1), A121053(n+1)]]` -/
def P6859980765431151980.Spec : Prop :=
  ∀ n, P6859980765431151980.a n = A377902 (n + 1)

end A377902

/-! ## A377902.P13962426498237005198

`Δ[lt[A062855(n+1)+1, A121053(n+1)]]`
-/

namespace A377902.P13962426498237005198
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062855 (n + 1) + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121053 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377902.P13962426498237005198

namespace A377902

/-- `Δ[lt[A062855(n+1)+1, A121053(n+1)]]` -/
def P13962426498237005198.Spec : Prop :=
  ∀ n, P13962426498237005198.a n = A377902 (n + 1)

end A377902

/-! ## A377902.P10361664887560769269

`Δ[lt[n-2, A304529(A121053(n+1)+1)]]`
-/

namespace A377902.P10361664887560769269
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304529 (A121053 (n + 1) + 1).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377902.P10361664887560769269

namespace A377902

/-- `Δ[lt[n-2, A304529(A121053(n+1)+1)]]` -/
def P10361664887560769269.Spec : Prop :=
  ∀ n, P10361664887560769269.a n = A377902 (n + 1)

end A377902

/-! ## A377902.P1165319382241208340

`Δ[∪[A018252(2*(n+2)), A008578(n+1)]]`
-/

namespace A377902.P1165319382241208340
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (2 * (n + 2))

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377902.P1165319382241208340

namespace A377902

/-- `Δ[∪[A018252(2*(n+2)), A008578(n+1)]]` -/
def P1165319382241208340.Spec : Prop :=
  ∀ n, P1165319382241208340.a n = A377902 (n + 1)

end A377902

/-! ## A377902.P365858001285305414

`Δ[∪[A002808(2*n+3), A008578(n+1)]]`
-/

namespace A377902.P365858001285305414
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (2 * n + 3)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377902.P365858001285305414

namespace A377902

/-- `Δ[∪[A002808(2*n+3), A008578(n+1)]]` -/
def P365858001285305414.Spec : Prop :=
  ∀ n, P365858001285305414.a n = A377902 (n + 1)

end A377902

/-! ## A377902.P12882533749643676069

`Δ[A377898(n+1)]`
-/

namespace A377902.P12882533749643676069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377898 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377902.P12882533749643676069

namespace A377902

/-- `Δ[A377898(n+1)]` -/
def P12882533749643676069.Spec : Prop :=
  ∀ n, P12882533749643676069.a n = A377902 (n + 1)

end A377902

/-! ## A377902.P16735815177720401911

`Δ[record[A377898(A133310(n))]]`
-/

namespace A377902.P16735815177720401911
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377898 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377902.P16735815177720401911

namespace A377902

/-- `Δ[record[A377898(A133310(n))]]` -/
def P16735815177720401911.Spec : Prop :=
  ∀ n, P16735815177720401911.a n = A377902 (n + 1)

end A377902

/-! ## A377902.P6593594939414024707

`A377898(n+2)-A377898(n+1)`
-/

namespace A377902.P6593594939414024707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377898 (n + 2) - A377898 (n + 1)

end

end A377902.P6593594939414024707

namespace A377902

/-- `A377898(n+2)-A377898(n+1)` -/
def P6593594939414024707.Spec : Prop :=
  ∀ n, P6593594939414024707.a n = A377902 (n + 1)

end A377902

/-!
# A377903: Indices of records in A302656.

The programs for A377903, there is no canonical definition to state claims against.
-/

/-! ## A377903.P4827644254711396838

`A190220(A126741(n+1)+n+1)`
-/

namespace A377903.P4827644254711396838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190220 (A126741 (n + 1) + (n + 1 : ℤ)).toNat

end

end A377903.P4827644254711396838

/-! ## A377903.P11508287840344059971

`lt[A014482(A118371(2*(n+2))), A014482(n)]`
-/

namespace A377903.P11508287840344059971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014482 (A118371 (2 * (n + 2))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014482 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A377903.P11508287840344059971

/-!
# A377904: Index of 2*10^((10^n-1)/9) - 1 in A302656, or -1 if that number never appears there.

The programs for A377904, there is no canonical definition to state claims against.
-/

/-! ## A377904.P17200416553830292091

`A377908(n)+A377906(n)`
-/

namespace A377904.P17200416553830292091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377908 n + A377906 n

end

end A377904.P17200416553830292091

/-! ## A377904.P3292104010154902957

`A377908(n)+eq[1, A376769(n+1)]+1`
-/

namespace A377904.P3292104010154902957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376769 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377908 n + (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1 : ℤ)

end

end A377904.P3292104010154902957

/-!
# A377905: Irregular triangle read by rows: T(n,k) (n >= 0, k >= 0, T[n,k]>0) is the total number of occurrences of the digit k in terms 0 to n of A329447.

The programs for A377905, there is no canonical definition to state claims against.
-/

/-! ## A377905.P16569158545003267709

`A116452(A359811(n+1))`
-/

namespace A377905.P16569158545003267709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116452 (A359811 (n + 1)).toNat

end

end A377905.P16569158545003267709

/-! ## A377905.P7205071295293007241

`A358134(gcd(A000169(n+1), A000984(n)))`
-/

namespace A377905.P7205071295293007241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358134 (Int.gcd (A000169 (n + 1)) (A000984 n))

end

end A377905.P7205071295293007241

/-!
# A377906: Index of 10^n in A302656, or -1 if 10^n does not appear in A302656.

The programs for A377906, there is no canonical definition to state claims against.
-/

/-! ## A377906.P6381416392160608187

`eq[1, A376769(n+1)]+1`
-/

namespace A377906.P6381416392160608187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376769 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377906.P6381416392160608187

/-! ## A377906.P2073145226682001122

`lt[A376769(1+n)/2, 1]+1`
-/

namespace A377906.P2073145226682001122
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376769 (1 + n) : ℚ) / 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n + 1

end

end A377906.P2073145226682001122

/-! ## A377906.P2417763930459083927

`eq[A054977(n), A376769(A028310(n))]`
-/

namespace A377906.P2417763930459083927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376769 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377906.P2417763930459083927

/-! ## A377906.P14079000767772919625

`eq[A158388(n), A376769(A028310(n))]`
-/

namespace A377906.P14079000767772919625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376769 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377906.P14079000767772919625

/-! ## A377906.P13567283566148243989

`A377904(n)-A377908(n)`
-/

namespace A377906.P13567283566148243989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377904 n - A377908 n

end

end A377906.P13567283566148243989

/-!
# A377907: Number of digits in A376769.

The programs for A377907, there is no canonical definition to state claims against.
-/

/-! ## A377907.P15208098870180249453

`∑{digits}[A376769(1+n), A014482(#)]`
-/

namespace A377907.P15208098870180249453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376769 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A014482 x).sum

end

end A377907.P15208098870180249453

/-! ## A377907.P7390650269247088791

`∑{digits}[A376769(n+1), A133880(#)]`
-/

namespace A377907.P7390650269247088791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376769 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A133880 x).sum

end

end A377907.P7390650269247088791

/-! ## A377907.P1591428241526006032

`∑{digits}[A376769(1+n), A228710(#)]`
-/

namespace A377907.P1591428241526006032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376769 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A228710 x).sum

end

end A377907.P1591428241526006032

/-! ## A377907.P10746780083632219120

`∑{digits}[A376769(n+1), A294775(#)]`
-/

namespace A377907.P10746780083632219120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376769 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A294775 x).sum

end

end A377907.P10746780083632219120

/-! ## A377907.P4528014211601328860

`A055642(A376769(n+1))`
-/

namespace A377907.P4528014211601328860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A376769 (n + 1)).toNat

end

end A377907.P4528014211601328860

/-! ## A377907.P10383802193816980766

`∑{digits}[∑{digits}[A302656(n+1), #], A014482(#)]`
-/

namespace A377907.P10383802193816980766
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302656 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A014482 x).sum

end

end A377907.P10383802193816980766

/-!
# A377908: Difference between index of 10^n in A302656 and in A376769.

The programs for A377908, there is no canonical definition to state claims against.
-/

/-! ## A377908.P13371312219122780346

`A377904(n)-A377906(n)`
-/

namespace A377908.P13371312219122780346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377904 n - A377906 n

end

end A377908.P13371312219122780346

/-! ## A377908.P12554797491102588931

`A061395(A355380(n)+A002349(2*n+1))`
-/

namespace A377908.P12554797491102588931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A355380 n + A002349 (2 * n + 1)).toNat

end

end A377908.P12554797491102588931

/-!
# A377911: Indices of the 1's in the digit stream A376771.

The programs for A377911, there is no canonical definition to state claims against.
-/

/-! ## A377911.P3816042670522929510

`eq[1, A376771(1+n)]+1`
-/

namespace A377911.P3816042670522929510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376771 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377911.P3816042670522929510

/-! ## A377911.P7153970352086979542

`eq[1, A376771(A000038(n)+n)]`
-/

namespace A377911.P7153970352086979542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376771 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377911.P7153970352086979542

/-! ## A377911.P3077348949002429255

`eq[1, A376771(or(n, A000038(n)))]`
-/

namespace A377911.P3077348949002429255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376771 (Int.lor (n : ℤ) (A000038 n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377911.P3077348949002429255

/-! ## A377911.P782762495376696847

`eq[A054977(n), A376771(A028310(n))]`
-/

namespace A377911.P782762495376696847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376771 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377911.P782762495376696847

/-! ## A377911.P4962953435437064225

`eq[A158388(n), A376771(A028310(n))]`
-/

namespace A377911.P4962953435437064225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376771 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377911.P4962953435437064225

/-!
# A377912: Numbers such that every even digit except the last is immediately followed by a strictly larger digit.

The programs for A377912, there is no canonical definition to state claims against.
-/

/-! ## A377912.P12688559691085139259

`A342042(A377916(1+n))`
-/

namespace A377912.P12688559691085139259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342042 (A377916 (1 + n)).toNat

end

end A377912.P12688559691085139259

/-! ## A377912.P10099919503311967951

`comp[A347298(1+n)]`
-/

namespace A377912.P10099919503311967951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347298 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A377912.P10099919503311967951

/-! ## A377912.P4584415834846261420

`lt[0, char[A342042(n+1)]]`
-/

namespace A377912.P4584415834846261420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342042 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A377912.P4584415834846261420

/-!
# A377913: Records in A342042.

The programs for A377913, there is no canonical definition to state claims against.
-/

/-! ## A377913.P4821976347391464593

`record[A342042(1+n)]`
-/

namespace A377913.P4821976347391464593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342042 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377913.P4821976347391464593

/-! ## A377913.P9848331486403762093

`A342042(A377914(1+n))`
-/

namespace A377913.P9848331486403762093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342042 (A377914 (1 + n)).toNat

end

end A377913.P9848331486403762093

/-! ## A377913.P17185241602456341336

`record[A342042(A008619(n))]*A057427(n)`
-/

namespace A377913.P17185241602456341336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342042 (A008619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A057427 n

end

end A377913.P17185241602456341336

/-! ## A377913.P6303338674826826957

`A377912(record[A377915(1+n)])`
-/

namespace A377913.P6303338674826826957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377915 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377912 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A377913.P6303338674826826957

/-! ## A377913.P1828587831050311274

`eq[A035930(n), A351142(n+1)]`
-/

namespace A377913.P1828587831050311274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035930 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351142 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377913.P1828587831050311274

/-!
# A377914: Indices of records in A342042.

The programs for A377914, there is no canonical definition to state claims against.
-/

/-! ## A377914.P222560610979059154

`A377916(record[A377915(1+n)])`
-/

namespace A377914.P222560610979059154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377915 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377916 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A377914.P222560610979059154

/-! ## A377914.P18110051151623367883

`lt[A096995(n), 6]+1`
-/

namespace A377914.P18110051151623367883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096995 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A377914.P18110051151623367883

/-! ## A377914.P17490155256287048527

`∑[A335465(∑[A185036(n)])]`
-/

namespace A377914.P17490155256287048527
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185036 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335465 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377914.P17490155256287048527

/-! ## A377914.P9211105306621309927

`∑[A335465(∑[A185236(n)])]`
-/

namespace A377914.P9211105306621309927
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185236 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335465 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377914.P9211105306621309927

/-! ## A377914.P4740590706142543613

`lt[∏{p}[A112471(n), #], A001597(n+1)]`
-/

namespace A377914.P4740590706142543613
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112471 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n

end

end A377914.P4740590706142543613

/-!
# A377915: a(n) = m means A342042(n) is the m-th term of A377912.

The programs for A377915, there is no canonical definition to state claims against.
-/

/-! ## A377915.P15197552771610959111

`fo[A377916(n+1)-1]+1`
-/

namespace A377915.P15197552771610959111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377916 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A377915.P15197552771610959111

/-!
# A377916: Inverse permutation to A377915.

The programs for A377916, there is no canonical definition to state claims against.
-/

/-! ## A377916.P16416828506601908000

`fo[A377915(n+1)-1]+1`
-/

namespace A377916.P16416828506601908000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377915 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A377916.P16416828506601908000

/-! ## A377916.P8878369747185034417

`lt[A329556(A116861(n+1)), A094414(3*n)]`
-/

namespace A377916.P8878369747185034417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329556 (A116861 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094414 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A377916.P8878369747185034417

/-! ## A377916.P17440145287978157298

`lt[A317631(A116861(n+1)), A326031(3*n)]`
-/

namespace A377916.P17440145287978157298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317631 (A116861 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326031 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A377916.P17440145287978157298

/-! ## A377916.P4388376541146607214

`lt[A317631(A116861(n+1))², A377093(n+1)]`
-/

namespace A377916.P4388376541146607214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317631 (A116861 (n + 1)).toNat ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377093 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A377916.P4388376541146607214

/-! ## A377916.P3872623660856146055

`lt[A228125(A311802(n)), A008486(n)]`
-/

namespace A377916.P3872623660856146055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228125 (A311802 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A377916.P3872623660856146055

/-!
# A377917: Number of n-digit terms in A377912.

The programs for A377917, the canonical program `A377917.P12857974966142305495` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377917 has offset 1).

The definition of A377917 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377917.P12857974966142305495

`ogf((10+16x+9x^2-4x^3-9x^4-5x^5-x^6)/(1-5x-15x^2-20x^3-15x^4-6x^5-x^6))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377917

/-- `ogf((10+16x+9x^2-4x^3-9x^4-5x^5-x^6)/(1-5x-15x^2-20x^3-15x^4-6x^5-x^6))` -/
def P12857974966142305495.Spec : Prop :=
  ∀ n, P12857974966142305495.a n = A377917 (n + 1)

theorem P12857974966142305495.correct : P12857974966142305495.Spec := by
  intro n
  simp only [A377917, Nat.add_sub_cancel]

end A377917

/-! ## A377917.P17615606506619169295

`Δ[A377918(1+n)]`
-/

namespace A377917.P17615606506619169295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377918 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377917.P17615606506619169295

namespace A377917

/-- `Δ[A377918(1+n)]` -/
def P17615606506619169295.Spec : Prop :=
  ∀ n, P17615606506619169295.a n = A377917 (n + 1)

end A377917

/-! ## A377917.P8220951139225938552

`Δ[record[A377918(A152271(n))]]`
-/

namespace A377917.P8220951139225938552
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377918 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377917.P8220951139225938552

namespace A377917

/-- `Δ[record[A377918(A152271(n))]]` -/
def P8220951139225938552.Spec : Prop :=
  ∀ n, P8220951139225938552.a n = A377917 (n + 1)

end A377917

/-! ## A377917.P11228832325069883021

`Δ[record[A377918(A286602(n))]]`
-/

namespace A377917.P11228832325069883021
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377918 (A286602 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377917.P11228832325069883021

namespace A377917

/-- `Δ[record[A377918(A286602(n))]]` -/
def P11228832325069883021.Spec : Prop :=
  ∀ n, P11228832325069883021.a n = A377917 (n + 1)

end A377917

/-! ## A377917.P10780402268253322637

`A377918(2+n)-A377918(n+1)`
-/

namespace A377917.P10780402268253322637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377918 (2 + n) - A377918 (n + 1)

end

end A377917.P10780402268253322637

namespace A377917

/-- `A377918(2+n)-A377918(n+1)` -/
def P10780402268253322637.Spec : Prop :=
  ∀ n, P10780402268253322637.a n = A377917 (n + 1)

end A377917

/-!
# A377918: a(n) = index in A377912 (or, equally, in A342042) of the first n-digit term.

The programs for A377918, the canonical program `A377918.P995998419188653832` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377918 has offset 1).

The definition of A377918 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377918.P995998419188653832

`ogf((1+5x+x^2-11x^3-19x^4-15x^5-6x^6-x^7)/(1-6x-10x^2-5x^3+5x^4+9x^5+5x^6+x^7))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377918

/-- `ogf((1+5x+x^2-11x^3-19x^4-15x^5-6x^6-x^7)/(1-6x-10x^2-5x^3+5x^4+9x^5+5x^6+x^7))` -/
def P995998419188653832.Spec : Prop :=
  ∀ n, P995998419188653832.a n = A377918 (n + 1)

theorem P995998419188653832.correct : P995998419188653832.Spec := by
  intro n
  simp only [A377918, Nat.add_sub_cancel]

end A377918

/-! ## A377918.P3296143151226292115

`A377917(n)+a(n-1)` with `a(0)=1`
-/

namespace A377918.P3296143151226292115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A377917 n + a (n - 1)

end

end A377918.P3296143151226292115

namespace A377918

/-- `A377917(n)+a(n-1)` -/
def P3296143151226292115.Spec : Prop :=
  ∀ n, P3296143151226292115.a n = A377918 (n + 1)

end A377918

/-!
# A377919: a(0) = 0; thereafter a(n) is the lexicographically earliest missing nonnegative integer such that the digits in the sequence (ignoring the commas) alternate in parity.

The programs for A377919, there is no canonical definition to state claims against.
-/

/-! ## A377919.P2131571013909549920

`A112867(a(n-1))` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A377919.P2131571013909549920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  A112867 (a (n - 1)).toNat

end

end A377919.P2131571013909549920

/-!
# A377921: Number of 3-connected Schnyder labelings with n inner faces in the quadrangular dissection, whose outer white vertices are non-isolated.

The programs for A377921, there is no canonical definition to state claims against.
-/

/-! ## A377921.P2880376184960232447

`A094365(A005246(n))`
-/

namespace A377921.P2880376184960232447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094365 (A005246 n).toNat

end

end A377921.P2880376184960232447

/-! ## A377921.P4120748021899461400

`A027870(2*A293993(n))`
-/

namespace A377921.P4120748021899461400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027870 (2 * A293993 n).toNat

end

end A377921.P4120748021899461400

/-! ## A377921.P5513676619893069263

`A377922(n)+A104515(A015128(n))`
-/

namespace A377921.P5513676619893069263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377922 n + A104515 (A015128 n).toNat

end

end A377921.P5513676619893069263

/-! ## A377921.P8751765849374293071

`A004526(A107648(n+1)%A374743(n))`
-/

namespace A377921.P8751765849374293071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (Int.tmod (A107648 (n + 1)) (A374743 n)).toNat

end

end A377921.P8751765849374293071

/-!
# A377922: Number of polyhedral orientations with n inner vertices.

The programs for A377922, there is no canonical definition to state claims against.
-/

/-! ## A377922.P3463083537249405963

`A344987(A165530(n))`
-/

namespace A377922.P3463083537249405963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344987 (A165530 n).toNat

end

end A377922.P3463083537249405963

/-! ## A377922.P10405326059801567903

`xor(1, A273190(A068870(n)))`
-/

namespace A377922.P10405326059801567903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A273190 (A068870 n).toNat)

end

end A377922.P10405326059801567903

/-! ## A377922.P12337694111374611450

`A377923(∑[A264591(n+1)])`
-/

namespace A377922.P12337694111374611450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264591 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377923 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A377922.P12337694111374611450

/-! ## A377922.P2057197195892020952

`A066247(n+1)+round(Δ[A010364(n+1)/7])`
-/

namespace A377922.P2057197195892020952
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010364 (n + 1) : ℚ) / 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066247 (n + 1) + SequenceMachineLib.roundAway (f1 (n + 1) - f1 n)

end

end A377922.P2057197195892020952

/-!
# A377923: Number of corner polyhedra graphs of order n.

The programs for A377923, there is no canonical definition to state claims against.
-/

/-! ## A377923.P416618205041804441

`ogf((-x+2x^2+2x^4+2x^5+3x^6+3x^7)/(-1+2x+3x^2))`
-/

namespace A377923.P416618205041804441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2, 0, -2, -2, -3, -3] [1, -2, -3] n

end

end A377923.P416618205041804441

/-! ## A377923.P17976167368314364584

`(5*n²)%record[A184720(2*(n+2))]`
-/

namespace A377923.P17976167368314364584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184720 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (5 * n ^ 2 : ℤ) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A377923.P17976167368314364584

/-! ## A377923.P13764257427771138845

`2*a(n-1)+3*a(n-2)-A004526(n)` with `a(0)=0, a(1)=1, a(2)=0, a(3)=3`
-/

namespace A377923.P13764257427771138845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0, 3] fun n a =>
  2 * a (n - 1) + 3 * a (n - 2) - A004526 n

end

end A377923.P13764257427771138845

/-! ## A377923.P13081846290793709751

`2*a(n-1)+3*a(n-2)-A341132(n+3)` with `a(0)=0, a(1)=1, a(2)=0, a(3)=3`
-/

namespace A377923.P13081846290793709751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0, 3] fun n a =>
  2 * a (n - 1) + 3 * a (n - 2) - A341132 (n + 3)

end

end A377923.P13081846290793709751

/-!
# A377925: Records in A228407.

The programs for A377925, there is no canonical definition to state claims against.
-/

/-! ## A377925.P7802117309070713223

`record[A228407(n)]`
-/

namespace A377925.P7802117309070713223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228407 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377925.P7802117309070713223

/-! ## A377925.P14196975944806590366

`A228407(A377926(1+n))`
-/

namespace A377925.P14196975944806590366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228407 (A377926 (1 + n)).toNat

end

end A377925.P14196975944806590366

/-! ## A377925.P5365573647630701117

`record[A231928(n)]`
-/

namespace A377925.P5365573647630701117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231928 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377925.P5365573647630701117

/-! ## A377925.P2850145605342429835

`A007093(record[A231929(n)])`
-/

namespace A377925.P2850145605342429835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231929 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007093 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A377925.P2850145605342429835

/-! ## A377925.P15041630978304023265

`A007095(record[A231933(n)])`
-/

namespace A377925.P15041630978304023265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231933 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A377925.P15041630978304023265

/-!
# A377927: Numbers k such that 4^sigma(k) - k is a prime.

The programs for A377927, there is no canonical definition to state claims against.
-/

/-! ## A377927.P1068822292026965561

`A250120(A072639(n))+floor(n²/2)`
-/

namespace A377927.P1068822292026965561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250120 (A072639 n).toNat + ⌊(n ^ 2 : ℚ) / 2⌋

end

end A377927.P1068822292026965561

/-!
# A377929: Quasi-practical numbers: positive integers m such that every k <= sigma(m)-m is a sum of distinct proper divisors of m.

The programs for A377929, there is no canonical definition to state claims against.
-/

/-! ## A377929.P7057804910833286887

`∪[Δ[A007504(n)], A005153(n+1)]`
-/

namespace A377929.P7057804910833286887
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A377929.P7057804910833286887

/-! ## A377929.P1655946466983601106

`∪[A000040(1+n), A005153(n+1)]`
-/

namespace A377929.P1655946466983601106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377929.P1655946466983601106

/-! ## A377929.P7407672500881630948

`∪[A005153(n+1), A006005(n+1)]`
-/

namespace A377929.P7407672500881630948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377929.P7407672500881630948

/-! ## A377929.P3442182024011615813

`∪[A005153(n+1), A008578(n+1)]`
-/

namespace A377929.P3442182024011615813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377929.P3442182024011615813

/-! ## A377929.P12432680675614389842

`∪[A005153(n+1), A046022(n+1)]`
-/

namespace A377929.P12432680675614389842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377929.P12432680675614389842

/-! ## A377929.P5779173903966385712

`∪[A005153(n+1), A053813(n+1)]`
-/

namespace A377929.P5779173903966385712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377929.P5779173903966385712

/-! ## A377929.P1192372638868070561

`∪[A174090(n+1), A005153(n+1)]`
-/

namespace A377929.P1192372638868070561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377929.P1192372638868070561

/-! ## A377929.P4307969048759798276

`∪[record[A051698(n)], A005153(n+1)]`
-/

namespace A377929.P4307969048759798276
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A377929.P4307969048759798276

/-! ## A377929.P12660625650956219363

`∪[A005153(n+1), A005180(n+1)]`
-/

namespace A377929.P12660625650956219363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005180 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377929.P12660625650956219363

/-!
# A377930: Square array A(n, k), n, k > 0, read by antidiagonals; A(n, k) = max(A007814(n), A007814(k)).

The programs for A377930, the canonical program `A377930.P10239957965127502951` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377930 has offset 1).

The definition of A377930 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `max(A007814(col(n)+1), A007814(row(n)-col(n)+1))` (program `A377930.P10239957965127502951`, by `A377930.P10239957965127502951.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A377930.P7329471653364857613

`max(val(col(n)+1, 2), val(row(n)-col(n)+1, 2))`
-/

namespace A377930.P7329471653364857613
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  max (SequenceMachineLib.valuation (SequenceMachineLib.triCol n + 1) 2) (SequenceMachineLib.valuation ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1).toNat 2)

end

end A377930.P7329471653364857613

namespace A377930

/-- `max(val(col(n)+1, 2), val(row(n)-col(n)+1, 2))` -/
def P7329471653364857613.Spec : Prop :=
  ∀ n, (P7329471653364857613.a n : ℤ) = A377930 (n + 1)

end A377930

/-! ## A377930.P10239957965127502951

`max(A007814(col(n)+1), A007814(row(n)-col(n)+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A377930

/-- `max(A007814(col(n)+1), A007814(row(n)-col(n)+1))` -/
def P10239957965127502951.Spec : Prop :=
  ∀ n, P10239957965127502951.a n = A377930 (n + 1)

theorem P10239957965127502951.correct : P10239957965127502951.Spec := by
  intro n
  simp only [A377930, Nat.add_sub_cancel]

end A377930

/-! ## A377930.P15222642037360733781

`max(A007814(row(n)-col(n)+1), A007814(col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A377930.P15222642037360733781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A007814 ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1).toNat) (A007814 (SequenceMachineLib.triCol n + 1))

end

end A377930.P15222642037360733781

namespace A377930

/-- `max(A007814(row(n)-col(n)+1), A007814(col(n)+1))` -/
def P15222642037360733781.Spec : Prop :=
  ∀ n, P15222642037360733781.a n = A377930 (n + 1)

/-- Found by the tactic `unfold_omega`. -/
theorem P15222642037360733781.correct : P15222642037360733781.Spec := by
  intro n
  simp only [A377930, Nat.add_sub_cancel, A377930.P15222642037360733781.a, A377930.P10239957965127502951.a, SequenceMachineLib.memo_apply]
  try push_cast
  try omega

end A377930

/-! ## A377930.P5048790757083483872

`val(A003990(1+n), 2)`
-/

namespace A377930.P5048790757083483872
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A003990 (1 + n)).toNat 2

end

end A377930.P5048790757083483872

namespace A377930

/-- `val(A003990(1+n), 2)` -/
def P5048790757083483872.Spec : Prop :=
  ∀ n, (P5048790757083483872.a n : ℤ) = A377930 (n + 1)

end A377930

/-! ## A377930.P17513175413386430969

`val(A351962(n)+1, 2)`
-/

namespace A377930.P17513175413386430969
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A351962 n + 1).toNat 2

end

end A377930.P17513175413386430969

namespace A377930

/-- `val(A351962(n)+1, 2)` -/
def P17513175413386430969.Spec : Prop :=
  ∀ n, (P17513175413386430969.a n : ℤ) = A377930 (n + 1)

end A377930

/-! ## A377930.P16325639496452656417

`A007814(A003990(n+1))`
-/

namespace A377930.P16325639496452656417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A003990 (n + 1)).toNat

end

end A377930.P16325639496452656417

namespace A377930

/-- `A007814(A003990(n+1))` -/
def P16325639496452656417.Spec : Prop :=
  ∀ n, P16325639496452656417.a n = A377930 (n + 1)

end A377930

/-! ## A377930.P9101596443544872744

`val(lcm(A128227(n), A257522(n+1)), 2)`
-/

namespace A377930.P9101596443544872744
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Int.lcm (A128227 n) (A257522 (n + 1))) 2

end

end A377930.P9101596443544872744

namespace A377930

/-- `val(lcm(A128227(n), A257522(n+1)), 2)` -/
def P9101596443544872744.Spec : Prop :=
  ∀ n, (P9101596443544872744.a n : ℤ) = A377930 (n + 1)

end A377930

/-! ## A377930.P18270707526122640074

`val(A109042(lt[1, T(n-1,k)+T(n-1,k-1)]), 2)` with `a(0)=1`
-/

namespace A377930.P18270707526122640074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triUp f2 n + SequenceMachineLib.triUpLeft f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A109042 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)).toNat 2

end

end A377930.P18270707526122640074

namespace A377930

/-- `val(A109042(lt[1, T(n-1,k)+T(n-1,k-1)]), 2)` -/
def P18270707526122640074.Spec : Prop :=
  ∀ n, (P18270707526122640074.a n : ℤ) = A377930 (n + 1)

end A377930

/-! ## A377930.P14778111886194696198

`val(A109042(lt[0, A109042(n)]), 2)`
-/

namespace A377930.P14778111886194696198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109042 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A109042 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)).toNat 2

end

end A377930.P14778111886194696198

namespace A377930

/-- `val(A109042(lt[0, A109042(n)]), 2)` -/
def P14778111886194696198.Spec : Prop :=
  ∀ n, (P14778111886194696198.a n : ℤ) = A377930 (n + 1)

end A377930

/-! ## A377930.P8088557559862366098

`val(A003983(n+1)*A217029(n+1), 2)`
-/

namespace A377930.P8088557559862366098
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A003983 (n + 1) * A217029 (n + 1)).toNat 2

end

end A377930.P8088557559862366098

namespace A377930

/-- `val(A003983(n+1)*A217029(n+1), 2)` -/
def P8088557559862366098.Spec : Prop :=
  ∀ n, (P8088557559862366098.a n : ℤ) = A377930 (n + 1)

end A377930

/-! ## A377930.P16589325330296144610

`val(A002260(A286102(n+1)), 2)`
-/

namespace A377930.P16589325330296144610
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A002260 (A286102 (n + 1)).toNat).toNat 2

end

end A377930.P16589325330296144610

namespace A377930

/-- `val(A002260(A286102(n+1)), 2)` -/
def P16589325330296144610.Spec : Prop :=
  ∀ n, (P16589325330296144610.a n : ℤ) = A377930 (n + 1)

end A377930

/-!
# A377933: First differences of consecutive perfect powers m^k with k>=3 (A076467).

The programs for A377933, there is no canonical definition to state claims against.
-/

/-! ## A377933.P11618024788820953559

`A076467(n+2)-A076467(n+1)`
-/

namespace A377933.P11618024788820953559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076467 (n + 2) - A076467 (n + 1)

end

end A377933.P11618024788820953559

/-! ## A377933.P16016547779064542097

`Δ[record[A245713(A304731(1+n))]]`
-/

namespace A377933.P16016547779064542097
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245713 (A304731 (1 + n)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377933.P16016547779064542097

/-! ## A377933.P9050771962353507062

`Δ[∪[A070265(n+1), A076468(n+1)]]`
-/

namespace A377933.P9050771962353507062
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070265 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076468 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377933.P9050771962353507062

/-! ## A377933.P4437312611989900593

`Δ[∪[A076468(n+1), A097054(n+1)]]`
-/

namespace A377933.P4437312611989900593
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076468 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097054 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377933.P4437312611989900593

/-! ## A377933.P17875074046987070412

`Δ[∪[A097054(n+1), A340588(n+1)]]`
-/

namespace A377933.P17875074046987070412
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097054 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340588 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377933.P17875074046987070412

/-! ## A377933.P16796923696330859619

`Δ[A076467(1+n)]`
-/

namespace A377933.P16796923696330859619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076467 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377933.P16796923696330859619

/-! ## A377933.P7670804160059025662

`Δ[record[A245713(A032742(n+1))]]`
-/

namespace A377933.P7670804160059025662
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245713 (A032742 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377933.P7670804160059025662

/-! ## A377933.P11131882892409974173

`Δ[record[A245713(A316436(2*(n+1)))]]`
-/

namespace A377933.P11131882892409974173
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245713 (A316436 (2 * (n + 1))).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377933.P11131882892409974173

/-! ## A377933.P13222581709061412917

`Δ[record[A245713(A237593(n+1))]]`
-/

namespace A377933.P13222581709061412917
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245713 (A237593 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377933.P13222581709061412917

/-!
# A377936: Number of matchings in the complete planted binary tree with 2^n leaves.

The programs for A377936, there is no canonical definition to state claims against.
-/

/-! ## A377936.P14604810343808575236

`∏[2*A338293(n)]`
-/

namespace A377936.P14604810343808575236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A338293 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A377936.P14604810343808575236

/-! ## A377936.P459478148385789093

`A338293(n+1)+A338293(n)²`
-/

namespace A377936.P459478148385789093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338293 (n + 1) + A338293 n ^ 2

end

end A377936.P459478148385789093

/-!
# A377937: Number of primes in the interval [n - A000005(n), n + A000005(n)].

The programs for A377937, there is no canonical definition to state claims against.
-/

/-! ## A377937.P14297910831390591989

`A275806((n²+2*n+29)²-A016921(n))`
-/

namespace A377937.P14297910831390591989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 (((n ^ 2 + 2 * n + 29) ^ 2 : ℤ) - A016921 n).toNat

end

end A377937.P14297910831390591989

/-! ## A377937.P16870650697594086452

`A001222(A324156(3*(n+1))+A000203(2*n+3))`
-/

namespace A377937.P16870650697594086452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A324156 (3 * (n + 1)) + A000203 (2 * n + 3)).toNat

end

end A377937.P16870650697594086452

/-!
# A377939: Nonsquares k such that A377938(k) is not a prime.

The programs for A377939, there is no canonical definition to state claims against.
-/

/-! ## A377939.P10077586136237061135

`lt[A353851(n), A048793(A046746(n))]`
-/

namespace A377939.P10077586136237061135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353851 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048793 (A046746 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A377939.P10077586136237061135

/-!
# A377941: Triangle read by rows: T(n,k) = number of free polyominoes with n cells, where the maximum number of cells in any row or column is k.

The programs for A377941, there is no canonical definition to state claims against.
-/

/-! ## A377941.P9684081933336080183

`A333627(A211399(n)*A317791(n+1))`
-/

namespace A377941.P9684081933336080183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333627 (A211399 n * A317791 (n + 1)).toNat

end

end A377941.P9684081933336080183

/-! ## A377941.P6202672943965206145

`A191348(A082532(A298211(A001075(A191348(n)))))`
-/

namespace A377941.P6202672943965206145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191348 (A082532 (A298211 (A001075 (A191348 n).toNat).toNat).toNat).toNat

end

end A377941.P6202672943965206145

/-! ## A377941.P13481086832612395090

`A375766(3^A084938(n))`
-/

namespace A377941.P13481086832612395090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375766 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A084938 n : ℤ))).toNat

end

end A377941.P13481086832612395090

/-! ## A377941.P3260419956856554213

`A353847(A113081(n))%16`
-/

namespace A377941.P3260419956856554213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A353847 (A113081 n).toNat) 16

end

end A377941.P3260419956856554213

/-! ## A377941.P4977558700257873335

`A279060(A282201(n)*A361957(n))`
-/

namespace A377941.P4977558700257873335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279060 (A282201 n * A361957 n).toNat

end

end A377941.P4977558700257873335

/-!
# A377942: Triangle read by rows: T(n,k) = number of free polyominoes with n cells, where the maximum number of collinear cell centers on any line in the plane is k.

The programs for A377942, there is no canonical definition to state claims against.
-/

/-! ## A377942.P6688962487592349866

`A001511(A342889(n))*A357638(n)`
-/

namespace A377942.P6688962487592349866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A342889 n).toNat * A357638 n

end

end A377942.P6688962487592349866

/-! ## A377942.P13022085776671076116

`A127321(A379638(n+1)^A122201(n))`
-/

namespace A377942.P13022085776671076116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127321 (SequenceMachineLib.roundAway ((A379638 (n + 1) : ℚ) ^ (A122201 n : ℤ))).toNat

end

end A377942.P13022085776671076116

/-! ## A377942.P18405858475110995603

`A306595(A269946(n))`
-/

namespace A377942.P18405858475110995603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306595 (A269946 n).toNat

end

end A377942.P18405858475110995603

/-! ## A377942.P9176385462978921939

`and(A137536(A258829(n)), A258829(n))`
-/

namespace A377942.P9176385462978921939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A137536 (A258829 n).toNat) (A258829 n)

end

end A377942.P9176385462978921939

/-! ## A377942.P15686604095715352957

`and(A008277(n+1), A019307(A084938(n)))`
-/

namespace A377942.P15686604095715352957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008277 (n + 1)) (A019307 (A084938 n).toNat)

end

end A377942.P15686604095715352957

/-!
# A377943: Cogrowth sequence of the 16-element Pauli group C4 o D4 = <S,T,U | s^4, T^2, U^2, S^2(TU)^2, [S,T], [S,U]>.

The programs for A377943, the canonical program `A377943.P5673301956334008625` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377943 has offset 0).

The definition of A377943 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377943.P5673301956334008625

`ogf((1-8x+x^2)/(1-9x-x^2+9x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377943

/-- `ogf((1-8x+x^2)/(1-9x-x^2+9x^3))` -/
def P5673301956334008625.Spec : Prop :=
  ∀ n, P5673301956334008625.a n = A377943 n

theorem P5673301956334008625.correct : P5673301956334008625.Spec := by
  intro n
  simp only [A377943]

end A377943

/-! ## A377943.P18036949095925430726

`or(1, ∑[floor(9^(n-1))])`
-/

namespace A377943.P18036949095925430726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(9 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A377943.P18036949095925430726

namespace A377943

/-- `or(1, ∑[floor(9^(n-1))])` -/
def P18036949095925430726.Spec : Prop :=
  ∀ n, P18036949095925430726.a n = A377943 n

end A377943

/-! ## A377943.P2633153347369731773

`∑[floor(9^(n-1))+(-1)^n]`
-/

namespace A377943.P2633153347369731773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(9 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ + (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377943.P2633153347369731773

namespace A377943

/-- `∑[floor(9^(n-1))+(-1)^n]` -/
def P2633153347369731773.Spec : Prop :=
  ∀ n, P2633153347369731773.a n = A377943 n

end A377943

/-! ## A377943.P4389733290907664900

`(-1)^n+9^(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A377943.P4389733290907664900
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  ((-1) ^ n : ℚ) + ((9 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + a (n - 1))

end

end A377943.P4389733290907664900

namespace A377943

/-- `(-1)^n+9^(n-1)+a(n-1)` -/
def P4389733290907664900.Spec : Prop :=
  ∀ n, P4389733290907664900.a n = (A377943 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4389733290907664900.correct : P4389733290907664900.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A377943, Nat.add_sub_cancel, A377943.P4389733290907664900.a, A377943.P5673301956334008625.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A377943

/-! ## A377943.P10549098576586262875

`or(2, A054879(n)-1)/2`
-/

namespace A377943.P10549098576586262875
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor 2 (A054879 n - 1) : ℚ) / 2

end

end A377943.P10549098576586262875

namespace A377943

/-- `or(2, A054879(n)-1)/2` -/
def P10549098576586262875.Spec : Prop :=
  ∀ n, P10549098576586262875.a n = (A377943 n : ℚ)

end A377943

/-! ## A377943.P12590689769138279110

`A059841(n)+A002452(n)`
-/

namespace A377943.P12590689769138279110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n + A002452 n

end

end A377943.P12590689769138279110

namespace A377943

/-- `A059841(n)+A002452(n)` -/
def P12590689769138279110.Spec : Prop :=
  ∀ n, P12590689769138279110.a n = A377943 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12590689769138279110.correct : P12590689769138279110.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377943] [A377943.P12590689769138279110.a, A377943.P5673301956334008625.a] [A002452, A002452.P5938841596421156250.a, A059841, A059841.P7264174615531153985.a]

end A377943

/-! ## A377943.P17260156476807595768

`A002452(n)+A000035(n+1)`
-/

namespace A377943.P17260156476807595768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002452 n + A000035 (n + 1)

end

end A377943.P17260156476807595768

namespace A377943

/-- `A002452(n)+A000035(n+1)` -/
def P17260156476807595768.Spec : Prop :=
  ∀ n, P17260156476807595768.a n = A377943 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17260156476807595768.correct : P17260156476807595768.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377943] [A377943.P17260156476807595768.a, A377943.P5673301956334008625.a] [A000035, A000035.P2023072528413494694.a, A002452, A002452.P5938841596421156250.a]

end A377943

/-! ## A377943.P12706696629067587608

`A002452(n)+Δ[A004526(n+1)]`
-/

namespace A377943.P12706696629067587608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002452 n + (f1 (n + 1) - f1 n)

end

end A377943.P12706696629067587608

namespace A377943

/-- `A002452(n)+Δ[A004526(n+1)]` -/
def P12706696629067587608.Spec : Prop :=
  ∀ n, P12706696629067587608.a n = A377943 n

end A377943

/-! ## A377943.P17931278579956119560

`A002452(n)+A000720(A055396(3*(n+1)))`
-/

namespace A377943.P17931278579956119560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002452 n + A000720 (A055396 (3 * (n + 1))).toNat

end

end A377943.P17931278579956119560

namespace A377943

/-- `A002452(n)+A000720(A055396(3*(n+1)))` -/
def P17931278579956119560.Spec : Prop :=
  ∀ n, P17931278579956119560.a n = A377943 n

end A377943

/-!
# A377944: Cogrowth sequence of the 16-element dicyclic group Q16 = <S,T | S^8, T^4, (ST)^4, TST^3S>.

The programs for A377944, the canonical program `A377944.P5719456308753511290` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377944 has offset 0).

The definition of A377944 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377944.P5719456308753511290

`ogf((1-2x-3x^2-6x^3)/(1-2x-4x^2-16x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377944

/-- `ogf((1-2x-3x^2-6x^3)/(1-2x-4x^2-16x^3))` -/
def P5719456308753511290.Spec : Prop :=
  ∀ n, P5719456308753511290.a n = A377944 n

theorem P5719456308753511290.correct : P5719456308753511290.Spec := by
  intro n
  simp only [A377944]

end A377944

/-! ## A377944.P15403849543593130809

`row(A234742(A345249(n+1)))-n`
-/

namespace A377944.P15403849543593130809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow (A234742 (A345249 (n + 1)).toNat).toNat : ℤ) - (n : ℤ)

end

end A377944.P15403849543593130809

namespace A377944

/-- `row(A234742(A345249(n+1)))-n` -/
def P15403849543593130809.Spec : Prop :=
  ∀ n, P15403849543593130809.a n = A377944 n

end A377944

/-!
# A377946: Cogrowth sequence of the 16-element group C2^2:C4 = <S,T | S^4, T^2, (ST)^2, (S^2T)^2>.

The programs for A377946, the canonical program `A377946.P7955994811227506454` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377946 has offset 0).

The definition of A377946 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377946.P7955994811227506454

`ogf((1-5x+8x^2-14x^3+12x^4)/(1-6x+12x^2-24x^3+32x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377946

/-- `ogf((1-5x+8x^2-14x^3+12x^4)/(1-6x+12x^2-24x^3+32x^4))` -/
def P7955994811227506454.Spec : Prop :=
  ∀ n, P7955994811227506454.a n = A377946 n

theorem P7955994811227506454.correct : P7955994811227506454.Spec := by
  intro n
  simp only [A377946]

end A377946

/-! ## A377946.P10300441616100874725

`A377883(n)+A038505(n)`
-/

namespace A377946.P10300441616100874725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377883 n + A038505 n

end

end A377946.P10300441616100874725

namespace A377946

/-- `A377883(n)+A038505(n)` -/
def P10300441616100874725.Spec : Prop :=
  ∀ n, P10300441616100874725.a n = A377946 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10300441616100874725.correct : P10300441616100874725.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A377946, Nat.add_sub_cancel, A377946.P10300441616100874725.a, A377946.P7955994811227506454.a, A038505, A038505.P15386344615957042470.a, A377883, A377883.P191782531102742543.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -5, 8, -14, 12] [1, -6, 12, -24, 32] [1, -4, 6, -4] [1, -10, 42, -112, 224, -320, 288, -128] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -5, 9, -17, 14, -4] [1, -6, 14, -32, 40, -32] [1, -4, 4] [1, -10, 42, -112, 224, -320, 288, -128] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A377946

/-! ## A377946.P16763880135453843413

`A038503(n)²+A038505(n)²`
-/

namespace A377946.P16763880135453843413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038503 n ^ 2 + A038505 n ^ 2

end

end A377946.P16763880135453843413

namespace A377946

/-- `A038503(n)²+A038505(n)²` -/
def P16763880135453843413.Spec : Prop :=
  ∀ n, P16763880135453843413.a n = A377946 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16763880135453843413.correct : P16763880135453843413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377946] [A377946.P16763880135453843413.a, A377946.P7955994811227506454.a] [A038503, A038503.P6100478724578909006.a, A038505, A038505.P15386344615957042470.a]

end A377946

/-! ## A377946.P313672170535443134

`A038518(n)²+A038519(n)²`
-/

namespace A377946.P313672170535443134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038518 n ^ 2 + A038519 n ^ 2

end

end A377946.P313672170535443134

namespace A377946

/-- `A038518(n)²+A038519(n)²` -/
def P313672170535443134.Spec : Prop :=
  ∀ n, P313672170535443134.a n = A377946 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P313672170535443134.correct : P313672170535443134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377946] [A377946.P313672170535443134.a, A377946.P7955994811227506454.a] [A038518, A038518.P15128670911872601038.a, A038519, A038519.P16051754133522929450.a]

end A377946

/-!
# A377948: Numbers that have at least 1 repeated decimal digit and whose decimal digits are nondecreasing as place value decreases.

The programs for A377948, there is no canonical definition to state claims against.
-/

/-! ## A377948.P18322997470391653028

`∩[A009994(n+1), A171901(n+1)]`
-/

namespace A377948.P18322997470391653028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171901 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377948.P18322997470391653028

/-! ## A377948.P3866009410385522609

`∩[A009994(n+1), A109303(n+1)]`
-/

namespace A377948.P3866009410385522609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109303 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377948.P3866009410385522609

/-! ## A377948.P1203340332192959730

`eq[A097601(n), A178788(n)]`
-/

namespace A377948.P1203340332192959730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097601 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178788 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377948.P1203340332192959730

/-! ## A377948.P6842880895570008478

`eq[A097601(n), A196368(n)]`
-/

namespace A377948.P6842880895570008478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097601 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196368 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377948.P6842880895570008478

/-! ## A377948.P7979786009033882895

`eq[A178788(n), A193581(n)]`
-/

namespace A377948.P7979786009033882895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178788 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193581 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377948.P7979786009033882895

/-! ## A377948.P3089785886987153375

`eq[A193581(n), A196368(n)]`
-/

namespace A377948.P3089785886987153375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193581 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196368 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377948.P3089785886987153375

/-! ## A377948.P3475175106405081629

`eq[A097601(n), A307651(n)]`
-/

namespace A377948.P3475175106405081629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097601 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307651 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377948.P3475175106405081629

/-! ## A377948.P8530849935068555036

`eq[A193581(n), A307651(n)]`
-/

namespace A377948.P8530849935068555036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193581 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307651 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377948.P8530849935068555036

/-!
# A377950: Numbers k that divide A057643(k) = lcm{d+1 : d|k}.

The programs for A377950, there is no canonical definition to state claims against.
-/

/-! ## A377950.P15877998924087286506

`record[gcd(n+1, A057643(n+1))]`
-/

namespace A377950.P15877998924087286506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A057643 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377950.P15877998924087286506

/-!
# A377952: Numbers k that divide A084190(k) = lcm{d-1 : d > 1 and d|k}.

The programs for A377952, there is no canonical definition to state claims against.
-/

/-! ## A377952.P15869612032488478068

`A056954(lt[A198290(2*n+1), A056935(n)])`
-/

namespace A377952.P15869612032488478068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198290 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056935 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056954 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A377952.P15869612032488478068

/-! ## A377952.P3539378720482034763

`∩[A056954(n+1), A151716(n+1)]`
-/

namespace A377952.P3539378720482034763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056954 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151716 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377952.P3539378720482034763

/-!
# A377954: a(n) = n! * Sum_{k=0..n} binomial(k+2,n-k) / k!.

The programs for A377954, the canonical program `A377954.P6845263478863326430` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377954 has offset 0).

The definition of A377954 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377954.P6845263478863326430

`n!*∑{#}[n, C(#+2, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377954

/-- `n!*∑{#}[n, C(#+2, n-#)/#!]` -/
def P6845263478863326430.Spec : Prop :=
  ∀ n, P6845263478863326430.a n = (A377954 n : ℚ)

end A377954

/-! ## A377954.P233088075987795825

`A171895(A150777(n+1))`
-/

namespace A377954.P233088075987795825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171895 (A150777 (n + 1)).toNat

end

end A377954.P233088075987795825

namespace A377954

/-- `A171895(A150777(n+1))` -/
def P233088075987795825.Spec : Prop :=
  ∀ n, P233088075987795825.a n = A377954 n

end A377954

/-!
# A377955: a(n) = n! * Sum_{k=0..n} binomial(k+3,n-k) / k!.

The programs for A377955, the canonical program `A377955.P7554483488945359739` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377955 has offset 0).

The definition of A377955 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377955.P7554483488945359739

`n!*∑{#}[n, C(#+3, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377955

/-- `n!*∑{#}[n, C(#+3, n-#)/#!]` -/
def P7554483488945359739.Spec : Prop :=
  ∀ n, P7554483488945359739.a n = (A377955 n : ℚ)

end A377955

/-! ## A377955.P4842754751166182527

`∑[A256265(A052910(n))]`
-/

namespace A377955.P4842754751166182527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256265 (A052910 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377955.P4842754751166182527

namespace A377955

/-- `∑[A256265(A052910(n))]` -/
def P4842754751166182527.Spec : Prop :=
  ∀ n, P4842754751166182527.a n = A377955 n

end A377955

/-!
# A377956: a(n) = n! * Sum_{k=0..n} binomial(k+4,n-k) / k!.

The programs for A377956, the canonical program `A377956.P5448331334660402021` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377956 has offset 0).

The definition of A377956 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377956.P5448331334660402021

`n!*∑{#}[n, C(#+4, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377956

/-- `n!*∑{#}[n, C(#+4, n-#)/#!]` -/
def P5448331334660402021.Spec : Prop :=
  ∀ n, P5448331334660402021.a n = (A377956 n : ℚ)

end A377956

/-! ## A377956.P17833186297811538395

`A024811(A212166(2*n+1)+A001412(n))`
-/

namespace A377956.P17833186297811538395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024811 (A212166 (2 * n + 1) + A001412 n).toNat

end

end A377956.P17833186297811538395

namespace A377956

/-- `A024811(A212166(2*n+1)+A001412(n))` -/
def P17833186297811538395.Spec : Prop :=
  ∀ n, P17833186297811538395.a n = A377956 n

end A377956

/-!
# A377958: Expansion of e.g.f. exp(x - x^2)/(1 - x).

The programs for A377958, there is no canonical definition to state claims against.
-/

/-! ## A377958.P11776639327480675002

`A293604(n)+a(n-1)*n` with `a(0)=1`
-/

namespace A377958.P11776639327480675002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A293604 n + a (n - 1) * (n : ℤ)

end

end A377958.P11776639327480675002

/-! ## A377958.P9795217154109693953

`A291149(n*(2*n-1))+n`
-/

namespace A377958.P9795217154109693953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291149 ((n : ℤ) * ((2 * n : ℤ) - 1)).toNat + (n : ℤ)

end

end A377958.P9795217154109693953

/-!
# A377959: Expansion of e.g.f. exp(x - x^2)/(1 - x)^2.

The programs for A377959, there is no canonical definition to state claims against.
-/

/-! ## A377959.P12727753427618411897

`A001057(floor(Δ[e*n!])+1)+∑[n]`
-/

namespace A377959.P12727753427618411897
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp 1 * (Nat.factorial n : ℝ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (⌊f1 (n + 1) - f1 n⌋ + 1).toNat + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A377959.P12727753427618411897

/-! ## A377959.P10027332166576211718

`A008619(A001339(n))+∑[n]`
-/

namespace A377959.P10027332166576211718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A001339 n).toNat + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A377959.P10027332166576211718

/-!
# A377960: Expansion of e.g.f. exp(x - x^2)/(1 - x)^3.

The programs for A377960, there is no canonical definition to state claims against.
-/

/-! ## A377960.P866767850529215300

`A052928(A001339(n))+A002720(n)`
-/

namespace A377960.P866767850529215300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052928 (A001339 n).toNat + A002720 n

end

end A377960.P866767850529215300

/-!
# A377961: Lexicographically earliest sequence of distinct positive integers such that the successive digits of the odd and even bisections are pairwise distinct.

The programs for A377961, there is no canonical definition to state claims against.
-/

/-! ## A377961.P14032894177917012973

`A002033(Δ[A097876(n)])*A130571(n+1)`
-/

namespace A377961.P14032894177917012973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097876 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 (f1 (n + 1) - f1 n).toNat * A130571 (n + 1)

end

end A377961.P14032894177917012973

/-! ## A377961.P632701286612332715

`A130571(n+1)%A062294(A177907(n+1))`
-/

namespace A377961.P632701286612332715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A130571 (n + 1)) (A062294 (A177907 (n + 1)).toNat)

end

end A377961.P632701286612332715

/-! ## A377961.P18112609619513409532

`A130571(n+1)%A245824(n+3)`
-/

namespace A377961.P18112609619513409532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A130571 (n + 1)) (A245824 (n + 3))

end

end A377961.P18112609619513409532

/-! ## A377961.P12518398382941339826

`A002033(A151878(n))*A130571(n+1)`
-/

namespace A377961.P12518398382941339826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 (A151878 n).toNat * A130571 (n + 1)

end

end A377961.P12518398382941339826

/-! ## A377961.P1278144111285084144

`lcm(A057077(A376906(3*n+4)), A130571(n+1))`
-/

namespace A377961.P1278144111285084144
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A057077 (A376906 (3 * n + 4)).toNat) (A130571 (n + 1))

end

end A377961.P1278144111285084144

/-!
# A377963: Expansion of e.g.f. (1+x) * exp(x*(1+x)^2).

The programs for A377963, the canonical program `A377963.P15226023935025694717` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377963 has offset 0).

The definition of A377963 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377963.P15226023935025694717

`a(n-1)+(4*n-3)*a(n-2)+3*(n-2)*n*a(n-3)` with `a(0)=1, a(1)=2, a(2)=7`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377963

/-- `a(n-1)+(4*n-3)*a(n-2)+3*(n-2)*n*a(n-3)` -/
def P15226023935025694717.Spec : Prop :=
  ∀ n, P15226023935025694717.a n = A377963 n

theorem P15226023935025694717.correct : P15226023935025694717.Spec := by
  intro n
  simp only [A377963]

end A377963

/-!
# A377964: Expansion of e.g.f. (1+x) * exp(x*(1+x)^3).

The programs for A377964, there is no canonical definition to state claims against.
-/

/-! ## A377964.P7010034766285339845

`A285899(A149987(n))`
-/

namespace A377964.P7010034766285339845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285899 (A149987 n).toNat

end

end A377964.P7010034766285339845

/-!
# A377965: Expansion of e.g.f. (1+x)^2 * exp(x*(1+x)^2).

The programs for A377965, the canonical program `A377965.P16393211077844825082` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377965 has offset 0).

The definition of A377965 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377965.P16393211077844825082

`n!*∑{#}[n, C(2*#+2, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377965

/-- `n!*∑{#}[n, C(2*#+2, n-#)/#!]` -/
def P16393211077844825082.Spec : Prop :=
  ∀ n, P16393211077844825082.a n = (A377965 n : ℚ)

end A377965

/-!
# A377966: Expansion of e.g.f. (1+x)^2 * exp(x*(1+x)^3).

The programs for A377966, the canonical program `A377966.P6998231225889184586` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377966 has offset 0).

The definition of A377966 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377966.P6998231225889184586

`n!*∑{#}[n, C(3*#+2, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377966

/-- `n!*∑{#}[n, C(3*#+2, n-#)/#!]` -/
def P6998231225889184586.Spec : Prop :=
  ∀ n, P6998231225889184586.a n = (A377966 n : ℚ)

end A377966

/-!
# A377967: Expansion of e.g.f. (1+x)^3 * exp(x*(1+x)^3).

The programs for A377967, the canonical program `A377967.P9086044650459802812` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377967 has offset 0).

The definition of A377967 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377967.P9086044650459802812

`n!*∑{#}[n, C(3*#+3, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377967

/-- `n!*∑{#}[n, C(3*#+3, n-#)/#!]` -/
def P9086044650459802812.Spec : Prop :=
  ∀ n, P9086044650459802812.a n = (A377967 n : ℚ)

end A377967

/-!
# A377972: a(n) is the greatest i such that 2n-prime(i) is also a prime, where prime(i) is the i-th prime.

The programs for A377972, there is no canonical definition to state claims against.
-/

/-! ## A377972.P3520719129029698725

`A000720(A020482(n+2))`
-/

namespace A377972.P3520719129029698725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A020482 (n + 2)).toNat

end

end A377972.P3520719129029698725

/-! ## A377972.P1250169899191737820

`A324286(2*A020482(n+2))`
-/

namespace A377972.P1250169899191737820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324286 (2 * A020482 (n + 2)).toNat

end

end A377972.P1250169899191737820

/-! ## A377972.P6350725232531575626

`A378020(n+1)+A377758(n+2)`
-/

namespace A377972.P6350725232531575626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378020 (n + 1) + A377758 (n + 2)

end

end A377972.P6350725232531575626

/-! ## A377972.P17372305483996778915

`A003963(A020482(2+n))`
-/

namespace A377972.P17372305483996778915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A020482 (2 + n)).toNat

end

end A377972.P17372305483996778915

/-! ## A377972.P8547130476325664251

`A036234(A020482(n+2)-1)`
-/

namespace A377972.P8547130476325664251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A020482 (n + 2) - 1).toNat

end

end A377972.P8547130476325664251

/-! ## A377972.P9526060826950185929

`A056172(2*A020482(n+2))`
-/

namespace A377972.P9526060826950185929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056172 (2 * A020482 (n + 2)).toNat

end

end A377972.P9526060826950185929

/-! ## A377972.P16361580653889813274

`A061395(A073046(n+2))`
-/

namespace A377972.P16361580653889813274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A073046 (n + 2)).toNat

end

end A377972.P16361580653889813274

/-! ## A377972.P12766850168538563002

`A066328(A020482(n+2)²)`
-/

namespace A377972.P12766850168538563002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066328 (A020482 (n + 2) ^ 2).toNat

end

end A377972.P12766850168538563002

/-! ## A377972.P10281594985370406805

`A334201(A020482(n+2)²)`
-/

namespace A377972.P10281594985370406805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334201 (A020482 (n + 2) ^ 2).toNat

end

end A377972.P10281594985370406805

/-!
# A377978: Total number of coronal tilings for a width one length n straight polyiamond with the T2 triangle.

The programs for A377978, there is no canonical definition to state claims against.
-/

/-! ## A377978.P5691198603337487874

`a(n-4)` with `a(0)=2, a(1)=2, a(2)=6, a(3)=11, a(4)=6`
-/

namespace A377978.P5691198603337487874
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 6, 11, 6] fun n a =>
  a (n - 4)

end

end A377978.P5691198603337487874

/-! ## A377978.P12027465648281712406

`A222423(gcd(2, ∏{p}[n, #])+4^val(n+1, 4))`
-/

namespace A377978.P12027465648281712406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222423 (Nat.gcd 2 (∏ p ∈ Nat.primeFactors (f1 n), p) + 4 ^ SequenceMachineLib.valuation (n + 1) 4)

end

end A377978.P12027465648281712406

/-! ## A377978.P5116732395930013084

`A007684(A324504(n+1))`
-/

namespace A377978.P5116732395930013084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007684 (A324504 (n + 1)).toNat

end

end A377978.P5116732395930013084

/-! ## A377978.P4053496541459993505

`A098167(A324504(n+1)+1)`
-/

namespace A377978.P4053496541459993505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098167 (A324504 (n + 1) + 1).toNat

end

end A377978.P4053496541459993505

/-! ## A377978.P2962794837893998835

`A038107(2*A324504(n+1))`
-/

namespace A377978.P2962794837893998835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038107 (2 * A324504 (n + 1)).toNat

end

end A377978.P2962794837893998835

/-!
# A377979: List of exponents in the expansion of (1 - q)*Sum_{n >= 0} q^(2*n*(n+1))*Product_{k >= 2*n+1} 1 - q^k.

The programs for A377979, the canonical program `A377979.P9064348869890250109` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377979 has offset 1).

The definition of A377979 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377979.P9064348869890250109

`ogf((x+2x^2-x^3-2x^4+2x^5+3x^6-2x^7-x^8+x^9)/(1-x-2x^2+2x^3+2x^4-2x^5-2x^6+2x^7+x^8-x^9))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377979

/-- `ogf((x+2x^2-x^3-2x^4+2x^5+3x^6-2x^7-x^8+x^9)/(1-x-2x^2+2x^3+2x^4-2x^5-2x^6+2x^7+x^8-x^9))` -/
def P9064348869890250109.Spec : Prop :=
  ∀ n, P9064348869890250109.a n = A377979 (n + 1)

theorem P9064348869890250109.correct : P9064348869890250109.Spec := by
  intro n
  simp only [A377979, Nat.add_sub_cancel]

end A377979

/-! ## A377979.P6717407946838298593

`floor(∑[gcd(n+1, A067392(n+1))]/2)`
-/

namespace A377979.P6717407946838298593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A067392 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2⌋

end

end A377979.P6717407946838298593

namespace A377979

/-- `floor(∑[gcd(n+1, A067392(n+1))]/2)` -/
def P6717407946838298593.Spec : Prop :=
  ∀ n, P6717407946838298593.a n = A377979 (n + 1)

end A377979

/-! ## A377979.P7080257391251934501

`ceil(ceil(A135370(n+1)/2)/2)%(n+1)²`
-/

namespace A377979.P7080257391251934501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈(⌈(A135370 (n + 1) : ℚ) / 2⌉ : ℚ) / 2⌉ ((n + 1) ^ 2 : ℤ)

end

end A377979.P7080257391251934501

namespace A377979

/-- `ceil(ceil(A135370(n+1)/2)/2)%(n+1)²` -/
def P7080257391251934501.Spec : Prop :=
  ∀ n, P7080257391251934501.a n = A377979 (n + 1)

end A377979

/-! ## A377979.P4607157067425784124

`floor((∑[C(A111701(n+1), n)+n+1]+1)/4)`
-/

namespace A377979.P4607157067425784124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A111701 (n + 1)).toNat n + n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℚ) / 4⌋

end

end A377979.P4607157067425784124

namespace A377979

/-- `floor((∑[C(A111701(n+1), n)+n+1]+1)/4)` -/
def P4607157067425784124.Spec : Prop :=
  ∀ n, P4607157067425784124.a n = A377979 (n + 1)

end A377979

/-! ## A377979.P9114817272017840403

`∪[A340648(n), A387355(n)]`
-/

namespace A377979.P9114817272017840403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340648 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387355 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377979.P9114817272017840403

namespace A377979

/-- `∪[A340648(n), A387355(n)]` -/
def P9114817272017840403.Spec : Prop :=
  ∀ n, (P9114817272017840403.a n : ℤ) = A377979 (n + 1)

end A377979

/-! ## A377979.P16324704202236922121

`record[A162609(n+1)-ceil(abs((1-n)/2))]`
-/

namespace A377979.P16324704202236922121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162609 (n + 1) - ⌈|(1 - (n : ℤ) : ℚ) / 2|⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377979.P16324704202236922121

namespace A377979

/-- `record[A162609(n+1)-ceil(abs((1-n)/2))]` -/
def P16324704202236922121.Spec : Prop :=
  ∀ n, P16324704202236922121.a n = A377979 (n + 1)

end A377979

/-! ## A377979.P14613100217340061331

`record[lcm(ceil(n/2), A010815(n))]`
-/

namespace A377979.P14613100217340061331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ⌈(n : ℚ) / 2⌉ (A010815 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377979.P14613100217340061331

namespace A377979

/-- `record[lcm(ceil(n/2), A010815(n))]` -/
def P14613100217340061331.Spec : Prop :=
  ∀ n, (P14613100217340061331.a n : ℤ) = A377979 (n + 1)

end A377979

/-! ## A377979.P4048219432984547553

`record[A110654(lcm(n, A010815(n)))]`
-/

namespace A377979.P4048219432984547553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (Int.lcm (n : ℤ) (A010815 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377979.P4048219432984547553

namespace A377979

/-- `record[A110654(lcm(n, A010815(n)))]` -/
def P4048219432984547553.Spec : Prop :=
  ∀ n, P4048219432984547553.a n = A377979 (n + 1)

end A377979

/-! ## A377979.P13308759285614736009

`record[A307985(∑[n+1])]`
-/

namespace A377979.P13308759285614736009
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307985 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377979.P13308759285614736009

namespace A377979

/-- `record[A307985(∑[n+1])]` -/
def P13308759285614736009.Spec : Prop :=
  ∀ n, P13308759285614736009.a n = A377979 (n + 1)

end A377979

/-! ## A377979.P11493150764440508068

`A354856(A152749(n+1))`
-/

namespace A377979.P11493150764440508068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354856 (A152749 (n + 1)).toNat

end

end A377979.P11493150764440508068

namespace A377979

/-- `A354856(A152749(n+1))` -/
def P11493150764440508068.Spec : Prop :=
  ∀ n, P11493150764440508068.a n = A377979 (n + 1)

end A377979

/-!
# A377982: a(n) is the number of terms of A048103 (numbers with no p^p divisors) less than or equal to n.

The programs for A377982, the canonical program `A377982.P672932525676510042` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377982 has offset 0).

The definition of A377982 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377982.P672932525676510042

`∑[A359550(n)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A377982

/-- `∑[A359550(n)]` -/
def P672932525676510042.Spec : Prop :=
  ∀ n, P672932525676510042.a n = A377982 n

theorem P672932525676510042.correct : P672932525676510042.Spec := by
  intro n
  simp only [A377982]

end A377982

/-! ## A377982.P1779647868173006077

`fp[A048103(n+1)]`
-/

namespace A377982.P1779647868173006077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048103 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A377982.P1779647868173006077

namespace A377982

/-- `fp[A048103(n+1)]` -/
def P1779647868173006077.Spec : Prop :=
  ∀ n, (P1779647868173006077.a n : ℤ) = A377982 n

end A377982

/-! ## A377982.P17478990704079718581

`∑[char[A048103(1+n)]]`
-/

namespace A377982.P17478990704079718581
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048103 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377982.P17478990704079718581

namespace A377982

/-- `∑[char[A048103(1+n)]]` -/
def P17478990704079718581.Spec : Prop :=
  ∀ n, (P17478990704079718581.a n : ℤ) = A377982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17478990704079718581.correct : P17478990704079718581.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377982] [A377982.P17478990704079718581.f2, A377982.P17478990704079718581.f1, A377982.P17478990704079718581.a, A377982.P672932525676510042.f1, A377982.P672932525676510042.a] [A048103, A048103.P2857780871573492135.f1, A048103.P2857780871573492135.f2, A048103.P2857780871573492135.a, A359550, A359550.P1451044257242192332.f1, A359550.P1451044257242192332.a, A342007, A342007.P16795966861758960750.f1, A342007.P16795966861758960750.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a]

end A377982

/-! ## A377982.P7970870088635180098

`∑[char[A327937(1+n)]]`
-/

namespace A377982.P7970870088635180098
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327937 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377982.P7970870088635180098

namespace A377982

/-- `∑[char[A327937(1+n)]]` -/
def P7970870088635180098.Spec : Prop :=
  ∀ n, (P7970870088635180098.a n : ℤ) = A377982 n

end A377982

/-! ## A377982.P1444272613913981157

`∑[char[A327938(1+n)]]`
-/

namespace A377982.P1444272613913981157
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327938 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377982.P1444272613913981157

namespace A377982

/-- `∑[char[A327938(1+n)]]` -/
def P1444272613913981157.Spec : Prop :=
  ∀ n, (P1444272613913981157.a n : ℤ) = A377982 n

end A377982

/-! ## A377982.P18304273419909424624

`fp[record[A392879(n+1)]]`
-/

namespace A377982.P18304273419909424624
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392879 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A377982.P18304273419909424624

namespace A377982

/-- `fp[record[A392879(n+1)]]` -/
def P18304273419909424624.Spec : Prop :=
  ∀ n, (P18304273419909424624.a n : ℤ) = A377982 n

end A377982

/-! ## A377982.P13031328587972386636

`∑[char[A389455(n+1)]]`
-/

namespace A377982.P13031328587972386636
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389455 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377982.P13031328587972386636

namespace A377982

/-- `∑[char[A389455(n+1)]]` -/
def P13031328587972386636.Spec : Prop :=
  ∀ n, (P13031328587972386636.a n : ℤ) = A377982 n

end A377982

/-! ## A377982.P14446675515463139794

`∑[char[A392878(n+1)]]`
-/

namespace A377982.P14446675515463139794
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392878 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377982.P14446675515463139794

namespace A377982

/-- `∑[char[A392878(n+1)]]` -/
def P14446675515463139794.Spec : Prop :=
  ∀ n, (P14446675515463139794.a n : ℤ) = A377982 n

end A377982

/-!
# A377983: a(n) is the number of terms in the range of A276087 that are <= n, where A276087(n) = A276086(A276086(n)) [the twofold application of the primorial base exp-function].

The programs for A377983, the canonical program `A377983.P4142556611806405046` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377983 has offset 0).

The definition of A377983 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377983.P4142556611806405046

`fp[A377871(n+1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A377983

/-- `fp[A377871(n+1)]` -/
def P4142556611806405046.Spec : Prop :=
  ∀ n, (P4142556611806405046.a n : ℤ) = A377983 n

theorem P4142556611806405046.correct : P4142556611806405046.Spec := by
  intro n
  simp only [A377983]

end A377983

/-! ## A377983.P15780409623586019362

`∑[char[A377871(1+n)]]`
-/

namespace A377983.P15780409623586019362
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377871 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377983.P15780409623586019362

namespace A377983

/-- `∑[char[A377871(1+n)]]` -/
def P15780409623586019362.Spec : Prop :=
  ∀ n, (P15780409623586019362.a n : ℤ) = A377983 n

end A377983

/-! ## A377983.P7664720245249960146

`A377870(n)+a(n-1)` with `a(0)=0`
-/

namespace A377983.P7664720245249960146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A377870 n + a (n - 1)

end

end A377983.P7664720245249960146

namespace A377983

/-- `A377870(n)+a(n-1)` -/
def P7664720245249960146.Spec : Prop :=
  ∀ n, P7664720245249960146.a n = A377983 n

end A377983

/-! ## A377983.P18264563736073956886

`∑[A377870(A028310(n))]`
-/

namespace A377983.P18264563736073956886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377870 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377983.P18264563736073956886

namespace A377983

/-- `∑[A377870(A028310(n))]` -/
def P18264563736073956886.Spec : Prop :=
  ∀ n, P18264563736073956886.a n = A377983 n

end A377983

/-! ## A377983.P2098548995072703701

`∑[A377870(n+1)]-A377870(n+1)`
-/

namespace A377983.P2098548995072703701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377870 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A377870 (n + 1)

end

end A377983.P2098548995072703701

namespace A377983

/-- `∑[A377870(n+1)]-A377870(n+1)` -/
def P2098548995072703701.Spec : Prop :=
  ∀ n, P2098548995072703701.a n = A377983 n

end A377983

/-!
# A377984: a(n) = 2*sigma(n) - A003961(n), where sigma is the sum of divisors function and A003961 is fully multiplicative function with a(prime(i)) = prime(i+1).

The programs for A377984, the canonical program `A377984.P6847932780309628605` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377984 has offset 1).

The definition of A377984 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*A000203(n+1)-A003961(n+1)` (program `A377984.P6847932780309628605`, by `A377984.P6847932780309628605.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A377984.P6847932780309628605

`2*A000203(n+1)-A003961(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A377984

/-- `2*A000203(n+1)-A003961(n+1)` -/
def P6847932780309628605.Spec : Prop :=
  ∀ n, P6847932780309628605.a n = A377984 (n + 1)

theorem P6847932780309628605.correct : P6847932780309628605.Spec := by
  intro n
  simp only [A377984, Nat.add_sub_cancel]

end A377984

/-! ## A377984.P14056579528243482988

`∑{d}[n+1, A377985(#)]`
-/

namespace A377984.P14056579528243482988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A377985 d

end

end A377984.P14056579528243482988

namespace A377984

/-- `∑{d}[n+1, A377985(#)]` -/
def P14056579528243482988.Spec : Prop :=
  ∀ n, P14056579528243482988.a n = A377984 (n + 1)

end A377984

/-! ## A377984.P14787034052063898831

`1+2*A378751(n+1)`
-/

namespace A377984.P14787034052063898831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A378751 (n + 1)

end

end A377984.P14787034052063898831

namespace A377984

/-- `1+2*A378751(n+1)` -/
def P14787034052063898831.Spec : Prop :=
  ∀ n, P14787034052063898831.a n = A377984 (n + 1)

end A377984

/-! ## A377984.P26696519043117569

`∑{d}[n+1, #]-A286385(n+1)`
-/

namespace A377984.P26696519043117569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A286385 (n + 1)

end

end A377984.P26696519043117569

namespace A377984

/-- `∑{d}[n+1, #]-A286385(n+1)` -/
def P26696519043117569.Spec : Prop :=
  ∀ n, P26696519043117569.a n = A377984 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P26696519043117569.correct : P26696519043117569.Spec := by
  intro n
  simp only [A377984, Nat.add_sub_cancel, A377984.P26696519043117569.f1, A377984.P26696519043117569.a, A377984.P6847932780309628605.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A286385, A286385.P7583078268767377745.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377984

/-! ## A377984.P3564021880016663330

`2*(1+n-A378747(n+1))+1`
-/

namespace A377984.P3564021880016663330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((1 + n : ℤ) - A378747 (n + 1)) + 1

end

end A377984.P3564021880016663330

namespace A377984

/-- `2*(1+n-A378747(n+1))+1` -/
def P3564021880016663330.Spec : Prop :=
  ∀ n, P3564021880016663330.a n = A377984 (n + 1)

end A377984

/-! ## A377984.P2891206817731628220

`∑{d}[1+n, 2*#]-A003961(n+1)`
-/

namespace A377984.P2891206817731628220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), 2 * d : ℕ) : ℤ) - A003961 (n + 1)

end

end A377984.P2891206817731628220

namespace A377984

/-- `∑{d}[1+n, 2*#]-A003961(n+1)` -/
def P2891206817731628220.Spec : Prop :=
  ∀ n, P2891206817731628220.a n = A377984 (n + 1)

end A377984

/-! ## A377984.P7677095437938167373

`A002659(n+1)-A253885(n)`
-/

namespace A377984.P7677095437938167373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002659 (n + 1) - A253885 n

end

end A377984.P7677095437938167373

namespace A377984

/-- `A002659(n+1)-A253885(n)` -/
def P7677095437938167373.Spec : Prop :=
  ∀ n, P7677095437938167373.a n = A377984 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7677095437938167373.correct : P7677095437938167373.Spec := by
  intro n
  simp only [A377984, Nat.add_sub_cancel, A377984.P7677095437938167373.a, A377984.P6847932780309628605.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A002659, A002659.P8948138163684764047.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A253885, A253885.P1125485714523403060.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377984

/-! ## A377984.P2695679825082029788

`A378752(n+1)+A336851(n+1)`
-/

namespace A377984.P2695679825082029788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378752 (n + 1) + A336851 (n + 1)

end

end A377984.P2695679825082029788

namespace A377984

/-- `A378752(n+1)+A336851(n+1)` -/
def P2695679825082029788.Spec : Prop :=
  ∀ n, P2695679825082029788.a n = A377984 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2695679825082029788.correct : P2695679825082029788.Spec := by
  intro n
  simp only [A377984, Nat.add_sub_cancel, A377984.P2695679825082029788.a, A377984.P6847932780309628605.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A336851, A336851.P12982912948484651023.a, A378752, A378752.P11355063342536478967.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377984

/-! ## A377984.P3876427714069781334

`A074400(n+1)-A003961(n+1)`
-/

namespace A377984.P3876427714069781334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074400 (n + 1) - A003961 (n + 1)

end

end A377984.P3876427714069781334

namespace A377984

/-- `A074400(n+1)-A003961(n+1)` -/
def P3876427714069781334.Spec : Prop :=
  ∀ n, P3876427714069781334.a n = A377984 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3876427714069781334.correct : P3876427714069781334.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377984] [A377984.P3876427714069781334.a, A377984.P6847932780309628605.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A074400, A074400.P16312391460013478761.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a]

end A377984

/-! ## A377984.P14305847100077412857

`A000203(n+1)-A286385(n+1)`
-/

namespace A377984.P14305847100077412857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A286385 (n + 1)

end

end A377984.P14305847100077412857

namespace A377984

/-- `A000203(n+1)-A286385(n+1)` -/
def P14305847100077412857.Spec : Prop :=
  ∀ n, P14305847100077412857.a n = A377984 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14305847100077412857.correct : P14305847100077412857.Spec := by
  intro n
  simp only [A377984, Nat.add_sub_cancel, A377984.P14305847100077412857.a, A377984.P6847932780309628605.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A286385, A286385.P7583078268767377745.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377984

/-! ## A377984.P5576590727261905227

`A091818(n+1)-A252748(n+1)`
-/

namespace A377984.P5576590727261905227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091818 (n + 1) - A252748 (n + 1)

end

end A377984.P5576590727261905227

namespace A377984

/-- `A091818(n+1)-A252748(n+1)` -/
def P5576590727261905227.Spec : Prop :=
  ∀ n, P5576590727261905227.a n = A377984 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5576590727261905227.correct : P5576590727261905227.Spec := by
  intro n
  simp only [A377984, Nat.add_sub_cancel, A377984.P5576590727261905227.a, A377984.P6847932780309628605.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A091818, A091818.P1536144604709334989.a, A252748, A252748.P2216043875100614995.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001065, A001065.P4097147489331274860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377984

/-! ## A377984.P5840721244231668504

`A002659(n+1)+1-A003961(n+1)`
-/

namespace A377984.P5840721244231668504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002659 (n + 1) + (1 - A003961 (n + 1))

end

end A377984.P5840721244231668504

namespace A377984

/-- `A002659(n+1)+1-A003961(n+1)` -/
def P5840721244231668504.Spec : Prop :=
  ∀ n, P5840721244231668504.a n = A377984 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5840721244231668504.correct : P5840721244231668504.Spec := by
  intro n
  simp only [A377984, Nat.add_sub_cancel, A377984.P5840721244231668504.a, A377984.P6847932780309628605.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A002659, A002659.P8948138163684764047.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377984

/-! ## A377984.P257536567092425378

`A088580(n+1)-(A286385(n+1)+1)`
-/

namespace A377984.P257536567092425378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - (A286385 (n + 1) + 1)

end

end A377984.P257536567092425378

namespace A377984

/-- `A088580(n+1)-(A286385(n+1)+1)` -/
def P257536567092425378.Spec : Prop :=
  ∀ n, P257536567092425378.a n = A377984 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P257536567092425378.correct : P257536567092425378.Spec := by
  intro n
  simp only [A377984, Nat.add_sub_cancel, A377984.P257536567092425378.a, A377984.P6847932780309628605.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A088580, A088580.P3089093194242277422.a, A286385, A286385.P7583078268767377745.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377984

/-! ## A377984.P10220960913229156923

`A294015(n+1)-(A252748(n+1)+1)`
-/

namespace A377984.P10220960913229156923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294015 (n + 1) - (A252748 (n + 1) + 1)

end

end A377984.P10220960913229156923

namespace A377984

/-- `A294015(n+1)-(A252748(n+1)+1)` -/
def P10220960913229156923.Spec : Prop :=
  ∀ n, P10220960913229156923.a n = A377984 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10220960913229156923.correct : P10220960913229156923.Spec := by
  intro n
  simp only [A377984, Nat.add_sub_cancel, A377984.P10220960913229156923.a, A377984.P6847932780309628605.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A252748, A252748.P2216043875100614995.a, A294015, A294015.P9060703257274913068.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A091818, A091818.P1536144604709334989.a, A001065, A001065.P4097147489331274860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377984

/-! ## A377984.P9644233266610551104

`2*A001065(n+1)-A252748(n+1)`
-/

namespace A377984.P9644233266610551104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001065 (n + 1) - A252748 (n + 1)

end

end A377984.P9644233266610551104

namespace A377984

/-- `2*A001065(n+1)-A252748(n+1)` -/
def P9644233266610551104.Spec : Prop :=
  ∀ n, P9644233266610551104.a n = A377984 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9644233266610551104.correct : P9644233266610551104.Spec := by
  intro n
  simp only [A377984, Nat.add_sub_cancel, A377984.P9644233266610551104.a, A377984.P6847932780309628605.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A252748, A252748.P2216043875100614995.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377984

/-! ## A377984.P3927573482955830625

`A003961(n+1)-2*A286385(n+1)`
-/

namespace A377984.P3927573482955830625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (n + 1) - 2 * A286385 (n + 1)

end

end A377984.P3927573482955830625

namespace A377984

/-- `A003961(n+1)-2*A286385(n+1)` -/
def P3927573482955830625.Spec : Prop :=
  ∀ n, P3927573482955830625.a n = A377984 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3927573482955830625.correct : P3927573482955830625.Spec := by
  intro n
  simp only [A377984, Nat.add_sub_cancel, A377984.P3927573482955830625.a, A377984.P6847932780309628605.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A286385, A286385.P7583078268767377745.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377984

/-! ## A377984.P8352322063286668072

`A003973(n+1)+A378752(n+1)-A003961(n+1)`
-/

namespace A377984.P8352322063286668072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003973 (n + 1) + (A378752 (n + 1) - A003961 (n + 1))

end

end A377984.P8352322063286668072

namespace A377984

/-- `A003973(n+1)+A378752(n+1)-A003961(n+1)` -/
def P8352322063286668072.Spec : Prop :=
  ∀ n, P8352322063286668072.a n = A377984 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8352322063286668072.correct : P8352322063286668072.Spec := by
  intro n
  simp only [A377984, Nat.add_sub_cancel, A377984.P8352322063286668072.a, A377984.P6847932780309628605.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A003973, A003973.P4846480468008244812.a, A378752, A378752.P11355063342536478967.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377984

/-! ## A377984.P661527658335877931

`A000203(n+1)-(A346473(n+1)+A280692(n+1))`
-/

namespace A377984.P661527658335877931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - (A346473 (n + 1) + A280692 (n + 1))

end

end A377984.P661527658335877931

namespace A377984

/-- `A000203(n+1)-(A346473(n+1)+A280692(n+1))` -/
def P661527658335877931.Spec : Prop :=
  ∀ n, P661527658335877931.a n = A377984 (n + 1)

end A377984

/-! ## A377984.P4078649327636057569

`A003415(n+1)+A343224(n+1)-A286385(n+1)`
-/

namespace A377984.P4078649327636057569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (n + 1) + (A343224 (n + 1) - A286385 (n + 1))

end

end A377984.P4078649327636057569

namespace A377984

/-- `A003415(n+1)+A343224(n+1)-A286385(n+1)` -/
def P4078649327636057569.Spec : Prop :=
  ∀ n, P4078649327636057569.a n = A377984 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4078649327636057569.correct : P4078649327636057569.Spec := by
  intro n
  simp only [A377984, Nat.add_sub_cancel, A377984.P4078649327636057569.a, A377984.P6847932780309628605.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A286385, A286385.P7583078268767377745.a, A343224, A343224.P18101851413978261599.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377984

/-! ## A377984.P11812146522625181864

`A000203(n+1)+A336851(n+1)-A336852(n+1)`
-/

namespace A377984.P11812146522625181864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (A336851 (n + 1) - A336852 (n + 1))

end

end A377984.P11812146522625181864

namespace A377984

/-- `A000203(n+1)+A336851(n+1)-A336852(n+1)` -/
def P11812146522625181864.Spec : Prop :=
  ∀ n, P11812146522625181864.a n = A377984 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11812146522625181864.correct : P11812146522625181864.Spec := by
  intro n
  simp only [A377984, Nat.add_sub_cancel, A377984.P11812146522625181864.a, A377984.P6847932780309628605.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A336851, A336851.P12982912948484651023.a, A336852, A336852.P16576241349635200560.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377984

/-!
# A377985: a(n) = 2*n - phi(A003961(n)), where phi is Euler totient function and A003961 is fully multiplicative function with a(prime(i)) = prime(i+1).

The programs for A377985, the canonical program `A377985.P6249672595049724567` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377985 has offset 1).

The definition of A377985 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n+1)-A000010(A003961(n+1))` (program `A377985.P6249672595049724567`, by `A377985.P6249672595049724567.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A377985.P9265041929129517675

`2*(n+1)-A003972(n+1)`
-/

namespace A377985.P9265041929129517675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A003972 (n + 1)

end

end A377985.P9265041929129517675

namespace A377985

/-- `2*(n+1)-A003972(n+1)` -/
def P9265041929129517675.Spec : Prop :=
  ∀ n, P9265041929129517675.a n = A377985 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9265041929129517675.correct : P9265041929129517675.Spec := by
  sequence_tactic Tactics.offset_window_closers [A377985] [A377985.P9265041929129517675.a, A377985.P6249672595049724567.a] []

end A377985

/-! ## A377985.P14925899182237250714

`∑{d}[n+1, A008683((n+1)/#)*A377984(#)]`
-/

namespace A377985.P14925899182237250714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A377984 d

end

end A377985.P14925899182237250714

namespace A377985

/-- `∑{d}[n+1, A008683((n+1)/#)*A377984(#)]` -/
def P14925899182237250714.Spec : Prop :=
  ∀ n, P14925899182237250714.a n = A377985 (n + 1)

end A377985

/-! ## A377985.P6249672595049724567

`2*(n+1)-A000010(A003961(n+1))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A377985

/-- `2*(n+1)-A000010(A003961(n+1))` -/
def P6249672595049724567.Spec : Prop :=
  ∀ n, P6249672595049724567.a n = A377985 (n + 1)

theorem P6249672595049724567.correct : P6249672595049724567.Spec := by
  intro n
  simp only [A377985, Nat.add_sub_cancel]

end A377985

/-! ## A377985.P3718043720011828301

`1-A337549(n+1)+n`
-/

namespace A377985.P3718043720011828301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A337549 (n + 1) + (n : ℤ)

end

end A377985.P3718043720011828301

namespace A377985

/-- `1-A337549(n+1)+n` -/
def P3718043720011828301.Spec : Prop :=
  ∀ n, P3718043720011828301.a n = A377985 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3718043720011828301.correct : P3718043720011828301.Spec := by
  intro n
  simp only [A377985, Nat.add_sub_cancel, A377985.P3718043720011828301.a, A377985.P6249672595049724567.a, A000010, A000010.P4673923239450215316.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A337549, A337549.P3151164375738502961.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A003557, A003557.P6364735403900941810.a, A003972, A003972.P2423200350467876597.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377985

/-! ## A377985.P17890315795534226232

`1-∑{d}[n+1, A346249(#)]+n`
-/

namespace A377985.P17890315795534226232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ d ∈ Nat.divisors (f1 n), A346249 d + (n : ℤ)

end

end A377985.P17890315795534226232

namespace A377985

/-- `1-∑{d}[n+1, A346249(#)]+n` -/
def P17890315795534226232.Spec : Prop :=
  ∀ n, P17890315795534226232.a n = A377985 (n + 1)

end A377985

/-! ## A377985.P1469181809287792263

`A053158(n+1)-A347100(n+1)`
-/

namespace A377985.P1469181809287792263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053158 (n + 1) - A347100 (n + 1)

end

end A377985.P1469181809287792263

namespace A377985

/-- `A053158(n+1)-A347100(n+1)` -/
def P1469181809287792263.Spec : Prop :=
  ∀ n, P1469181809287792263.a n = A377985 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1469181809287792263.correct : P1469181809287792263.Spec := by
  intro n
  simp only [A377985, Nat.add_sub_cancel, A377985.P1469181809287792263.a, A377985.P6249672595049724567.a, A000010, A000010.P4673923239450215316.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A053158, A053158.P11533641159092355549.a, A347100, A347100.P3607054361798720330.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377985

/-! ## A377985.P6251384425779316913

`2*A051953(n+1)-A349754(n+1)`
-/

namespace A377985.P6251384425779316913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051953 (n + 1) - A349754 (n + 1)

end

end A377985.P6251384425779316913

namespace A377985

/-- `2*A051953(n+1)-A349754(n+1)` -/
def P6251384425779316913.Spec : Prop :=
  ∀ n, P6251384425779316913.a n = A377985 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6251384425779316913.correct : P6251384425779316913.Spec := by
  intro n
  simp only [A377985, Nat.add_sub_cancel, A377985.P6251384425779316913.a, A377985.P6249672595049724567.a, A000010, A000010.P4673923239450215316.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A051953, A051953.P11179276897610979764.a, A349754, A349754.P17371990951714144222.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377985

/-! ## A377985.P7453764456722758316

`A003961(n+1)-(A252748(n+1)+A003972(n+1))`
-/

namespace A377985.P7453764456722758316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (n + 1) - (A252748 (n + 1) + A003972 (n + 1))

end

end A377985.P7453764456722758316

namespace A377985

/-- `A003961(n+1)-(A252748(n+1)+A003972(n+1))` -/
def P7453764456722758316.Spec : Prop :=
  ∀ n, P7453764456722758316.a n = A377985 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7453764456722758316.correct : P7453764456722758316.Spec := by
  intro n
  simp only [A377985, Nat.add_sub_cancel, A377985.P7453764456722758316.a, A377985.P6249672595049724567.a, A000010, A000010.P4673923239450215316.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A003972, A003972.P2423200350467876597.a, A252748, A252748.P2216043875100614995.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377985

/-! ## A377985.P13920552653853003990

`A347136(n+1)-(A347121(n+1)+A003972(n+1))`
-/

namespace A377985.P13920552653853003990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347136 (n + 1) - (A347121 (n + 1) + A003972 (n + 1))

end

end A377985.P13920552653853003990

namespace A377985

/-- `A347136(n+1)-(A347121(n+1)+A003972(n+1))` -/
def P13920552653853003990.Spec : Prop :=
  ∀ n, P13920552653853003990.a n = A377985 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13920552653853003990.correct : P13920552653853003990.Spec := by
  intro n
  simp only [A377985, Nat.add_sub_cancel, A377985.P13920552653853003990.a, A377985.P6249672595049724567.a, A000010, A000010.P4673923239450215316.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A003972, A003972.P2423200350467876597.a, A347121, A347121.P10777423432329443113.a, A347136, A347136.P16490261635518515868.f1, A347136.P16490261635518515868.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377985

/-!
# A377988: a(n) = A359550(A003415(A276085(n))), where A359550 is multiplicative with a(p^e) = 1 if p > e, otherwise 0, A003415 is the arithmetic derivative, and A276085 is fully additive with a(p) = p#/p.

The programs for A377988, there is no canonical definition to state claims against.
-/

/-! ## A377988.P1164054141645643192

`Δ[fp[A377989(n+1)]]`
-/

namespace A377988.P1164054141645643192
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377989 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377988.P1164054141645643192

/-! ## A377988.P688534729710348348

`A008683(gcd(A234898(3*n+2), A373842(n+1)))`
-/

namespace A377988.P688534729710348348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (Int.gcd (A234898 (3 * n + 2)) (A373842 (n + 1)))

end

end A377988.P688534729710348348

/-! ## A377988.P3652302526931098746

`A377868(n+1)*A377868(A334352(n+2))`
-/

namespace A377988.P3652302526931098746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377868 (n + 1) * A377868 (A334352 (n + 2)).toNat

end

end A377988.P3652302526931098746

/-! ## A377988.P17347199217922096734

`and(A046888(n+1), A377868(n+1))`
-/

namespace A377988.P17347199217922096734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A046888 (n + 1)) (A377868 (n + 1))

end

end A377988.P17347199217922096734

/-! ## A377988.P7349992301784135405

`and(A046888(n+1), A377874(n+1))`
-/

namespace A377988.P7349992301784135405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A046888 (n + 1)) (A377874 (n + 1))

end

end A377988.P7349992301784135405

/-!
# A377989: Numbers k such that A003415(A276085(k)) has no p^p-factors, where A003415 is the arithmetic derivative, and A276085 is fully additive with a(p) = p#/p.

The programs for A377989, there is no canonical definition to state claims against.
-/

/-! ## A377989.P17845187790436453281

`lt[0, A377988(n+1)]+1`
-/

namespace A377989.P17845187790436453281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377988 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A377989.P17845187790436453281

/-! ## A377989.P3321307317584548140

`eq[1, A377988(1+n)]+1`
-/

namespace A377989.P3321307317584548140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377988 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377989.P3321307317584548140

/-! ## A377989.P12448480040381624944

`eq[1, A377988(A028310(n))]`
-/

namespace A377989.P12448480040381624944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377988 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377989.P12448480040381624944

/-! ## A377989.P6075940890676052551

`filter[A100727(n), A377988(#)]`
-/

namespace A377989.P6075940890676052551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100727 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377988 (f1 j).toNat = 1) n)

end

end A377989.P6075940890676052551

/-! ## A377989.P13157556651114261193

`filter[A152271(n), A377988(#)]`
-/

namespace A377989.P13157556651114261193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377988 (f1 j).toNat = 1) n)

end

end A377989.P13157556651114261193

/-! ## A377989.P14269821839426509159

`filter[A158416(n), A377988(#)]`
-/

namespace A377989.P14269821839426509159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377988 (f1 j).toNat = 1) n)

end

end A377989.P14269821839426509159

/-! ## A377989.P8526265971717753117

`filter[A344180(n), A377988(#)]`
-/

namespace A377989.P8526265971717753117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377988 (f1 j).toNat = 1) n)

end

end A377989.P8526265971717753117

/-! ## A377989.P4569592027102560319

`eq[1, A377988(A233583(n+1))]`
-/

namespace A377989.P4569592027102560319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377988 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377989.P4569592027102560319

/-! ## A377989.P2158523222969896613

`filter[A092942(n+1), A377988(#)]`
-/

namespace A377989.P2158523222969896613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377988 (f1 j).toNat = 1) n)

end

end A377989.P2158523222969896613

/-! ## A377989.P4710834801455446270

`filter[A133622(n+1), A377988(#)]`
-/

namespace A377989.P4710834801455446270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377988 (f1 j).toNat = 1) n)

end

end A377989.P4710834801455446270

/-! ## A377989.P13965091718381242523

`filter[A179820(n+1), A377988(#)]`
-/

namespace A377989.P13965091718381242523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179820 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377988 (f1 j).toNat = 1) n)

end

end A377989.P13965091718381242523

/-!
# A377990: a(n) = sigma(sigma(A350388(n))) * sigma(sigma(A350389(n))), where A350388 and A350389 are the largest unitary divisor of n that is a square, and the largest unitary divisor of n that is an exponentially odd number, respectively.

The programs for A377990, the canonical program `A377990.P1914433196353605573` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377990 has offset 1).

The definition of A377990 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A350388, A350389, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A377990.P8629976805894675127

`A000203(A351568(n+1))*A000203(A351569(n+1))`
-/

namespace A377990.P8629976805894675127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A351568 (n + 1)).toNat * A000203 (A351569 (n + 1)).toNat

end

end A377990.P8629976805894675127

namespace A377990

/-- `A000203(A351568(n+1))*A000203(A351569(n+1))` -/
def P8629976805894675127.Spec : Prop :=
  ∀ n, P8629976805894675127.a n = A377990 (n + 1)

end A377990

/-! ## A377990.P17241050129781097420

`A051027(A350388(n+1))*A051027(A350389(n+1))`
-/

namespace A377990.P17241050129781097420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (A350388 (n + 1)).toNat * A051027 (A350389 (n + 1)).toNat

end

end A377990.P17241050129781097420

namespace A377990

/-- `A051027(A350388(n+1))*A051027(A350389(n+1))` -/
def P17241050129781097420.Spec : Prop :=
  ∀ n, P17241050129781097420.a n = A377990 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17241050129781097420.correct : P17241050129781097420.Spec := by
  sequence_tactic Tactics.offset_window_closers [A377990] [A377990.P17241050129781097420.a, A377990.P1914433196353605573.a] []

end A377990

/-! ## A377990.P1914433196353605573

`A000203(A000203(A350388(n+1)))*A000203(A000203(A350389(n+1)))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A377990

/-- `A000203(A000203(A350388(n+1)))*A000203(A000203(A350389(n+1)))` -/
def P1914433196353605573.Spec : Prop :=
  ∀ n, P1914433196353605573.a n = A377990 (n + 1)

theorem P1914433196353605573.correct : P1914433196353605573.Spec := by
  intro n
  simp only [A377990, Nat.add_sub_cancel]

end A377990

/-!
# A377994: Numbers k such that k + PrimePi(k) is odd.

The programs for A377994, the canonical program `A377994.P2582031446348663756` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377994 has offset 1).

The definition of A377994 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377994.P14254580009920583374

`comp[A141468(1+n)-n%2]`
-/

namespace A377994.P14254580009920583374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (1 + n) - ((n % 2 : ℕ) : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A377994.P14254580009920583374

namespace A377994

/-- `comp[A141468(1+n)-n%2]` -/
def P14254580009920583374.Spec : Prop :=
  ∀ n, (P14254580009920583374.a n : ℤ) = A377994 (n + 1)

end A377994

/-! ## A377994.P2465897153749237824

`eq[1, (-1)^A065855(n+1)]+1`
-/

namespace A377994.P2465897153749237824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A065855 (n + 1) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n + 1

end

end A377994.P2465897153749237824

namespace A377994

/-- `eq[1, (-1)^A065855(n+1)]+1` -/
def P2465897153749237824.Spec : Prop :=
  ∀ n, (P2465897153749237824.a n : ℤ) = A377994 (n + 1)

end A377994

/-! ## A377994.P12664192610743531995

`comp[A018252(n+1)-(n+1)%2]`
-/

namespace A377994.P12664192610743531995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1) - (((n + 1) % 2 : ℕ) : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A377994.P12664192610743531995

namespace A377994

/-- `comp[A018252(n+1)-(n+1)%2]` -/
def P12664192610743531995.Spec : Prop :=
  ∀ n, (P12664192610743531995.a n : ℤ) = A377994 (n + 1)

end A377994

/-! ## A377994.P1988024008927225241

`lt[(A000720(n+1)+n)%2, 1]+1`
-/

namespace A377994.P1988024008927225241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000720 (n + 1) + (n : ℤ)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A377994.P1988024008927225241

namespace A377994

/-- `lt[(A000720(n+1)+n)%2, 1]+1` -/
def P1988024008927225241.Spec : Prop :=
  ∀ n, (P1988024008927225241.a n : ℤ) = A377994 (n + 1)

end A377994

/-! ## A377994.P5972759692157391042

`eq[0, A383259(n+1)%2]+1`
-/

namespace A377994.P5972759692157391042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A383259 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377994.P5972759692157391042

namespace A377994

/-- `eq[0, A383259(n+1)%2]+1` -/
def P5972759692157391042.Spec : Prop :=
  ∀ n, (P5972759692157391042.a n : ℤ) = A377994 (n + 1)

end A377994

/-! ## A377994.P2582031446348663756

`eq[A062157(n), A065357(n)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A377994

/-- `eq[A062157(n), A065357(n)]` -/
def P2582031446348663756.Spec : Prop :=
  ∀ n, (P2582031446348663756.a n : ℤ) = A377994 (n + 1)

theorem P2582031446348663756.correct : P2582031446348663756.Spec := by
  intro n
  simp only [A377994, Nat.add_sub_cancel]

end A377994

/-! ## A377994.P15470943706395212576

`lt[0, A095117(n)%2]`
-/

namespace A377994.P15470943706395212576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A095117 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A377994.P15470943706395212576

namespace A377994

/-- `lt[0, A095117(n)%2]` -/
def P15470943706395212576.Spec : Prop :=
  ∀ n, (P15470943706395212576.a n : ℤ) = A377994 (n + 1)

end A377994

/-! ## A377994.P9948692369791060426

`eq[n%2, A131377(n)]`
-/

namespace A377994.P9948692369791060426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131377 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377994.P9948692369791060426

namespace A377994

/-- `eq[n%2, A131377(n)]` -/
def P9948692369791060426.Spec : Prop :=
  ∀ n, (P9948692369791060426.a n : ℤ) = A377994 (n + 1)

end A377994

/-! ## A377994.P17987718146566692018

`eq[(n+1)%2, A131378(n)]`
-/

namespace A377994.P17987718146566692018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131378 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377994.P17987718146566692018

namespace A377994

/-- `eq[(n+1)%2, A131378(n)]` -/
def P17987718146566692018.Spec : Prop :=
  ∀ n, (P17987718146566692018.a n : ℤ) = A377994 (n + 1)

end A377994

/-! ## A377994.P12316854800267001844

`eq[1, (n-A230980(n))%2]`
-/

namespace A377994.P12316854800267001844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - A230980 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377994.P12316854800267001844

namespace A377994

/-- `eq[1, (n-A230980(n))%2]` -/
def P12316854800267001844.Spec : Prop :=
  ∀ n, (P12316854800267001844.a n : ℤ) = A377994 (n + 1)

end A377994

/-! ## A377994.P677359120375922554

`eq[A000035(n), A131377(n)]`
-/

namespace A377994.P677359120375922554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131377 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377994.P677359120375922554

namespace A377994

/-- `eq[A000035(n), A131377(n)]` -/
def P677359120375922554.Spec : Prop :=
  ∀ n, (P677359120375922554.a n : ℤ) = A377994 (n + 1)

end A377994

/-! ## A377994.P2976384456916906767

`eq[A059841(n), A131378(n)]`
-/

namespace A377994.P2976384456916906767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131378 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377994.P2976384456916906767

namespace A377994

/-- `eq[A059841(n), A131378(n)]` -/
def P2976384456916906767.Spec : Prop :=
  ∀ n, (P2976384456916906767.a n : ℤ) = A377994 (n + 1)

end A377994

/-! ## A377994.P17183145643492536615

`eq[A131377(n), A215036(n+1)]`
-/

namespace A377994.P17183145643492536615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131377 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215036 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377994.P17183145643492536615

namespace A377994

/-- `eq[A131377(n), A215036(n+1)]` -/
def P17183145643492536615.Spec : Prop :=
  ∀ n, (P17183145643492536615.a n : ℤ) = A377994 (n + 1)

end A377994

/-! ## A377994.P18106104617714450085

`eq[A131378(n), A135528(n+2)]`
-/

namespace A377994.P18106104617714450085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131378 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135528 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377994.P18106104617714450085

namespace A377994

/-- `eq[A131378(n), A135528(n+2)]` -/
def P18106104617714450085.Spec : Prop :=
  ∀ n, (P18106104617714450085.a n : ℤ) = A377994 (n + 1)

end A377994

/-! ## A377994.P13910871609720368928

`eq[A131378(n), A215036(n+2)]`
-/

namespace A377994.P13910871609720368928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131378 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215036 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377994.P13910871609720368928

namespace A377994

/-- `eq[A131378(n), A215036(n+2)]` -/
def P13910871609720368928.Spec : Prop :=
  ∀ n, (P13910871609720368928.a n : ℤ) = A377994 (n + 1)

end A377994

/-! ## A377994.P405245406410855692

`record[A165634(2*n+1)]`
-/

namespace A377994.P405245406410855692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165634 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377994.P405245406410855692

namespace A377994

/-- `record[A165634(2*n+1)]` -/
def P405245406410855692.Spec : Prop :=
  ∀ n, P405245406410855692.a n = A377994 (n + 1)

end A377994

/-! ## A377994.P7551067397419444616

`record[A181642(2*(1+n))]`
-/

namespace A377994.P7551067397419444616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181642 (2 * (1 + n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377994.P7551067397419444616

namespace A377994

/-- `record[A181642(2*(1+n))]` -/
def P7551067397419444616.Spec : Prop :=
  ∀ n, P7551067397419444616.a n = A377994 (n + 1)

end A377994

/-! ## A377994.P11305679089917695207

`lt[A261736(A095117(n)), 0]`
-/

namespace A377994.P11305679089917695207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261736 (A095117 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A377994.P11305679089917695207

namespace A377994

/-- `lt[A261736(A095117(n)), 0]` -/
def P11305679089917695207.Spec : Prop :=
  ∀ n, (P11305679089917695207.a n : ℤ) = A377994 (n + 1)

end A377994

