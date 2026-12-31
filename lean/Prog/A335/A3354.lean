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
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C051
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
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold_grind_references
import Tactics.common_recurrence
import Tactics.generating_function
import Tactics.recursion_induction
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A335400: Numbers m such that sigma(m)/isigma(m) > sigma(k)/isigma(k) for all k < m, where sigma(m) is the sum of divisors of m (A000203) and isigma(m) is the sum of infinitary divisors of m (A049417).

The programs for A335400, there is no canonical definition to state claims against.
-/

/-! ## A335400.P3209403282219362989

`A066589(3*a(n-1))²` with `a(0)=1`
-/

namespace A335400.P3209403282219362989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A066589 (3 * a (n - 1)).toNat ^ 2

end

end A335400.P3209403282219362989

/-! ## A335400.P11572437325353278284

`filter[A249567(n+1), A194679(#)]`
-/

namespace A335400.P11572437325353278284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249567 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A194679 (f1 j).toNat = 1) n)

end

end A335400.P11572437325353278284

/-!
# A335401: a(n) is the smallest positive number such that the decimal digits of n*a(n) are all 0, 1, 2 or 3.

The programs for A335401, there is no canonical definition to state claims against.
-/

/-! ## A335401.P17236657268119809463

`A334914(n+1)/(n+1)`
-/

namespace A335401.P17236657268119809463
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A334914 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A335401.P17236657268119809463

/-! ## A335401.P11741661320350684681

`A185314(A109906(n+3)+1)`
-/

namespace A335401.P11741661320350684681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185314 (A109906 (n + 3) + 1).toNat

end

end A335401.P11741661320350684681

/-! ## A335401.P4127329873668252475

`A103514(A157006(n+1)+∏{p}[n+1, #])`
-/

namespace A335401.P4127329873668252475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103514 (A157006 (n + 1) + ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ)).toNat

end

end A335401.P4127329873668252475

/-! ## A335401.P15229887769935560558

`and(A227494(n), A244232(A308381(n)))`
-/

namespace A335401.P15229887769935560558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A227494 n) (A244232 (A308381 n).toNat)

end

end A335401.P15229887769935560558

/-!
# A335402: Numbers m such that the only normal integer partition of m whose run-lengths are a palindrome is (1)^m.

The programs for A335402, the canonical program `A335402.P11597769619180646528` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335402 has offset 1).

The definition of A335402 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A335402.P7326059473326981560

`A158611(1+n)+char[3]`
-/

namespace A335402.P7326059473326981560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (1 + n) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A335402.P7326059473326981560

namespace A335402

/-- `A158611(1+n)+char[3]` -/
def P7326059473326981560.Spec : Prop :=
  ∀ n, P7326059473326981560.a n = A335402 (n + 1)

end A335402

/-! ## A335402.P11597769619180646528

`A185013(n)+A158611(n+1)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A335402

/-- `A185013(n)+A158611(n+1)` -/
def P11597769619180646528.Spec : Prop :=
  ∀ n, P11597769619180646528.a n = A335402 (n + 1)

theorem P11597769619180646528.correct : P11597769619180646528.Spec := by
  intro n
  simp only [A335402, Nat.add_sub_cancel]

end A335402

/-! ## A335402.P10188630571063307854

`A046022(n+1)-A130716(n)`
-/

namespace A335402.P10188630571063307854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1) - A130716 n

end

end A335402.P10188630571063307854

namespace A335402

/-- `A046022(n+1)-A130716(n)` -/
def P10188630571063307854.Spec : Prop :=
  ∀ n, P10188630571063307854.a n = A335402 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10188630571063307854.correct : P10188630571063307854.Spec := by
  sequence_tactic Tactics.unfold_references [A335402] [A335402.P10188630571063307854.a, A335402.P11597769619180646528.a] [A046022, A046022.P4558940758189190591.a, A130716, A130716.P13605837186844265742.a, A158611, A158611.P9275629407611603775.a, A185013, A185013.P16152479727158586121.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A179184, A179184.P13010429749477365881.a, A185114, A185114.P15848654474986757887.a] {features := []}

end A335402

/-! ## A335402.P4376818124339857648

`∪[A164901(n+1), A171577(n+1)]`
-/

namespace A335402.P4376818124339857648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164901 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171577 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335402.P4376818124339857648

namespace A335402

/-- `∪[A164901(n+1), A171577(n+1)]` -/
def P4376818124339857648.Spec : Prop :=
  ∀ n, (P4376818124339857648.a n : ℤ) = A335402 (n + 1)

end A335402

/-! ## A335402.P10162849060099520658

`max(A003415(n+1), A158611(n+1))`
-/

namespace A335402.P10162849060099520658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A003415 (n + 1)) (A158611 (n + 1))

end

end A335402.P10162849060099520658

namespace A335402

/-- `max(A003415(n+1), A158611(n+1))` -/
def P10162849060099520658.Spec : Prop :=
  ∀ n, P10162849060099520658.a n = A335402 (n + 1)

end A335402

/-! ## A335402.P14221550003113880341

`A008578(n+1)+A046022(n+1)-A046022(n+2)`
-/

namespace A335402.P14221550003113880341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1) + (A046022 (n + 1) - A046022 (n + 2))

end

end A335402.P14221550003113880341

namespace A335402

/-- `A008578(n+1)+A046022(n+1)-A046022(n+2)` -/
def P14221550003113880341.Spec : Prop :=
  ∀ n, P14221550003113880341.a n = A335402 (n + 1)

end A335402

/-! ## A335402.P16059061843501111566

`eq[1, A001222(floor(sqrt(n²+9)))]`
-/

namespace A335402.P16059061843501111566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Nat.sqrt (n ^ 2 + 9))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A335402.P16059061843501111566

namespace A335402

/-- `eq[1, A001222(floor(sqrt(n²+9)))]` -/
def P16059061843501111566.Spec : Prop :=
  ∀ n, (P16059061843501111566.a n : ℤ) = A335402 (n + 1)

end A335402

/-! ## A335402.P16742426405222219275

`eq[2, A000005(floor(sqrt(n²+9)))]`
-/

namespace A335402.P16742426405222219275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Nat.sqrt (n ^ 2 + 9))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A335402.P16742426405222219275

namespace A335402

/-- `eq[2, A000005(floor(sqrt(n²+9)))]` -/
def P16742426405222219275.Spec : Prop :=
  ∀ n, (P16742426405222219275.a n : ℤ) = A335402 (n + 1)

end A335402

/-! ## A335402.P8139199600754310881

`∪[A109853(n), A171577(n+1)]`
-/

namespace A335402.P8139199600754310881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109853 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171577 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335402.P8139199600754310881

namespace A335402

/-- `∪[A109853(n), A171577(n+1)]` -/
def P8139199600754310881.Spec : Prop :=
  ∀ n, (P8139199600754310881.a n : ℤ) = A335402 (n + 1)

end A335402

/-! ## A335402.P7707902776962647290

`eq[A107463(n), A281098(n)]`
-/

namespace A335402.P7707902776962647290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107463 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281098 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A335402.P7707902776962647290

namespace A335402

/-- `eq[A107463(n), A281098(n)]` -/
def P7707902776962647290.Spec : Prop :=
  ∀ n, (P7707902776962647290.a n : ℤ) = A335402 (n + 1)

end A335402

/-! ## A335402.P17792090560050070856

`eq[A072480(n), A073424(n)]`
-/

namespace A335402.P17792090560050070856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072480 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073424 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A335402.P17792090560050070856

namespace A335402

/-- `eq[A072480(n), A073424(n)]` -/
def P17792090560050070856.Spec : Prop :=
  ∀ n, (P17792090560050070856.a n : ℤ) = A335402 (n + 1)

end A335402

/-! ## A335402.P8272633080086877152

`record[∑{p}[2*n, C(#, n-1)]]`
-/

namespace A335402.P8272633080086877152
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.choose p ((n : ℤ) - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A335402.P8272633080086877152

namespace A335402

/-- `record[∑{p}[2*n, C(#, n-1)]]` -/
def P8272633080086877152.Spec : Prop :=
  ∀ n, (P8272633080086877152.a n : ℤ) = A335402 (n + 1)

end A335402

/-! ## A335402.P13935440583683670947

`lt[∏{p}[2*n, n-2-#], 2]`
-/

namespace A335402.P13935440583683670947
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), ((n : ℤ) - 2 - (p : ℤ))

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A335402.P13935440583683670947

namespace A335402

/-- `lt[∏{p}[2*n, n-2-#], 2]` -/
def P13935440583683670947.Spec : Prop :=
  ∀ n, (P13935440583683670947.a n : ℤ) = A335402 (n + 1)

end A335402

/-! ## A335402.P1159257535526203038

`eq[1, A317086(n)]`
-/

namespace A335402.P1159257535526203038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317086 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A335402.P1159257535526203038

namespace A335402

/-- `eq[1, A317086(n)]` -/
def P1159257535526203038.Spec : Prop :=
  ∀ n, (P1159257535526203038.a n : ℤ) = A335402 (n + 1)

end A335402

/-! ## A335402.P1928877252075907188

`eq[1, A395097(n)]`
-/

namespace A335402.P1928877252075907188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395097 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A335402.P1928877252075907188

namespace A335402

/-- `eq[1, A395097(n)]` -/
def P1928877252075907188.Spec : Prop :=
  ∀ n, (P1928877252075907188.a n : ℤ) = A335402 (n + 1)

end A335402

/-! ## A335402.P18429426987841944512

`eq[A092976(n), A130156(n)]`
-/

namespace A335402.P18429426987841944512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092976 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130156 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A335402.P18429426987841944512

namespace A335402

/-- `eq[A092976(n), A130156(n)]` -/
def P18429426987841944512.Spec : Prop :=
  ∀ n, (P18429426987841944512.a n : ℤ) = A335402 (n + 1)

end A335402

/-! ## A335402.P5049190997610307845

`eq[A082024(n), A185013(n)]`
-/

namespace A335402.P5049190997610307845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082024 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185013 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A335402.P5049190997610307845

namespace A335402

/-- `eq[A082024(n), A185013(n)]` -/
def P5049190997610307845.Spec : Prop :=
  ∀ n, (P5049190997610307845.a n : ℤ) = A335402 (n + 1)

end A335402

/-! ## A335402.P17193431480190715221

`eq[A123110(n), A167865(n)]`
-/

namespace A335402.P17193431480190715221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123110 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167865 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A335402.P17193431480190715221

namespace A335402

/-- `eq[A123110(n), A167865(n)]` -/
def P17193431480190715221.Spec : Prop :=
  ∀ n, (P17193431480190715221.a n : ℤ) = A335402 (n + 1)

end A335402

/-! ## A335402.P11529478727338393378

`eq[A130156(n), A225244(n)]`
-/

namespace A335402.P11529478727338393378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130156 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225244 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A335402.P11529478727338393378

namespace A335402

/-- `eq[A130156(n), A225244(n)]` -/
def P11529478727338393378.Spec : Prop :=
  ∀ n, (P11529478727338393378.a n : ℤ) = A335402 (n + 1)

end A335402

/-! ## A335402.P6407464724154170114

`eq[A082024(n), A351254(n)]`
-/

namespace A335402.P6407464724154170114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082024 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351254 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A335402.P6407464724154170114

namespace A335402

/-- `eq[A082024(n), A351254(n)]` -/
def P6407464724154170114.Spec : Prop :=
  ∀ n, (P6407464724154170114.a n : ℤ) = A335402 (n + 1)

end A335402

/-!
# A335403: If n = Product_{i=1..k} p_i^e_i then a(n) = Sum_{i=1..k} e_i * prime(p_i).

The programs for A335403, the canonical program `A335403.P11540456487582481370` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335403 has offset 1).

The definition of A335403 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A335403.P11540456487582481370

`∑{p}[n+1, val(n+1, #)*A000040(#)]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A335403

/-- `∑{p}[n+1, val(n+1, #)*A000040(#)]` -/
def P11540456487582481370.Spec : Prop :=
  ∀ n, P11540456487582481370.a n = A335403 (n + 1)

theorem P11540456487582481370.correct : P11540456487582481370.Spec := by
  intro n
  simp only [A335403, Nat.add_sub_cancel]

end A335403

/-! ## A335403.P1156150617473891584

`∑{d}[1+n, A304251(A014963(#))]`
-/

namespace A335403.P1156150617473891584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A304251 (A014963 d).toNat

end

end A335403.P1156150617473891584

namespace A335403

/-- `∑{d}[1+n, A304251(A014963(#))]` -/
def P1156150617473891584.Spec : Prop :=
  ∀ n, P1156150617473891584.a n = A335403 (n + 1)

end A335403

/-! ## A335403.P16163827236594551906

`A001414(A064988(1+n))`
-/

namespace A335403.P16163827236594551906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A064988 (1 + n)).toNat

end

end A335403.P16163827236594551906

namespace A335403

/-- `A001414(A064988(1+n))` -/
def P16163827236594551906.Spec : Prop :=
  ∀ n, P16163827236594551906.a n = A335403 (n + 1)

end A335403

/-! ## A335403.P3687660727392826811

`A036288(A064988(n+1))-1`
-/

namespace A335403.P3687660727392826811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036288 (A064988 (n + 1)).toNat - 1

end

end A335403.P3687660727392826811

namespace A335403

/-- `A036288(A064988(n+1))-1` -/
def P3687660727392826811.Spec : Prop :=
  ∀ n, P3687660727392826811.a n = A335403 (n + 1)

end A335403

/-! ## A335403.P16540927206869031635

`∑{d}[A064988(n+1), A120007(#)]`
-/

namespace A335403.P16540927206869031635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064988 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A120007 d

end

end A335403.P16540927206869031635

namespace A335403

/-- `∑{d}[A064988(n+1), A120007(#)]` -/
def P16540927206869031635.Spec : Prop :=
  ∀ n, P16540927206869031635.a n = A335403 (n + 1)

end A335403

/-! ## A335403.P16236815257192741664

`A366840(4*A064988(n+1))`
-/

namespace A335403.P16236815257192741664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366840 (4 * A064988 (n + 1)).toNat

end

end A335403.P16236815257192741664

namespace A335403

/-- `A366840(4*A064988(n+1))` -/
def P16236815257192741664.Spec : Prop :=
  ∀ n, P16236815257192741664.a n = A335403 (n + 1)

end A335403

/-! ## A335403.P250430351749848329

`∑{e}[A181821(n+1), A006450(#)]`
-/

namespace A335403.P250430351749848329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A006450 (Nat.factorization (f1 n).natAbs p)

end

end A335403.P250430351749848329

namespace A335403

/-- `∑{e}[A181821(n+1), A006450(#)]` -/
def P250430351749848329.Spec : Prop :=
  ∀ n, P250430351749848329.a n = A335403 (n + 1)

end A335403

/-! ## A335403.P11030370604814275018

`∑{e}[A181821(n+1), A000040(A000040(#))]`
-/

namespace A335403.P11030370604814275018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000040 (A000040 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A335403.P11030370604814275018

namespace A335403

/-- `∑{e}[A181821(n+1), A000040(A000040(#))]` -/
def P11030370604814275018.Spec : Prop :=
  ∀ n, P11030370604814275018.a n = A335403 (n + 1)

end A335403

/-! ## A335403.P4078957910435908068

`A056239(A064988(A064988(n+1)))`
-/

namespace A335403.P4078957910435908068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A064988 (A064988 (n + 1)).toNat).toNat

end

end A335403.P4078957910435908068

namespace A335403

/-- `A056239(A064988(A064988(n+1)))` -/
def P4078957910435908068.Spec : Prop :=
  ∀ n, P4078957910435908068.a n = A335403 (n + 1)

end A335403

/-!
# A335404: Numbers k such that the k-th composition in standard order (A066099) has the same product as sum.

The programs for A335404, the canonical program `A335404.P2218087824132193402` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335404 has offset 1).

The definition of A335404 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 319 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A335404.P2218087824132193402

`eq[A029837(n+1), A124758(n)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A335404

/-- `eq[A029837(n+1), A124758(n)]` -/
def P2218087824132193402.Spec : Prop :=
  ∀ n, (P2218087824132193402.a n : ℤ) = A335404 (n + 1)

theorem P2218087824132193402.correct : P2218087824132193402.Spec := by
  intro n
  simp only [A335404, Nat.add_sub_cancel]

end A335404

/-! ## A335404.P4751338143091829943

`eq[A070939(n+1), A124758(n+1)]+1`
-/

namespace A335404.P4751338143091829943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124758 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A335404.P4751338143091829943

namespace A335404

/-- `eq[A070939(n+1), A124758(n+1)]+1` -/
def P4751338143091829943.Spec : Prop :=
  ∀ n, (P4751338143091829943.a n : ℤ) = A335404 (n + 1)

end A335404

/-! ## A335404.P3454820105935725201

`eq[A001222(A062383(n)), A124758(n)]`
-/

namespace A335404.P3454820105935725201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A062383 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A335404.P3454820105935725201

namespace A335404

/-- `eq[A001222(A062383(n)), A124758(n)]` -/
def P3454820105935725201.Spec : Prop :=
  ∀ n, (P3454820105935725201.a n : ℤ) = A335404 (n + 1)

end A335404

/-! ## A335404.P1337782180110091228

`eq[A011782(A124758(n)), A053644(n)]`
-/

namespace A335404.P1337782180110091228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A124758 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053644 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A335404.P1337782180110091228

namespace A335404

/-- `eq[A011782(A124758(n)), A053644(n)]` -/
def P1337782180110091228.Spec : Prop :=
  ∀ n, (P1337782180110091228.a n : ℤ) = A335404 (n + 1)

end A335404

/-! ## A335404.P11707565172574288076

`eq[A070939(n)%A326675(n+1), A124758(n)]`
-/

namespace A335404.P11707565172574288076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070939 n) (A326675 (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A335404.P11707565172574288076

namespace A335404

/-- `eq[A070939(n)%A326675(n+1), A124758(n)]` -/
def P11707565172574288076.Spec : Prop :=
  ∀ n, (P11707565172574288076.a n : ℤ) = A335404 (n + 1)

end A335404

/-! ## A335404.P5930211628254163243

`eq[A000523(2*n+1), A124758(n)]`
-/

namespace A335404.P5930211628254163243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A335404.P5930211628254163243

namespace A335404

/-- `eq[A000523(2*n+1), A124758(n)]` -/
def P5930211628254163243.Spec : Prop :=
  ∀ n, (P5930211628254163243.a n : ℤ) = A335404 (n + 1)

end A335404

/-! ## A335404.P12261064517638093657

`eq[A124758(A062383(n)+1), A124758(n)]`
-/

namespace A335404.P12261064517638093657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124758 (A062383 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A335404.P12261064517638093657

namespace A335404

/-- `eq[A124758(A062383(n)+1), A124758(n)]` -/
def P12261064517638093657.Spec : Prop :=
  ∀ n, (P12261064517638093657.a n : ℤ) = A335404 (n + 1)

end A335404

/-!
# A335407: Number of anti-run permutations of the prime indices of n!.

The programs for A335407, there is no canonical definition to state claims against.
-/

/-! ## A335407.P13364757491117044446

`A325617(n)-A335459(n)`
-/

namespace A335407.P13364757491117044446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325617 n - A335459 n

end

end A335407.P13364757491117044446

/-! ## A335407.P10967916807742939410

`A318762(A325508(n))-A335459(n)`
-/

namespace A335407.P10967916807742939410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (A325508 n).toNat - A335459 n

end

end A335407.P10967916807742939410

/-! ## A335407.P543208219991171786

`A335125(A325508(n))`
-/

namespace A335407.P543208219991171786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335125 (A325508 n).toNat

end

end A335407.P543208219991171786

/-!
# A335410: Primes prime(k) such that 2*(prime(k)^2 - prime(k-1)^2) is a perfect square.

The programs for A335410, there is no canonical definition to state claims against.
-/

/-! ## A335410.P7070099740319171098

`record[A006530((15-A057561(n+1))²+2)]`
-/

namespace A335410.P7070099740319171098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 ((15 - A057561 (n + 1)) ^ 2 + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A335410.P7070099740319171098

/-! ## A335410.P1990048953432581756

`record[A006530(((A049822(n+1)-1)*A011653(n)+4)²+2)]`
-/

namespace A335410.P1990048953432581756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (((A049822 (n + 1) - 1) * A011653 n + 4) ^ 2 + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A335410.P1990048953432581756

/-!
# A335411: a(n) is the number of vertices formed by n-secting the angles of an equilateral triangle.

The programs for A335411, the canonical program `A335411.P15936402942259514379` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335411 has offset 1).

The definition of A335411 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A335411.P15936402942259514379

`ogf((3+4x+11x^2+24x^4+24x^6+24x^8-24x^9+45x^10+20x^11-11x^12)/(1-x-x^2+x^3-x^10+x^11+x^12-x^13))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A335411

/-- `ogf((3+4x+11x^2+24x^4+24x^6+24x^8-24x^9+45x^10+20x^11-11x^12)/(1-x-x^2+x^3-x^10+x^11+x^12-x^13))` -/
def P15936402942259514379.Spec : Prop :=
  ∀ n, P15936402942259514379.a n = A335411 (n + 1)

theorem P15936402942259514379.correct : P15936402942259514379.Spec := by
  intro n
  simp only [A335411, Nat.add_sub_cancel]

end A335411

/-! ## A335411.P12776093789675650367

`A335412(n+1)+1-A277402(n+1)`
-/

namespace A335411.P12776093789675650367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335412 (n + 1) + (1 - A277402 (n + 1))

end

end A335411.P12776093789675650367

namespace A335411

/-- `A335412(n+1)+1-A277402(n+1)` -/
def P12776093789675650367.Spec : Prop :=
  ∀ n, P12776093789675650367.a n = A335411 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P12776093789675650367.correct : P12776093789675650367.Spec := by
  sequence_tactic Tactics.common_recurrence [A335411] [A335411.P12776093789675650367.a, A335411.P15936402942259514379.a] [A277402, A277402.P17549167605419173378.a, A335412, A335412.P4400567639467645084.a] {expansion := "canonical", numerator := [3, 4, 11, 0, 24, 0, 24, 0, 24, -24, 45, 20, -11], denominator := [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1], common := [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1], part := [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1], cofactor := [1], base := 13, partial_sum := 0, terms := [[[1, 5, 12, 6, 18, 6, 18, 6, 18, -6, 29, 13, -6], [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1], [1], 1, 1, []], [[3, 9, 24, 6, 42, 6, 42, 6, 42, -30, 75, 33, -18], [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1], [1], 1, 1, []]]}

end A335411

/-! ## A335411.P9205167698339543600

`2*A277402(n+1)-A028896(n)+1`
-/

namespace A335411.P9205167698339543600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A277402 (n + 1) - A028896 n + 1

end

end A335411.P9205167698339543600

namespace A335411

/-- `2*A277402(n+1)-A028896(n)+1` -/
def P9205167698339543600.Spec : Prop :=
  ∀ n, P9205167698339543600.a n = A335411 (n + 1)

end A335411

/-! ## A335411.P6782422715131285110

`2*(A277402(n+1)-A045943(n))+1`
-/

namespace A335411.P6782422715131285110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A277402 (n + 1) - A045943 n) + 1

end

end A335411.P6782422715131285110

namespace A335411

/-- `2*(A277402(n+1)-A045943(n))+1` -/
def P6782422715131285110.Spec : Prop :=
  ∀ n, P6782422715131285110.a n = A335411 (n + 1)

end A335411

/-! ## A335411.P3753798832335719238

`A335412(n+1)+1-(A335412(n+1)+A028896(n))/3`
-/

namespace A335411.P3753798832335719238
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A335412 (n + 1) + 1 : ℚ) - (A335412 (n + 1) + A028896 n : ℚ) / 3

end

end A335411.P3753798832335719238

namespace A335411

/-- `A335412(n+1)+1-(A335412(n+1)+A028896(n))/3` -/
def P3753798832335719238.Spec : Prop :=
  ∀ n, P3753798832335719238.a n = (A335411 (n + 1) : ℚ)

end A335411

/-! ## A335411.P6894239015283132569

`A335412(n+1)+1-(A335412(n+1)/3+2*A000217(n))`
-/

namespace A335411.P6894239015283132569
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A335412 (n + 1) + 1 : ℚ) - ((A335412 (n + 1) : ℚ) / 3 + (2 * A000217 n : ℚ))

end

end A335411.P6894239015283132569

namespace A335411

/-- `A335412(n+1)+1-(A335412(n+1)/3+2*A000217(n))` -/
def P6894239015283132569.Spec : Prop :=
  ∀ n, P6894239015283132569.a n = (A335411 (n + 1) : ℚ)

end A335411

/-! ## A335411.P8470709677406788497

`or(1, A059009(A277402(n+1)-A045943(n)))`
-/

namespace A335411.P8470709677406788497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A059009 (A277402 (n + 1) - A045943 n).toNat)

end

end A335411.P8470709677406788497

namespace A335411

/-- `or(1, A059009(A277402(n+1)-A045943(n)))` -/
def P8470709677406788497.Spec : Prop :=
  ∀ n, P8470709677406788497.a n = A335411 (n + 1)

end A335411

/-! ## A335411.P8150958686530369309

`or(1, A059010(A277402(n+1)-A045943(n)))`
-/

namespace A335411.P8150958686530369309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A059010 (A277402 (n + 1) - A045943 n).toNat)

end

end A335411.P8150958686530369309

namespace A335411

/-- `or(1, A059010(A277402(n+1)-A045943(n)))` -/
def P8150958686530369309.Spec : Prop :=
  ∀ n, P8150958686530369309.a n = A335411 (n + 1)

end A335411

/-! ## A335411.P17433852047733927479

`A005408(A277402(n+1)-A045943(n))`
-/

namespace A335411.P17433852047733927479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A277402 (n + 1) - A045943 n).toNat

end

end A335411.P17433852047733927479

namespace A335411

/-- `A005408(A277402(n+1)-A045943(n))` -/
def P17433852047733927479.Spec : Prop :=
  ∀ n, P17433852047733927479.a n = A335411 (n + 1)

end A335411

/-! ## A335411.P16510009995236437783

`A004273(A277402(n+1)+1-A045943(n))`
-/

namespace A335411.P16510009995236437783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A277402 (n + 1) + (1 - A045943 n)).toNat

end

end A335411.P16510009995236437783

namespace A335411

/-- `A004273(A277402(n+1)+1-A045943(n))` -/
def P16510009995236437783.Spec : Prop :=
  ∀ n, P16510009995236437783.a n = A335411 (n + 1)

end A335411

/-!
# A335412: a(n) is the number of edges formed by n-secting the angles of an equilateral triangle.

The programs for A335412, the canonical program `A335412.P4400567639467645084` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335412 has offset 1).

The definition of A335412 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A335412.P4400567639467645084

`ogf((3+9x+24x^2+6x^3+42x^4+6x^5+42x^6+6x^7+42x^8-30x^9+75x^10+33x^11-18x^12)/(1-x-x^2+x^3-x^10+x^11+x^12-x^13))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A335412

/-- `ogf((3+9x+24x^2+6x^3+42x^4+6x^5+42x^6+6x^7+42x^8-30x^9+75x^10+33x^11-18x^12)/(1-x-x^2+x^3-x^10+x^11+x^12-x^13))` -/
def P4400567639467645084.Spec : Prop :=
  ∀ n, P4400567639467645084.a n = A335412 (n + 1)

theorem P4400567639467645084.correct : P4400567639467645084.Spec := by
  intro n
  simp only [A335412, Nat.add_sub_cancel]

end A335412

/-! ## A335412.P9381624421823070021

`3*(A277402(1+n)-A002378(n))`
-/

namespace A335412.P9381624421823070021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A277402 (1 + n) - A002378 n)

end

end A335412.P9381624421823070021

namespace A335412

/-- `3*(A277402(1+n)-A002378(n))` -/
def P9381624421823070021.Spec : Prop :=
  ∀ n, P9381624421823070021.a n = A335412 (n + 1)

end A335412

/-! ## A335412.P11945192308313856707

`3*A277402(1+n)-A028896(n)`
-/

namespace A335412.P11945192308313856707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A277402 (1 + n) - A028896 n

end

end A335412.P11945192308313856707

namespace A335412

/-- `3*A277402(1+n)-A028896(n)` -/
def P11945192308313856707.Spec : Prop :=
  ∀ n, P11945192308313856707.a n = A335412 (n + 1)

end A335412

/-! ## A335412.P14403816620023871684

`A277402(n+1)+A335411(n+1)-1`
-/

namespace A335412.P14403816620023871684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277402 (n + 1) + (A335411 (n + 1) - 1)

end

end A335412.P14403816620023871684

namespace A335412

/-- `A277402(n+1)+A335411(n+1)-1` -/
def P14403816620023871684.Spec : Prop :=
  ∀ n, P14403816620023871684.a n = A335412 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P14403816620023871684.correct : P14403816620023871684.Spec := by
  sequence_tactic Tactics.common_recurrence [A335412] [A335412.P14403816620023871684.a, A335412.P4400567639467645084.a] [A277402, A277402.P17549167605419173378.a, A335411, A335411.P15936402942259514379.a] {expansion := "canonical", numerator := [3, 9, 24, 6, 42, 6, 42, 6, 42, -30, 75, 33, -18], denominator := [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1], common := [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1], part := [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1], cofactor := [1], base := 13, partial_sum := 0, terms := [[[1, 5, 12, 6, 18, 6, 18, 6, 18, -6, 29, 13, -6], [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1], [1], 1, 1, []], [[3, 4, 11, 0, 24, 0, 24, 0, 24, -24, 45, 20, -11], [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1], [1], 1, 1, []]]}

end A335412

/-! ## A335412.P17669634060721766656

`3*(A000217(n)+A277402(n+1)-A045943(n))`
-/

namespace A335412.P17669634060721766656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A000217 n + (A277402 (n + 1) - A045943 n))

end

end A335412.P17669634060721766656

namespace A335412

/-- `3*(A000217(n)+A277402(n+1)-A045943(n))` -/
def P17669634060721766656.Spec : Prop :=
  ∀ n, P17669634060721766656.a n = A335412 (n + 1)

end A335412

/-! ## A335412.P17735726503826760520

`A277402(n+1)+A185048(A335411(n+1))`
-/

namespace A335412.P17735726503826760520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277402 (n + 1) + A185048 (A335411 (n + 1)).toNat

end

end A335412.P17735726503826760520

namespace A335412

/-- `A277402(n+1)+A185048(A335411(n+1))` -/
def P17735726503826760520.Spec : Prop :=
  ∀ n, P17735726503826760520.a n = A335412 (n + 1)

end A335412

/-! ## A335412.P6395398206139617655

`A045943(n)+A008486(A277402(n+1)-A045943(n))`
-/

namespace A335412.P6395398206139617655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045943 n + A008486 (A277402 (n + 1) - A045943 n).toNat

end

end A335412.P6395398206139617655

namespace A335412

/-- `A045943(n)+A008486(A277402(n+1)-A045943(n))` -/
def P6395398206139617655.Spec : Prop :=
  ∀ n, P6395398206139617655.a n = A335412 (n + 1)

end A335412

/-! ## A335412.P8408666326785980195

`A277402(n+1)+A005843(A277402(n+1)-A045943(n))`
-/

namespace A335412.P8408666326785980195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277402 (n + 1) + A005843 (A277402 (n + 1) - A045943 n).toNat

end

end A335412.P8408666326785980195

namespace A335412

/-- `A277402(n+1)+A005843(A277402(n+1)-A045943(n))` -/
def P8408666326785980195.Spec : Prop :=
  ∀ n, P8408666326785980195.a n = A335412 (n + 1)

end A335412

/-! ## A335412.P12856260938959090617

`A008486(A277402(n+1)-A002378(n))`
-/

namespace A335412.P12856260938959090617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A277402 (n + 1) - A002378 n).toNat

end

end A335412.P12856260938959090617

namespace A335412

/-- `A008486(A277402(n+1)-A002378(n))` -/
def P12856260938959090617.Spec : Prop :=
  ∀ n, P12856260938959090617.a n = A335412 (n + 1)

end A335412

/-! ## A335412.P17263406201703638317

`A008585(A277402(n+1)-A002378(n))`
-/

namespace A335412.P17263406201703638317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 (A277402 (n + 1) - A002378 n).toNat

end

end A335412.P17263406201703638317

namespace A335412

/-- `A008585(A277402(n+1)-A002378(n))` -/
def P17263406201703638317.Spec : Prop :=
  ∀ n, P17263406201703638317.a n = A335412 (n + 1)

end A335412

/-!
# A335413: Irregular table read by rows: T(n,k) = number of k-sided polygons formed by n-secting the angles of an equilateral triangle for k >= 3.

The programs for A335413, there is no canonical definition to state claims against.
-/

/-! ## A335413.P12344021838050027941

`A356119(A090106(n+1))`
-/

namespace A335413.P12344021838050027941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356119 (A090106 (n + 1)).toNat

end

end A335413.P12344021838050027941

/-! ## A335413.P7199626775511716140

`A356119(n+1)+A000038(A290824(n))`
-/

namespace A335413.P7199626775511716140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356119 (n + 1) + A000038 (A290824 n).toNat

end

end A335413.P7199626775511716140

/-! ## A335413.P5875540409107901305

`A356119(n+1)%A195942(A357008(n))`
-/

namespace A335413.P5875540409107901305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A356119 (n + 1)) (A195942 (A357008 n).toNat)

end

end A335413.P5875540409107901305

/-! ## A335413.P1246512376052769084

`A356119(n+1)+A000007(A060735(n+1))`
-/

namespace A335413.P1246512376052769084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356119 (n + 1) + A000007 (A060735 (n + 1)).toNat

end

end A335413.P1246512376052769084

/-! ## A335413.P10765823858404523783

`and(A152388(n+1), A356119(n+1))`
-/

namespace A335413.P10765823858404523783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A152388 (n + 1)) (A356119 (n + 1))

end

end A335413.P10765823858404523783

/-!
# A335418: Largest odd side of primitive triples for integer-sided triangles that have two perpendicular medians, the triples being ordered by increasing perimeter.

The programs for A335418, there is no canonical definition to state claims against.
-/

/-! ## A335418.P8679539641872006436

`A335035(n+1)-(A335273(n+1)+A335036(n+1))`
-/

namespace A335418.P8679539641872006436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335035 (n + 1) - (A335273 (n + 1) + A335036 (n + 1))

end

end A335418.P8679539641872006436

/-! ## A335418.P18425817491841164052

`A335347(n+1)+A335348(n+1)-A335273(n+1)`
-/

namespace A335418.P18425817491841164052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335347 (n + 1) + (A335348 (n + 1) - A335273 (n + 1))

end

end A335418.P18425817491841164052

/-! ## A335418.P5240151068763864260

`A335034(3*(n+1))+A335347(n+1)-A335273(n+1)`
-/

namespace A335418.P5240151068763864260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335034 (3 * (n + 1)) + (A335347 (n + 1) - A335273 (n + 1))

end

end A335418.P5240151068763864260

/-! ## A335418.P15831271332446148118

`A335034(3*(n+1))+A335034(3*n+2)-A335273(n+1)`
-/

namespace A335418.P15831271332446148118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335034 (3 * (n + 1)) + (A335034 (3 * n + 2) - A335273 (n + 1))

end

end A335418.P15831271332446148118

/-!
# A335419: Integers m such that every group of order m is not simple.

The programs for A335419, there is no canonical definition to state claims against.
-/

/-! ## A335419.P557506686053114574

`A018252(n+1)-Δ[A011558(A223620(n+1))]`
-/

namespace A335419.P557506686053114574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011558 (A223620 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1) - (f1 (n + 1) - f1 n)

end

end A335419.P557506686053114574

/-! ## A335419.P16442908035660095994

`A141468(n+2)-Δ[A011558(A223620(n+1))]`
-/

namespace A335419.P16442908035660095994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011558 (A223620 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 2) - (f1 (n + 1) - f1 n)

end

end A335419.P16442908035660095994

/-! ## A335419.P4013015222334490138

`A018252(n+1)+Δ[A025435(A152751(n))]`
-/

namespace A335419.P4013015222334490138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025435 (A152751 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1) + (f1 (n + 1) - f1 n)

end

end A335419.P4013015222334490138

/-! ## A335419.P9656336542105724259

`xor(A018252(n+1), A280710(A290348(n+1)))`
-/

namespace A335419.P9656336542105724259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A018252 (n + 1)) (A280710 (A290348 (n + 1)).toNat)

end

end A335419.P9656336542105724259

/-! ## A335419.P12602860480572967095

`lt[∑{p}[n+1, #], n+1]+1-A372877(A036969(n+1))`
-/

namespace A335419.P12602860480572967095
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < f3 j) n + 1 : ℤ) - A372877 (A036969 (n + 1)).toNat

end

end A335419.P12602860480572967095

/-!
# A335420: a(n) = A000120(A163511(n)).

The programs for A335420, the canonical program `A335420.P3300100389546647521` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335420 has offset 0).

The definition of A335420 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A163511, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A335420.P3300100389546647521

`A000120(A163511(n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A335420

/-- `A000120(A163511(n))` -/
def P3300100389546647521.Spec : Prop :=
  ∀ n, P3300100389546647521.a n = A335420 n

theorem P3300100389546647521.correct : P3300100389546647521.Spec := by
  intro n
  simp only [A335420]

end A335420

/-! ## A335420.P16422297823790975798

`A001222(A335422(n))`
-/

namespace A335420.P16422297823790975798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A335422 n).toNat

end

end A335420.P16422297823790975798

namespace A335420

/-- `A001222(A335422(n))` -/
def P16422297823790975798.Spec : Prop :=
  ∀ n, P16422297823790975798.a n = A335420 n

end A335420

/-! ## A335420.P11232015371550373679

`A295894(xor(2*n, A003817(n)))`
-/

namespace A335420.P11232015371550373679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295894 (Int.xor (2 * n : ℤ) (A003817 n)).toNat

end

end A335420.P11232015371550373679

namespace A335420

/-- `A295894(xor(2*n, A003817(n)))` -/
def P11232015371550373679.Spec : Prop :=
  ∀ n, P11232015371550373679.a n = A335420 n

end A335420

/-! ## A335420.P13556313676764327853

`A322867(A253565(n))`
-/

namespace A335420.P13556313676764327853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322867 (A253565 n).toNat

end

end A335420.P13556313676764327853

namespace A335420

/-- `A322867(A253565(n))` -/
def P13556313676764327853.Spec : Prop :=
  ∀ n, P13556313676764327853.a n = A335420 n

end A335420

/-! ## A335420.P11547517388504289607

`A000005(A001316(A163511(n))/2)`
-/

namespace A335420.P11547517388504289607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((A001316 (A163511 n).toNat : ℚ) / 2)).toNat

end

end A335420.P11547517388504289607

namespace A335420

/-- `A000005(A001316(A163511(n))/2)` -/
def P11547517388504289607.Spec : Prop :=
  ∀ n, P11547517388504289607.a n = A335420 n

end A335420

/-! ## A335420.P1359787870109379668

`∑{d}[A001316(A163511(n)), A037834(#)]`
-/

namespace A335420.P1359787870109379668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A163511 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A037834 d

end

end A335420.P1359787870109379668

namespace A335420

/-- `∑{d}[A001316(A163511(n)), A037834(#)]` -/
def P1359787870109379668.Spec : Prop :=
  ∀ n, P1359787870109379668.a n = A335420 n

end A335420

/-! ## A335420.P12550401295145533017

`∑{e}[A335422(n), #]`
-/

namespace A335420.P12550401295145533017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335422 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A335420.P12550401295145533017

namespace A335420

/-- `∑{e}[A335422(n), #]` -/
def P12550401295145533017.Spec : Prop :=
  ∀ n, (P12550401295145533017.a n : ℤ) = A335420 n

end A335420

/-! ## A335420.P210063078138910396

`A048881(2*A163511(n))`
-/

namespace A335420.P210063078138910396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (2 * A163511 n).toNat

end

end A335420.P210063078138910396

namespace A335420

/-- `A048881(2*A163511(n))` -/
def P210063078138910396.Spec : Prop :=
  ∀ n, P210063078138910396.a n = A335420 n

end A335420

/-! ## A335420.P15300107128287576285

`A279345(A279342(A279338(A279342(n))))`
-/

namespace A335420.P15300107128287576285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279345 (A279342 (A279338 (A279342 n).toNat).toNat).toNat

end

end A335420.P15300107128287576285

namespace A335420

/-- `A279345(A279342(A279338(A279342(n))))` -/
def P15300107128287576285.Spec : Prop :=
  ∀ n, P15300107128287576285.a n = A335420 n

end A335420

/-! ## A335420.P1488325621389578332

`A279346(A279344(A279338(A279342(2*n))))`
-/

namespace A335420.P1488325621389578332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279346 (A279344 (A279338 (A279342 (2 * n)).toNat).toNat).toNat

end

end A335420.P1488325621389578332

namespace A335420

/-- `A279346(A279344(A279338(A279342(2*n))))` -/
def P1488325621389578332.Spec : Prop :=
  ∀ n, P1488325621389578332.a n = A335420 n

end A335420

/-! ## A335420.P12858281243762853879

`A254044(A245612(n))`
-/

namespace A335420.P12858281243762853879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254044 (A245612 n).toNat

end

end A335420.P12858281243762853879

namespace A335420

/-- `A254044(A245612(n))` -/
def P12858281243762853879.Spec : Prop :=
  ∀ n, P12858281243762853879.a n = A335420 n

end A335420

/-!
# A335421: Lexicographically earliest infinite sequence such that a(i) = a(j) => A046523(A335422(i)) = A046523(A335422(j)) for all i, j >= 0.

The programs for A335421, there is no canonical definition to state claims against.
-/

/-! ## A335421.P7358528069638322560

`A024698(A103391(n+1)%A138025(n+1))`
-/

namespace A335421.P7358528069638322560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024698 (Int.tmod (A103391 (n + 1)) (A138025 (n + 1))).toNat

end

end A335421.P7358528069638322560

/-! ## A335421.P8689667135575286460

`A055980(A000032(A227140(n)))`
-/

namespace A335421.P8689667135575286460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055980 (A000032 (A227140 n).toNat).toNat

end

end A335421.P8689667135575286460

/-! ## A335421.P13583657693022005138

`A134021(A000045(sqrt(A191871(n))))`
-/

namespace A335421.P13583657693022005138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134021 (A000045 (SequenceMachineLib.roundAway (Real.sqrt (A191871 n : ℝ))).toNat).toNat

end

end A335421.P13583657693022005138

/-! ## A335421.P11598400834479975216

`A336160(Δ[A007664(n)]²*A028310(n))`
-/

namespace A335421.P11598400834479975216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336160 ((f1 (n + 1) - f1 n) ^ 2 * A028310 n).toNat

end

end A335421.P11598400834479975216

/-! ## A335421.P4760383691848719438

`∏{e}[A000079(n), A336160(#)]`
-/

namespace A335421.P4760383691848719438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A336160 (Nat.factorization (f1 n).natAbs p)

end

end A335421.P4760383691848719438

/-!
# A335422: a(n) = A005940(1+A163511(n)).

The programs for A335422, the canonical program `A335422.P5576709600895955365` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335422 has offset 0).

The definition of A335422 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A163511, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A335422.P5576709600895955365

`A005940(1+A163511(n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A335422

/-- `A005940(1+A163511(n))` -/
def P5576709600895955365.Spec : Prop :=
  ∀ n, P5576709600895955365.a n = A335422 n

theorem P5576709600895955365.correct : P5576709600895955365.Spec := by
  intro n
  simp only [A335422]

end A335422

/-! ## A335422.P2456151195915088979

`A322863(A253565(n))`
-/

namespace A335422.P2456151195915088979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322863 (A253565 n).toNat

end

end A335422.P2456151195915088979

namespace A335422

/-- `A322863(A253565(n))` -/
def P2456151195915088979.Spec : Prop :=
  ∀ n, P2456151195915088979.a n = A335422 n

end A335422

/-! ## A335422.P1020472035388072703

`A163511(A054429(A163511(n)))`
-/

namespace A335422.P1020472035388072703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163511 (A054429 (A163511 n).toNat).toNat

end

end A335422.P1020472035388072703

namespace A335422

/-- `A163511(A054429(A163511(n)))` -/
def P1020472035388072703.Spec : Prop :=
  ∀ n, P1020472035388072703.a n = A335422 n

end A335422

/-! ## A335422.P14699302993680941013

`A279338(A279344(A279338(A279342(n))))`
-/

namespace A335422.P14699302993680941013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279338 (A279344 (A279338 (A279342 n).toNat).toNat).toNat

end

end A335422.P14699302993680941013

namespace A335422

/-- `A279338(A279344(A279338(A279342(n))))` -/
def P14699302993680941013.Spec : Prop :=
  ∀ n, P14699302993680941013.a n = A335422 n

end A335422

/-! ## A335422.P12927220724265906312

`A366275(A057889(A054429(A366275(A057889(n)))))`
-/

namespace A335422.P12927220724265906312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366275 (A057889 (A054429 (A366275 (A057889 n).toNat).toNat).toNat).toNat

end

end A335422.P12927220724265906312

namespace A335422

/-- `A366275(A057889(A054429(A366275(A057889(n)))))` -/
def P12927220724265906312.Spec : Prop :=
  ∀ n, P12927220724265906312.a n = A335422 n

end A335422

/-! ## A335422.P12762404163309358736

`A250246(A252753(A250246(A252755(n))))`
-/

namespace A335422.P12762404163309358736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250246 (A252753 (A250246 (A252755 n).toNat).toNat).toNat

end

end A335422.P12762404163309358736

namespace A335422

/-- `A250246(A252753(A250246(A252755(n))))` -/
def P12762404163309358736.Spec : Prop :=
  ∀ n, P12762404163309358736.a n = A335422 n

end A335422

/-! ## A335422.P4227280217342393826

`A108548(A332815(A108548(A332817(n))))`
-/

namespace A335422.P4227280217342393826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108548 (A332815 (A108548 (A332817 n).toNat).toNat).toNat

end

end A335422.P4227280217342393826

namespace A335422

/-- `A108548(A332815(A108548(A332817(n))))` -/
def P4227280217342393826.Spec : Prop :=
  ∀ n, P4227280217342393826.a n = A335422 n

end A335422

/-!
# A335423: a(n) = A005940(1+A248663(n)).

The programs for A335423, the canonical program `A335423.P2092863953169735259` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335423 has offset 1).

The definition of A335423 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A335423.P2092863953169735259

`A005940(1+A248663(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A335423

/-- `A005940(1+A248663(n+1))` -/
def P2092863953169735259.Spec : Prop :=
  ∀ n, P2092863953169735259.a n = A335423 (n + 1)

theorem P2092863953169735259.correct : P2092863953169735259.Spec := by
  intro n
  simp only [A335423, Nat.add_sub_cancel]

end A335423

/-! ## A335423.P7566286795322340678

`A005940(1+A048675(A007913(n+1)))`
-/

namespace A335423.P7566286795322340678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (1 + A048675 (A007913 (n + 1)).toNat).toNat

end

end A335423.P7566286795322340678

namespace A335423

/-- `A005940(1+A048675(A007913(n+1)))` -/
def P7566286795322340678.Spec : Prop :=
  ∀ n, P7566286795322340678.a n = A335423 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P7566286795322340678.correct : P7566286795322340678.Spec := by
  sequence_tactic Tactics.offset_window_closers [A335423] [A335423.P7566286795322340678.a, A335423.P2092863953169735259.a] []

end A335423

/-! ## A335423.P16240327246998197249

`A347120(Δ[A069891(n)])`
-/

namespace A335423.P16240327246998197249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069891 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347120 (f1 (n + 1) - f1 n).toNat

end

end A335423.P16240327246998197249

namespace A335423

/-- `A347120(Δ[A069891(n)])` -/
def P16240327246998197249.Spec : Prop :=
  ∀ n, P16240327246998197249.a n = A335423 (n + 1)

end A335423

/-! ## A335423.P7677306815069111572

`A000188(A332449(A007913(A000188(A000290(n+1)))))`
-/

namespace A335423.P7677306815069111572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (A332449 (A007913 (A000188 (A000290 (n + 1)).toNat).toNat).toNat).toNat

end

end A335423.P7677306815069111572

namespace A335423

/-- `A000188(A332449(A007913(A000188(A000290(n+1)))))` -/
def P7677306815069111572.Spec : Prop :=
  ∀ n, P7677306815069111572.a n = A335423 (n + 1)

end A335423

/-!
# A335424: Lexicographically earliest infinite sequence such that a(i) = a(j) => A046523(A335423(i)) = A046523(A335423(j)) for all i, j >= 1.

The programs for A335424, there is no canonical definition to state claims against.
-/

/-! ## A335424.P6971257157058515794

`A322868(A007913(n+1))`
-/

namespace A335424.P6971257157058515794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322868 (A007913 (n + 1)).toNat

end

end A335424.P6971257157058515794

/-! ## A335424.P8698923928608773564

`A322868((n+1)/∑{#}[n, floor((#+1)²/(n+1))-floor(((#+1)²-1)/(n+1))]²)`
-/

namespace A335424.P8698923928608773564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322868 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (((∑ k ∈ Finset.range (f1 n + 1), (⌊((k + 1) ^ 2 : ℚ) / (n + 1 : ℚ)⌋ - ⌊(((k + 1) ^ 2 : ℤ) - 1 : ℚ) / (n + 1 : ℚ)⌋)) ^ 2 : ℤ) : ℚ))).toNat

end

end A335424.P8698923928608773564

/-! ## A335424.P5272315967552115922

`A286622(A248663(n+1))`
-/

namespace A335424.P5272315967552115922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286622 (A248663 (n + 1)).toNat

end

end A335424.P5272315967552115922

/-! ## A335424.P10872419514110511439

`A286589(A248663(n+1))`
-/

namespace A335424.P10872419514110511439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286589 (A248663 (n + 1)).toNat

end

end A335424.P10872419514110511439

/-! ## A335424.P18174060099586142800

`A245564(A248663(n+1))`
-/

namespace A335424.P18174060099586142800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245564 (A248663 (n + 1)).toNat

end

end A335424.P18174060099586142800

/-!
# A335425: Lexicographically earliest infinite sequence such that a(i) = a(j) => A000188(i) = A000188(j) and A335424(i) = A335424(j) for all i, j >= 1.

The programs for A335425, there is no canonical definition to state claims against.
-/

/-! ## A335425.P16329763322066272190

`∑{e}[C(2*(n+1), A085392(n+1)), #]`
-/

namespace A335425.P16329763322066272190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * (n + 1)) (A085392 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A335425.P16329763322066272190

/-! ## A335425.P13491464033469210098

`A046951(A244884(n))+∑{e}[n+1, #]`
-/

namespace A335425.P13491464033469210098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (A244884 n).toNat + ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)

end

end A335425.P13491464033469210098

/-! ## A335425.P4355415850195359430

`A348940(A055588(n))+∑{e}[n+1, #]`
-/

namespace A335425.P4355415850195359430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348940 (A055588 n).toNat + ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)

end

end A335425.P4355415850195359430

/-! ## A335425.P14730871238281998833

`A299701(n+1)+A285006(A209874(n))`
-/

namespace A335425.P14730871238281998833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299701 (n + 1) + A285006 (A209874 n).toNat

end

end A335425.P14730871238281998833

/-!
# A335426: a(1) = 0; thereafter a(2^(2^k)) = 0 for k > 0, and for other even numbers n, a(n) = 1+a(n/2), and for odd numbers n, a(n) = 2*a(A064989(n)).

The programs for A335426, there is no canonical definition to state claims against.
-/

/-! ## A335426.P16071625908459756613

`A048675(n+1)%A071044(A253564(n+1))`
-/

namespace A335426.P16071625908459756613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048675 (n + 1)) (A071044 (A253564 (n + 1)).toNat)

end

end A335426.P16071625908459756613

/-! ## A335426.P1025395855834619238

`A048675(n+1)%A064611(A007913(n+1))`
-/

namespace A335426.P1025395855834619238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048675 (n + 1)) (A064611 (A007913 (n + 1)).toNat)

end

end A335426.P1025395855834619238

/-! ## A335426.P10750234912018660633

`A248663(n+1)+A175099(A300830(n+1))`
-/

namespace A335426.P10750234912018660633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248663 (n + 1) + A175099 (A300830 (n + 1)).toNat

end

end A335426.P10750234912018660633

/-! ## A335426.P1731649179500168692

`A275962(A293214(n+1))+A248663(n+1)`
-/

namespace A335426.P1731649179500168692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275962 (A293214 (n + 1)).toNat + A248663 (n + 1)

end

end A335426.P1731649179500168692

/-! ## A335426.P7927932696227279404

`A248663(n+1)+A036875(A323507(n))`
-/

namespace A335426.P7927932696227279404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248663 (n + 1) + A036875 (A323507 n).toNat

end

end A335426.P7927932696227279404

/-!
# A335427: a(1) = 0; for k >= 2, a(prime(k)) = 0, a(k^2) = 2 * a(k); otherwise a(n) = a(A334870(n)) + 1.

The programs for A335427, there is no canonical definition to state claims against.
-/

/-! ## A335427.P13693716370281850062

`A001221(gcd(A099307(n+1), A290073(n)))`
-/

namespace A335427.P13693716370281850062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Int.gcd (A099307 (n + 1)) (A290073 n))

end

end A335427.P13693716370281850062

/-! ## A335427.P6545065812024101991

`A357499(A075303(n))`
-/

namespace A335427.P6545065812024101991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357499 (A075303 n).toNat

end

end A335427.P6545065812024101991

/-! ## A335427.P8150795051070861147

`A198062(A292268(n))`
-/

namespace A335427.P8150795051070861147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198062 (A292268 n).toNat

end

end A335427.P8150795051070861147

/-! ## A335427.P5191057967484211027

`A133565(A282417(n+1))`
-/

namespace A335427.P5191057967484211027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133565 (A282417 (n + 1)).toNat

end

end A335427.P5191057967484211027

/-!
# A335428: Prime exponent of the first Fermi-Dirac factor (number of form p^(2^k), A050376) reached, when starting from n and iterating with A334870, with a(1) = 0.

The programs for A335428, the canonical program `A335428.P259196799183802329` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335428 has offset 1).

The definition of A335428 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 316 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A335428.P6724048385381701716

`A020639(A013599(n))-A112227(A317946(n+1))`
-/

namespace A335428.P6724048385381701716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A013599 n).toNat - A112227 (A317946 (n + 1)).toNat

end

end A335428.P6724048385381701716

namespace A335428

/-- `A020639(A013599(n))-A112227(A317946(n+1))` -/
def P6724048385381701716.Spec : Prop :=
  ∀ n, P6724048385381701716.a n = A335428 (n + 1)

end A335428

/-! ## A335428.P259196799183802329

`A020639(A002618(n+1))-A112227(A317946(n+1))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A335428

/-- `A020639(A002618(n+1))-A112227(A317946(n+1))` -/
def P259196799183802329.Spec : Prop :=
  ∀ n, P259196799183802329.a n = A335428 (n + 1)

theorem P259196799183802329.correct : P259196799183802329.Spec := by
  intro n
  simp only [A335428, Nat.add_sub_cancel]

end A335428

/-! ## A335428.P13455086700380921283

`A020639(A000132(n))-A112227(A317946(n+1))`
-/

namespace A335428.P13455086700380921283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000132 n).toNat - A112227 (A317946 (n + 1)).toNat

end

end A335428.P13455086700380921283

namespace A335428

/-- `A020639(A000132(n))-A112227(A317946(n+1))` -/
def P13455086700380921283.Spec : Prop :=
  ∀ n, P13455086700380921283.a n = A335428 (n + 1)

end A335428

/-! ## A335428.P16639625903244502057

`A317934(A125754(A317934(n+1)))%A032302(n)`
-/

namespace A335428.P16639625903244502057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A317934 (A125754 (A317934 (n + 1)).toNat).toNat) (A032302 n)

end

end A335428.P16639625903244502057

namespace A335428

/-- `A317934(A125754(A317934(n+1)))%A032302(n)` -/
def P16639625903244502057.Spec : Prop :=
  ∀ n, P16639625903244502057.a n = A335428 (n + 1)

end A335428

/-! ## A335428.P10349312125919090618

`A317934(A207111(A317934(n+1)))%A000124(n)`
-/

namespace A335428.P10349312125919090618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A317934 (A207111 (A317934 (n + 1)).toNat).toNat) (A000124 n)

end

end A335428.P10349312125919090618

namespace A335428

/-- `A317934(A207111(A317934(n+1)))%A000124(n)` -/
def P10349312125919090618.Spec : Prop :=
  ∀ n, P10349312125919090618.a n = A335428 (n + 1)

end A335428

/-! ## A335428.P17694585244884520898

`A040000(n²)-A112227(A317946(n+1))`
-/

namespace A335428.P17694585244884520898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 (n ^ 2) - A112227 (A317946 (n + 1)).toNat

end

end A335428.P17694585244884520898

namespace A335428

/-- `A040000(n²)-A112227(A317946(n+1))` -/
def P17694585244884520898.Spec : Prop :=
  ∀ n, P17694585244884520898.a n = A335428 (n + 1)

end A335428

/-! ## A335428.P14962885099795680810

`A014963(A102376(n))-A112227(A317946(n+1))`
-/

namespace A335428.P14962885099795680810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A102376 n).toNat - A112227 (A317946 (n + 1)).toNat

end

end A335428.P14962885099795680810

namespace A335428

/-- `A014963(A102376(n))-A112227(A317946(n+1))` -/
def P14962885099795680810.Spec : Prop :=
  ∀ n, P14962885099795680810.a n = A335428 (n + 1)

end A335428

/-! ## A335428.P17607901801894279821

`and(A130321(A317946(n+1)), A198277(n))`
-/

namespace A335428.P17607901801894279821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A130321 (A317946 (n + 1)).toNat) (A198277 n)

end

end A335428.P17607901801894279821

namespace A335428

/-- `and(A130321(A317946(n+1)), A198277(n))` -/
def P17607901801894279821.Spec : Prop :=
  ∀ n, P17607901801894279821.a n = A335428 (n + 1)

end A335428

/-!
# A335429: Partial sums of A329697.

The programs for A335429, the canonical program `A335429.P967647323544039556` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335429 has offset 1).

The definition of A335429 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A329697, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A335429.P967647323544039556

`A329697(n+1)+a(n-1)` with `a(0)=0, a(1)=0, a(2)=1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A335429

/-- `A329697(n+1)+a(n-1)` -/
def P967647323544039556.Spec : Prop :=
  ∀ n, P967647323544039556.a n = A335429 (n + 1)

theorem P967647323544039556.correct : P967647323544039556.Spec := by
  intro n
  simp only [A335429, Nat.add_sub_cancel]

end A335429

/-! ## A335429.P1356566770305171172

`A335860(n+1)-A053044(n+1)`
-/

namespace A335429.P1356566770305171172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335860 (n + 1) - A053044 (n + 1)

end

end A335429.P1356566770305171172

namespace A335429

/-- `A335860(n+1)-A053044(n+1)` -/
def P1356566770305171172.Spec : Prop :=
  ∀ n, P1356566770305171172.a n = A335429 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1356566770305171172.correct : P1356566770305171172.Spec := by
  sequence_tactic Tactics.unfold_references [A335429] [A335429.P1356566770305171172.a, A335429.P967647323544039556.a] [A053044, A053044.P12715760243015014670.a, A329697, A329697.P2581860713454041978.a, A335860, A335860.P17749243859278538825.a, A004526, A004526.P10084182425416171735.a, A060606, A060606.P8446617235737320077.a, A087436, A087436.P13287701826401831056.a, A336466, A336466.P16200719452775638290.a, A000265, A000265.P16482698636471710744.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003958, A003958.P196685604458257440.a, A007814, A007814.P13537437864234730737.a, A060605, A060605.P5019509305243332605.f2, A060605.P5019509305243332605.f3, A060605.P5019509305243332605.f1, A060605.P5019509305243332605.a, A001511, A001511.P17146462531039486101.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a] {features := []}

end A335429

/-! ## A335429.P14081103402469066498

`∑[A329697(1+n)]`
-/

namespace A335429.P14081103402469066498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329697 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335429.P14081103402469066498

namespace A335429

/-- `∑[A329697(1+n)]` -/
def P14081103402469066498.Spec : Prop :=
  ∀ n, P14081103402469066498.a n = A335429 (n + 1)

end A335429

/-! ## A335429.P16935466976567799971

`∑[∑[A334091(n+1)]]`
-/

namespace A335429.P16935466976567799971
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334091 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335429.P16935466976567799971

namespace A335429

/-- `∑[∑[A334091(n+1)]]` -/
def P16935466976567799971.Spec : Prop :=
  ∀ n, P16935466976567799971.a n = A335429 (n + 1)

end A335429

/-! ## A335429.P3460601005112167650

`∑[A064097(n+1)-A064415(n+1)]`
-/

namespace A335429.P3460601005112167650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064097 (n + 1) - A064415 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335429.P3460601005112167650

namespace A335429

/-- `∑[A064097(n+1)-A064415(n+1)]` -/
def P3460601005112167650.Spec : Prop :=
  ∀ n, P3460601005112167650.a n = A335429 (n + 1)

end A335429

/-! ## A335429.P13322946824066817616

`∑[A334861(n+1)-A331410(n+1)]`
-/

namespace A335429.P13322946824066817616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334861 (n + 1) - A331410 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335429.P13322946824066817616

namespace A335429

/-- `∑[A334861(n+1)-A331410(n+1)]` -/
def P13322946824066817616.Spec : Prop :=
  ∀ n, P13322946824066817616.a n = A335429 (n + 1)

end A335429

/-! ## A335429.P10973276067198317196

`∑[A331410(n+1)-A335877(n+1)]`
-/

namespace A335429.P10973276067198317196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331410 (n + 1) - A335877 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335429.P10973276067198317196

namespace A335429

/-- `∑[A331410(n+1)-A335877(n+1)]` -/
def P10973276067198317196.Spec : Prop :=
  ∀ n, P10973276067198317196.a n = A335429 (n + 1)

end A335429

/-! ## A335429.P937183761760289986

`∑[∑[A334090(n+1)-A334195(n+1)]]`
-/

namespace A335429.P937183761760289986
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334090 (n + 1) - A334195 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335429.P937183761760289986

namespace A335429

/-- `∑[∑[A334090(n+1)-A334195(n+1)]]` -/
def P937183761760289986.Spec : Prop :=
  ∀ n, P937183761760289986.a n = A335429 (n + 1)

end A335429

/-! ## A335429.P16929109167416459414

`∑[A099812(n+1)+A336469(n+1)-1]`
-/

namespace A335429.P16929109167416459414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099812 (n + 1) + (A336469 (n + 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335429.P16929109167416459414

namespace A335429

/-- `∑[A099812(n+1)+A336469(n+1)-1]` -/
def P16929109167416459414.Spec : Prop :=
  ∀ n, P16929109167416459414.a n = A335429 (n + 1)

end A335429

/-! ## A335429.P11131821033869403171

`∑[A336469(n+1)+A001221(2*(n+1))-1]`
-/

namespace A335429.P11131821033869403171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336469 (n + 1) + (A001221 (2 * (n + 1)) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335429.P11131821033869403171

namespace A335429

/-- `∑[A336469(n+1)+A001221(2*(n+1))-1]` -/
def P11131821033869403171.Spec : Prop :=
  ∀ n, P11131821033869403171.a n = A335429 (n + 1)

end A335429

/-!
# A335431: Numbers of the form q*(2^k), where q is one of the Mersenne primes (A000668) and k >= 0.

The programs for A335431, the canonical program `A335431.P1130457591279741781` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335431 has offset 1).

The definition of A335431 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 610 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A335431.P1130457591279741781

`∩[A054784(n+1), A175332(n+1)]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A335431

/-- `∩[A054784(n+1), A175332(n+1)]` -/
def P1130457591279741781.Spec : Prop :=
  ∀ n, (P1130457591279741781.a n : ℤ) = A335431 (n + 1)

theorem P1130457591279741781.correct : P1130457591279741781.Spec := by
  intro n
  simp only [A335431, Nat.add_sub_cancel]

end A335431

/-! ## A335431.P17806642044662603582

`∩[A054784(n+1), A238246(n+1)]`
-/

namespace A335431.P17806642044662603582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054784 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238246 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A335431.P17806642044662603582

namespace A335431

/-- `∩[A054784(n+1), A238246(n+1)]` -/
def P17806642044662603582.Spec : Prop :=
  ∀ n, (P17806642044662603582.a n : ℤ) = A335431 (n + 1)

end A335431

/-! ## A335431.P17091217739040868550

`∩[A023758(n+1), A365422(n+1)]`
-/

namespace A335431.P17091217739040868550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023758 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A335431.P17091217739040868550

namespace A335431

/-- `∩[A023758(n+1), A365422(n+1)]` -/
def P17091217739040868550.Spec : Prop :=
  ∀ n, (P17091217739040868550.a n : ℤ) = A335431 (n + 1)

end A335431

/-! ## A335431.P15266228142974275569

`∩[A054784(n+1), A365422(n+1)]`
-/

namespace A335431.P15266228142974275569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054784 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A335431.P15266228142974275569

namespace A335431

/-- `∩[A054784(n+1), A365422(n+1)]` -/
def P15266228142974275569.Spec : Prop :=
  ∀ n, (P15266228142974275569.a n : ℤ) = A335431 (n + 1)

end A335431

/-! ## A335431.P11183285401047257371

`∩[A129523(n+1), A365422(n+1)]`
-/

namespace A335431.P11183285401047257371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129523 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A335431.P11183285401047257371

namespace A335431

/-- `∩[A129523(n+1), A365422(n+1)]` -/
def P11183285401047257371.Spec : Prop :=
  ∀ n, (P11183285401047257371.a n : ℤ) = A335431 (n + 1)

end A335431

/-! ## A335431.P18384151525085055074

`∩[A175326(n+1), A365422(n+1)]`
-/

namespace A335431.P18384151525085055074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175326 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A335431.P18384151525085055074

namespace A335431

/-- `∩[A175326(n+1), A365422(n+1)]` -/
def P18384151525085055074.Spec : Prop :=
  ∀ n, (P18384151525085055074.a n : ℤ) = A335431 (n + 1)

end A335431

/-! ## A335431.P4635576984671337168

`∩[A175332(n+1), A365422(n+1)]`
-/

namespace A335431.P4635576984671337168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175332 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A335431.P4635576984671337168

namespace A335431

/-- `∩[A175332(n+1), A365422(n+1)]` -/
def P4635576984671337168.Spec : Prop :=
  ∀ n, (P4635576984671337168.a n : ℤ) = A335431 (n + 1)

end A335431

/-! ## A335431.P17886216854768704195

`∩[A295235(n+1), A365422(n+1)]`
-/

namespace A335431.P17886216854768704195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A335431.P17886216854768704195

namespace A335431

/-- `∩[A295235(n+1), A365422(n+1)]` -/
def P17886216854768704195.Spec : Prop :=
  ∀ n, (P17886216854768704195.a n : ℤ) = A335431 (n + 1)

end A335431

/-! ## A335431.P16331989214640760615

`∩[A277704(n+1), A365422(n+1)]`
-/

namespace A335431.P16331989214640760615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277704 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A335431.P16331989214640760615

namespace A335431

/-- `∩[A277704(n+1), A365422(n+1)]` -/
def P16331989214640760615.Spec : Prop :=
  ∀ n, (P16331989214640760615.a n : ℤ) = A335431 (n + 1)

end A335431

/-! ## A335431.P2854066694045689504

`∩[A300630(n+1), A365422(n+1)]`
-/

namespace A335431.P2854066694045689504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300630 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A335431.P2854066694045689504

namespace A335431

/-- `∩[A300630(n+1), A365422(n+1)]` -/
def P2854066694045689504.Spec : Prop :=
  ∀ n, (P2854066694045689504.a n : ℤ) = A335431 (n + 1)

end A335431

/-!
# A335432: Number of anti-run permutations of the prime indices of Mersenne numbers A000225(n) = 2^n - 1.

The programs for A335432, there is no canonical definition to state claims against.
-/

/-! ## A335432.P2966199605276459635

`A335452(A000225(n+1))`
-/

namespace A335432.P2966199605276459635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335452 (A000225 (n + 1)).toNat

end

end A335432.P2966199605276459635

/-! ## A335432.P9705056022012315820

`A336105(n+1)-A336104(n+1)`
-/

namespace A335432.P9705056022012315820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336105 (n + 1) - A336104 (n + 1)

end

end A335432.P9705056022012315820

/-! ## A335432.P12844421502555048081

`A382857(A278240(n+1))`
-/

namespace A335432.P12844421502555048081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382857 (A278240 (n + 1)).toNat

end

end A335432.P12844421502555048081

/-! ## A335432.P10250308886346699796

`A008480(A278240(n+1))-A336104(n+1)`
-/

namespace A335432.P10250308886346699796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (A278240 (n + 1)).toNat - A336104 (n + 1)

end

end A335432.P10250308886346699796

/-! ## A335432.P15306700268909279827

`A335452(∑[2^n])`
-/

namespace A335432.P15306700268909279827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335452 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A335432.P15306700268909279827

/-!
# A335433: Numbers whose multiset of prime indices is separable.

The programs for A335433, there is no canonical definition to state claims against.
-/

/-! ## A335433.P17651414618681177778

`comp[A335448(1+n)-1]+1`
-/

namespace A335433.P17651414618681177778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335448 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A335433.P17651414618681177778

/-! ## A335433.P5070369683065843371

`comp[∪[A335448(n+1), A005319(n)²]]`
-/

namespace A335433.P5070369683065843371
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335448 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005319 n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A335433.P5070369683065843371

/-! ## A335433.P4582867596982210135

`comp[∪[A335448(n+1), A115771(n)²]]`
-/

namespace A335433.P4582867596982210135
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335448 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115771 n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A335433.P4582867596982210135

/-! ## A335433.P9014783997795513746

`eq[0, A374246(n+1)]+1`
-/

namespace A335433.P9014783997795513746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374246 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A335433.P9014783997795513746

/-! ## A335433.P14755909010336859989

`eq[0, A374248(n+1)]+1`
-/

namespace A335433.P14755909010336859989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374248 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A335433.P14755909010336859989

/-! ## A335433.P3784018246431689381

`lt[0, A335452(1+n)]+1`
-/

namespace A335433.P3784018246431689381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335452 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A335433.P3784018246431689381

/-! ## A335433.P8096085202992207645

`lt[A000007(n), A335452(A028310(n))]`
-/

namespace A335433.P8096085202992207645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335452 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A335433.P8096085202992207645

/-! ## A335433.P4823139296008821219

`comp[∪[A001248(n+1), A345193(n+1)]-1]+1`
-/

namespace A335433.P4823139296008821219
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345193 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A335433.P4823139296008821219

/-! ## A335433.P5484851527973937103

`comp[A345171(A112798(3*n+2))-1]+1`
-/

namespace A335433.P5484851527973937103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345171 (A112798 (3 * n + 2)).toNat - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A335433.P5484851527973937103

/-! ## A335433.P17241977695989553152

`∪[A212167(n+1), A352240(A274426(3*n+2))]`
-/

namespace A335433.P17241977695989553152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212167 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352240 (A274426 (3 * n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335433.P17241977695989553152

/-!
# A335434: Number of separable factorizations of n into factors > 1.

The programs for A335434, there is no canonical definition to state claims against.
-/

/-! ## A335434.P3217080576677350699

`Δ[A096276(n)]-A333487(n+1)`
-/

namespace A335434.P3217080576677350699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096276 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A333487 (n + 1)

end

end A335434.P3217080576677350699

/-! ## A335434.P3481587499544805324

`A001055(1+n)-A333487(n+1)`
-/

namespace A335434.P3481587499544805324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (1 + n) - A333487 (n + 1)

end

end A335434.P3481587499544805324

/-! ## A335434.P5656140856860730421

`A028422(n+1)+1-A333487(n+1)`
-/

namespace A335434.P5656140856860730421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028422 (n + 1) + 1 - A333487 (n + 1)

end

end A335434.P5656140856860730421

/-! ## A335434.P1841845129878817627

`A050322(A101296(n+1))-A333487(n+1)`
-/

namespace A335434.P1841845129878817627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050322 (A101296 (n + 1)).toNat - A333487 (n + 1)

end

end A335434.P1841845129878817627

/-!
# A335435: Triangle read by rows: T(n,k) is the least degree of a polynomial interpolating (i, prime(i)) for i from k to n.

The programs for A335435, there is no canonical definition to state claims against.
-/

/-! ## A335435.P9643638694198972773

`A025581(n)-A010052(A178357(n+1))`
-/

namespace A335435.P9643638694198972773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n - A010052 (A178357 (n + 1)).toNat

end

end A335435.P9643638694198972773

/-! ## A335435.P5563449314335829060

`A025660(n+1)-A010052(A178357(n+1))`
-/

namespace A335435.P5563449314335829060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025660 (n + 1) - A010052 (A178357 (n + 1)).toNat

end

end A335435.P5563449314335829060

/-! ## A335435.P5476866704635101589

`A025683(n+1)-A010052(A178357(n+1))`
-/

namespace A335435.P5476866704635101589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025683 (n + 1) - A010052 (A178357 (n + 1)).toNat

end

end A335435.P5476866704635101589

/-! ## A335435.P15852027280821039228

`val(A036561(n), 2)-A010052(A178357(n+1))`
-/

namespace A335435.P15852027280821039228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A036561 n).toNat 2 : ℤ) - A010052 (A178357 (n + 1)).toNat

end

end A335435.P15852027280821039228

/-! ## A335435.P2757180937440125383

`A025581(n)+A010052(A178357(n+1))*A057428(n)`
-/

namespace A335435.P2757180937440125383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n + A010052 (A178357 (n + 1)).toNat * A057428 n

end

end A335435.P2757180937440125383

/-! ## A335435.P2723274302425566896

`A025581(n)-A216280(A139538(n+1))`
-/

namespace A335435.P2723274302425566896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n - A216280 (A139538 (n + 1)).toNat

end

end A335435.P2723274302425566896

/-!
# A335436: Triangle read by rows: T(n,k) = 2*n+1 for k = 0 and otherwise T(n,k) = Sum_{i=n-k..n, j=0..i-n+k, i<>n or j<>k} T(i,j).

The programs for A335436, there is no canonical definition to state claims against.
-/

/-! ## A335436.P3424076579952650344

`A054144(n)+A053199(n)`
-/

namespace A335436.P3424076579952650344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054144 n + A053199 n

end

end A335436.P3424076579952650344

/-! ## A335436.P16331477980404275563

`A054144(comp[∑[n-1]])+A054144(n)`
-/

namespace A335436.P16331477980404275563
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054144 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) + A054144 n

end

end A335436.P16331477980404275563

/-! ## A335436.P2918547397947495299

`A003480(A002262(n))+2*A054144(n)`
-/

namespace A335436.P2918547397947495299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003480 (A002262 n).toNat + 2 * A054144 n

end

end A335436.P2918547397947495299

/-! ## A335436.P17290972278957768283

`2*A053199(n)-A003480(A002262(n))`
-/

namespace A335436.P17290972278957768283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A053199 n - A003480 (A002262 n).toNat

end

end A335436.P17290972278957768283

/-! ## A335436.P16752732094950267723

`A053199(n)-A054144(n)*A057428(n)`
-/

namespace A335436.P16752732094950267723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053199 n - A054144 n * A057428 n

end

end A335436.P16752732094950267723

/-!
# A335437: Numbers k with a partition into two distinct parts (s,t) such that k | s*t.

The programs for A335437, the canonical program `A335437.P5318909564445238416` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335437 has offset 1).

The definition of A335437 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A335437.P2224918486428860943

`eq[0, A114811(1+n)]+1`
-/

namespace A335437.P2224918486428860943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114811 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A335437.P2224918486428860943

namespace A335437

/-- `eq[0, A114811(1+n)]+1` -/
def P2224918486428860943.Spec : Prop :=
  ∀ n, (P2224918486428860943.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P6737070207810803963

`lt[2, A078771(n+1)]+1`
-/

namespace A335437.P6737070207810803963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078771 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A335437.P6737070207810803963

namespace A335437

/-- `lt[2, A078771(n+1)]+1` -/
def P6737070207810803963.Spec : Prop :=
  ∀ n, (P6737070207810803963.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P17615971599460613059

`lt[4, A008833(n+1)]+1`
-/

namespace A335437.P17615971599460613059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A335437.P17615971599460613059

namespace A335437

/-- `lt[4, A008833(n+1)]+1` -/
def P17615971599460613059.Spec : Prop :=
  ∀ n, (P17615971599460613059.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P5318909564445238416

`lt[A085384(n+1)², 1]+1`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A335437

/-- `lt[A085384(n+1)², 1]+1` -/
def P5318909564445238416.Spec : Prop :=
  ∀ n, (P5318909564445238416.a n : ℤ) = A335437 (n + 1)

theorem P5318909564445238416.correct : P5318909564445238416.Spec := by
  intro n
  simp only [A335437, Nat.add_sub_cancel]

end A335437

/-! ## A335437.P16075229765677521493

`eq[2, A085384(n+2)+2]+2`
-/

namespace A335437.P16075229765677521493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085384 (n + 2) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A335437.P16075229765677521493

namespace A335437

/-- `eq[2, A085384(n+2)+2]+2` -/
def P16075229765677521493.Spec : Prop :=
  ∀ n, (P16075229765677521493.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P8792539568450593766

`lt[A151800(n), A299149(n+1)]+1`
-/

namespace A335437.P8792539568450593766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299149 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A335437.P8792539568450593766

namespace A335437

/-- `lt[A151800(n), A299149(n+1)]+1` -/
def P8792539568450593766.Spec : Prop :=
  ∀ n, (P8792539568450593766.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P1587558112828277260

`∪[A038838(n+1), A046101(n+1)]`
-/

namespace A335437.P1587558112828277260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046101 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335437.P1587558112828277260

namespace A335437

/-- `∪[A038838(n+1), A046101(n+1)]` -/
def P1587558112828277260.Spec : Prop :=
  ∀ n, (P1587558112828277260.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P16396377160639237588

`∪[A038838(n+1), A048111(n+1)]`
-/

namespace A335437.P16396377160639237588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048111 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335437.P16396377160639237588

namespace A335437

/-- `∪[A038838(n+1), A048111(n+1)]` -/
def P16396377160639237588.Spec : Prop :=
  ∀ n, (P16396377160639237588.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P3250981932943514074

`∪[A048111(n+1), A307579(n+1)]`
-/

namespace A335437.P3250981932943514074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048111 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307579 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335437.P3250981932943514074

namespace A335437

/-- `∪[A048111(n+1), A307579(n+1)]` -/
def P3250981932943514074.Spec : Prop :=
  ∀ n, (P3250981932943514074.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P13486539403500976737

`∪[A048111(n+1), A319927(n+1)]`
-/

namespace A335437.P13486539403500976737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048111 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319927 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335437.P13486539403500976737

namespace A335437

/-- `∪[A048111(n+1), A319927(n+1)]` -/
def P13486539403500976737.Spec : Prop :=
  ∀ n, (P13486539403500976737.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P3297357522319296980

`∪[A038838(n+1), A375146(n+1)]`
-/

namespace A335437.P3297357522319296980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375146 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335437.P3297357522319296980

namespace A335437

/-- `∪[A038838(n+1), A375146(n+1)]` -/
def P3297357522319296980.Spec : Prop :=
  ∀ n, (P3297357522319296980.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P14257310108647233600

`∪[2*A046099(n+1), A038838(n+1)]`
-/

namespace A335437.P14257310108647233600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335437.P14257310108647233600

namespace A335437

/-- `∪[2*A046099(n+1), A038838(n+1)]` -/
def P14257310108647233600.Spec : Prop :=
  ∀ n, (P14257310108647233600.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P6653396899700931555

`∪[2*A048108(n+1), A038838(n+1)]`
-/

namespace A335437.P6653396899700931555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A048108 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335437.P6653396899700931555

namespace A335437

/-- `∪[2*A048108(n+1), A038838(n+1)]` -/
def P6653396899700931555.Spec : Prop :=
  ∀ n, (P6653396899700931555.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P8774634047970480293

`∪[2*A185359(n+1), A038838(n+1)]`
-/

namespace A335437.P8774634047970480293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A185359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335437.P8774634047970480293

namespace A335437

/-- `∪[2*A185359(n+1), A038838(n+1)]` -/
def P8774634047970480293.Spec : Prop :=
  ∀ n, (P8774634047970480293.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P12432363345877056186

`∩[A046790(n+1), A072903(n+1)]`
-/

namespace A335437.P12432363345877056186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046790 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072903 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A335437.P12432363345877056186

namespace A335437

/-- `∩[A046790(n+1), A072903(n+1)]` -/
def P12432363345877056186.Spec : Prop :=
  ∀ n, (P12432363345877056186.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P17449394458437373447

`lt[8, A057521(n+1)]+1`
-/

namespace A335437.P17449394458437373447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057521 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A335437.P17449394458437373447

namespace A335437

/-- `lt[8, A057521(n+1)]+1` -/
def P17449394458437373447.Spec : Prop :=
  ∀ n, (P17449394458437373447.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P2450414426056792921

`lt[val(n+1, 2), floor(n/∏{p}[n+1, #])]+1`
-/

namespace A335437.P2450414426056792921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℚ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A335437.P2450414426056792921

namespace A335437

/-- `lt[val(n+1, 2), floor(n/∏{p}[n+1, #])]+1` -/
def P2450414426056792921.Spec : Prop :=
  ∀ n, (P2450414426056792921.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P11748990664744995079

`lt[1, A057918(n+1)]+1`
-/

namespace A335437.P11748990664744995079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057918 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A335437.P11748990664744995079

namespace A335437

/-- `lt[1, A057918(n+1)]+1` -/
def P11748990664744995079.Spec : Prop :=
  ∀ n, (P11748990664744995079.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P12383369278890509623

`lt[2, A000188(1+n)]+1`
-/

namespace A335437.P12383369278890509623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A335437.P12383369278890509623

namespace A335437

/-- `lt[2, A000188(1+n)]+1` -/
def P12383369278890509623.Spec : Prop :=
  ∀ n, (P12383369278890509623.a n : ℤ) = A335437 (n + 1)

end A335437

/-! ## A335437.P11616934407388622586

`eq[6, 6%A035316(n+1)]+1`
-/

namespace A335437.P11616934407388622586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 6 (A035316 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A335437.P11616934407388622586

namespace A335437

/-- `eq[6, 6%A035316(n+1)]+1` -/
def P11616934407388622586.Spec : Prop :=
  ∀ n, (P11616934407388622586.a n : ℤ) = A335437 (n + 1)

end A335437

/-!
# A335438: Number of partitions of k_n into two distinct parts (s,t) such that k_n | s*t, where k_n = A335437(n).

The programs for A335438, the canonical program `A335438.P3356434190855580502` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335438 has offset 1).

The definition of A335438 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A335437, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A335438.P3356434190855580502

`floor((A000188(A335437(n+1))-1)/2)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A335438

/-- `floor((A000188(A335437(n+1))-1)/2)` -/
def P3356434190855580502.Spec : Prop :=
  ∀ n, P3356434190855580502.a n = A335438 (n + 1)

theorem P3356434190855580502.correct : P3356434190855580502.Spec := by
  intro n
  simp only [A335438, Nat.add_sub_cancel]

end A335438

/-! ## A335438.P12975375355426426366

`floor(A057918(A335437(n+1))/2)`
-/

namespace A335438.P12975375355426426366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A057918 (A335437 (n + 1)).toNat : ℚ) / 2⌋

end

end A335438.P12975375355426426366

namespace A335438

/-- `floor(A057918(A335437(n+1))/2)` -/
def P12975375355426426366.Spec : Prop :=
  ∀ n, P12975375355426426366.a n = A335438 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12975375355426426366.correct : P12975375355426426366.Spec := by
  sequence_tactic Tactics.unfold_references [A335438] [A335438.P12975375355426426366.a, A335438.P3356434190855580502.a] [A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A057918, A057918.P8779601029509101892.a, A335437, A335437.P5318909564445238416.f1, A335437.P5318909564445238416.f2, A335437.P5318909564445238416.a, A085384, A085384.P2352350841886618016.a, A000010, A000010.P4673923239450215316.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a] {features := []}

end A335438

/-! ## A335438.P9628788119511004915

`A321018(p?[A158611(A000188(n+1))])`
-/

namespace A335438.P9628788119511004915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A000188 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321018 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A335438.P9628788119511004915

namespace A335438

/-- `A321018(p?[A158611(A000188(n+1))])` -/
def P9628788119511004915.Spec : Prop :=
  ∀ n, P9628788119511004915.a n = A335438 (n + 1)

end A335438

/-! ## A335438.P18355238996578300210

`A001221(A398273(n+1)+A129405(3*n+2))`
-/

namespace A335438.P18355238996578300210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A398273 (n + 1) + A129405 (3 * n + 2)).toNat

end

end A335438.P18355238996578300210

namespace A335438

/-- `A001221(A398273(n+1)+A129405(3*n+2))` -/
def P18355238996578300210.Spec : Prop :=
  ∀ n, P18355238996578300210.a n = A335438 (n + 1)

end A335438

/-! ## A335438.P3891262662270453545

`A055874(Δ[record[A103489(n)]])`
-/

namespace A335438.P3891262662270453545
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103489 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055874 (f1 (n + 1) - f1 n).toNat

end

end A335438.P3891262662270453545

namespace A335438

/-- `A055874(Δ[record[A103489(n)]])` -/
def P3891262662270453545.Spec : Prop :=
  ∀ n, P3891262662270453545.a n = A335438 (n + 1)

end A335438

/-!
# A335439: a(n) = n*(n-1)/2 + 2^(n-1) - 1.

The programs for A335439, the canonical program `A335439.P4908253676086851328` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335439 has offset 1).

The definition of A335439 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*n/2+2^n-1` (program `A335439.P5018649547920828452`, by `A335439.P5018649547920828452.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A335439.P5018649547920828452

`(n+1)*n/2+2^n-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A335439.P5018649547920828452
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * n : ℚ) / 2 + (2 ^ n : ℚ) - 1

end

end A335439.P5018649547920828452

namespace A335439

/-- `(n+1)*n/2+2^n-1` -/
def P5018649547920828452.Spec : Prop :=
  ∀ n, P5018649547920828452.a n = (A335439 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5018649547920828452.correct : P5018649547920828452.Spec := by
  sequence_tactic Tactics.recursion_induction [A335439] [A335439.P5018649547920828452.a, A335439.P4908253676086851328.a] [] {seeds := 4, shifts := [1, 2, 3, 4], recursive := "canonical"}

end A335439

/-! ## A335439.P11914507344255922549

`ogf((2x-4x^2+x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A335439.P11914507344255922549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -4, 1] [1, -5, 9, -7, 2] n

end

end A335439.P11914507344255922549

namespace A335439

/-- `ogf((2x-4x^2+x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P11914507344255922549.Spec : Prop :=
  ∀ n, P11914507344255922549.a n = A335439 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11914507344255922549.correct : P11914507344255922549.Spec := by
  sequence_tactic Tactics.generating_function [A335439] [A335439.P11914507344255922549.a, A335439.P4908253676086851328.a] [] {numerator := [0, 2, -4, 1], denominator := [1, -5, 9, -7, 2], expansion := "program", seeds := 4, shifts := [1, 2, 3, 4], features := []}

end A335439

/-! ## A335439.P4908253676086851328

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=0, a(1)=2, a(2)=6, a(3)=13`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A335439

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P4908253676086851328.Spec : Prop :=
  ∀ n, P4908253676086851328.a n = A335439 (n + 1)

theorem P4908253676086851328.correct : P4908253676086851328.Spec := by
  intro n
  simp only [A335439, Nat.add_sub_cancel]

end A335439

/-! ## A335439.P13347323306815749645

`or(2^n, ∑[n])-1`
-/

namespace A335439.P13347323306815749645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor (2 ^ n) (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - 1

end

end A335439.P13347323306815749645

namespace A335439

/-- `or(2^n, ∑[n])-1` -/
def P13347323306815749645.Spec : Prop :=
  ∀ n, P13347323306815749645.a n = A335439 (n + 1)

end A335439

/-! ## A335439.P10629923724164125455

`xor(2^n, ∑[n])-1`
-/

namespace A335439.P10629923724164125455
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor (2 ^ n) (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - 1

end

end A335439.P10629923724164125455

namespace A335439

/-- `xor(2^n, ∑[n])-1` -/
def P10629923724164125455.Spec : Prop :=
  ∀ n, P10629923724164125455.a n = A335439 (n + 1)

end A335439

/-! ## A335439.P15774065899425954156

`and(∑[n]-1+2^n, -1)`
-/

namespace A335439.P15774065899425954156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1 + (2 ^ n : ℤ)) (-1)

end

end A335439.P15774065899425954156

namespace A335439

/-- `and(∑[n]-1+2^n, -1)` -/
def P15774065899425954156.Spec : Prop :=
  ∀ n, P15774065899425954156.a n = A335439 (n + 1)

end A335439

/-! ## A335439.P6817975654258460541

`C(1+n, 2)+2^n-1`
-/

namespace A335439.P6817975654258460541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (1 + n) 2 : ℤ) + ((2 ^ n : ℤ) - 1)

end

end A335439.P6817975654258460541

namespace A335439

/-- `C(1+n, 2)+2^n-1` -/
def P6817975654258460541.Spec : Prop :=
  ∀ n, P6817975654258460541.a n = A335439 (n + 1)

end A335439

/-! ## A335439.P809225293973549641

`∑{#}[n-1, 2^#+n-#]`
-/

namespace A335439.P809225293973549641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((2 ^ k + n : ℤ) - (k : ℤ))

end

end A335439.P809225293973549641

namespace A335439

/-- `∑{#}[n-1, 2^#+n-#]` -/
def P809225293973549641.Spec : Prop :=
  ∀ n, P809225293973549641.a n = A335439 (n + 1)

end A335439

/-! ## A335439.P1933658099178497913

`∑[2*a(n-1)]+∑[n]` with `a(0)=0, a(1)=1`
-/

namespace A335439.P1933658099178497913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  2 * f1 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A335439.P1933658099178497913

namespace A335439

/-- `∑[2*a(n-1)]+∑[n]` -/
def P1933658099178497913.Spec : Prop :=
  ∀ n, (P1933658099178497913.a n : ℤ) = A335439 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1933658099178497913.correct : P1933658099178497913.Spec := by
  sequence_tactic Tactics.keepers_merged [A335439] [A335439.P1933658099178497913.f1, A335439.P1933658099178497913.f2, A335439.P1933658099178497913.a, A335439.P4908253676086851328.a] []

end A335439

/-! ## A335439.P8618727412393320697

`∑[∑[2*a(n-1)-1]]` with `a(0)=0, a(1)=2, a(2)=2`
-/

namespace A335439.P8618727412393320697
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 2] fun n f2 =>
  2 * f2 (n - 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335439.P8618727412393320697

namespace A335439

/-- `∑[∑[2*a(n-1)-1]]` -/
def P8618727412393320697.Spec : Prop :=
  ∀ n, P8618727412393320697.a n = A335439 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8618727412393320697.correct : P8618727412393320697.Spec := by
  sequence_tactic Tactics.keepers_merged [A335439] [A335439.P8618727412393320697.f2, A335439.P8618727412393320697.f1, A335439.P8618727412393320697.a, A335439.P4908253676086851328.a] []

end A335439

/-! ## A335439.P11038060763490532941

`a(n-1)+2^(n-1)+n` with `a(0)=0`
-/

namespace A335439.P11038060763490532941
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (n : ℚ)

end

end A335439.P11038060763490532941

namespace A335439

/-- `a(n-1)+2^(n-1)+n` -/
def P11038060763490532941.Spec : Prop :=
  ∀ n, P11038060763490532941.a n = (A335439 (n + 1) : ℚ)

end A335439

/-! ## A335439.P11410338276429979685

`∑[∑[a(n-1)+a(n-1)-1]]` with `a(0)=0, a(1)=2, a(2)=2`
-/

namespace A335439.P11410338276429979685
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 2] fun n f2 =>
  f2 (n - 1) + (f2 (n - 1) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335439.P11410338276429979685

namespace A335439

/-- `∑[∑[a(n-1)+a(n-1)-1]]` -/
def P11410338276429979685.Spec : Prop :=
  ∀ n, P11410338276429979685.a n = A335439 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11410338276429979685.correct : P11410338276429979685.Spec := by
  sequence_tactic Tactics.keepers_merged [A335439] [A335439.P11410338276429979685.f2, A335439.P11410338276429979685.f1, A335439.P11410338276429979685.a, A335439.P4908253676086851328.a] []

end A335439

/-! ## A335439.P3023332290286241001

`∑[∑[a(n-1)-(1-a(n-1))]]` with `a(0)=0, a(1)=2, a(2)=2`
-/

namespace A335439.P3023332290286241001
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 2] fun n f2 =>
  f2 (n - 1) - (1 - f2 (n - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335439.P3023332290286241001

namespace A335439

/-- `∑[∑[a(n-1)-(1-a(n-1))]]` -/
def P3023332290286241001.Spec : Prop :=
  ∀ n, P3023332290286241001.a n = A335439 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3023332290286241001.correct : P3023332290286241001.Spec := by
  sequence_tactic Tactics.keepers_merged [A335439] [A335439.P3023332290286241001.f2, A335439.P3023332290286241001.f1, A335439.P3023332290286241001.a, A335439.P4908253676086851328.a] []

end A335439

/-! ## A335439.P6646090958217323311

`∑[A131577(n)+n]`
-/

namespace A335439.P6646090958217323311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335439.P6646090958217323311

namespace A335439

/-- `∑[A131577(n)+n]` -/
def P6646090958217323311.Spec : Prop :=
  ∀ n, P6646090958217323311.a n = A335439 (n + 1)

end A335439

/-! ## A335439.P5297948332266695763

`∑[∑[A166444(n)]+n]`
-/

namespace A335439.P5297948332266695763
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166444 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335439.P5297948332266695763

namespace A335439

/-- `∑[∑[A166444(n)]+n]` -/
def P5297948332266695763.Spec : Prop :=
  ∀ n, P5297948332266695763.a n = A335439 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5297948332266695763.correct : P5297948332266695763.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A335439] [A335439.P5297948332266695763.f2, A335439.P5297948332266695763.f1, A335439.P5297948332266695763.a, A335439.P4908253676086851328.a] [A166444, A166444.P241271537979937135.a]

end A335439

/-! ## A335439.P11040419434637024305

`∑[Δ[A011782(n)]+n]`
-/

namespace A335439.P11040419434637024305
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335439.P11040419434637024305

namespace A335439

/-- `∑[Δ[A011782(n)]+n]` -/
def P11040419434637024305.Spec : Prop :=
  ∀ n, P11040419434637024305.a n = A335439 (n + 1)

end A335439

/-! ## A335439.P13974854904853543478

`∑[n-Δ[A122958(n)]]`
-/

namespace A335439.P13974854904853543478
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122958 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335439.P13974854904853543478

namespace A335439

/-- `∑[n-Δ[A122958(n)]]` -/
def P13974854904853543478.Spec : Prop :=
  ∀ n, P13974854904853543478.a n = A335439 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13974854904853543478.correct : P13974854904853543478.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A335439] [A335439.P13974854904853543478.f2, A335439.P13974854904853543478.f1, A335439.P13974854904853543478.a, A335439.P4908253676086851328.a] [A122958, A122958.P17438442665224267042.a]

end A335439

/-! ## A335439.P17482886020787332164

`∑[A323227(n+1)-2]`
-/

namespace A335439.P17482886020787332164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323227 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335439.P17482886020787332164

namespace A335439

/-- `∑[A323227(n+1)-2]` -/
def P17482886020787332164.Spec : Prop :=
  ∀ n, P17482886020787332164.a n = A335439 (n + 1)

end A335439

/-! ## A335439.P7124321691845760529

`∑[A034008(n+1)+n]`
-/

namespace A335439.P7124321691845760529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335439.P7124321691845760529

namespace A335439

/-- `∑[A034008(n+1)+n]` -/
def P7124321691845760529.Spec : Prop :=
  ∀ n, P7124321691845760529.a n = A335439 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7124321691845760529.correct : P7124321691845760529.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A335439] [A335439.P7124321691845760529.f1, A335439.P7124321691845760529.a, A335439.P4908253676086851328.a] [A034008, A034008.P3865077651518371232.a]

end A335439

/-! ## A335439.P4213892197403484807

`∑[A094373(n)-1+n]`
-/

namespace A335439.P4213892197403484807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094373 n - 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335439.P4213892197403484807

namespace A335439

/-- `∑[A094373(n)-1+n]` -/
def P4213892197403484807.Spec : Prop :=
  ∀ n, P4213892197403484807.a n = A335439 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4213892197403484807.correct : P4213892197403484807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A335439] [A335439.P4213892197403484807.f1, A335439.P4213892197403484807.a, A335439.P4908253676086851328.a] [A094373, A094373.P16878444854315470639.a]

end A335439

/-!
# A335441: a(n) = 1 + Sum_{k=1..n-1} binomial(n-2,k-1) * a(k) * a(n-k-1).

The programs for A335441, there is no canonical definition to state claims against.
-/

/-! ## A335441.P3890646308577016502

`A154099(A277431(n))`
-/

namespace A335441.P3890646308577016502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154099 (A277431 n).toNat

end

end A335441.P3890646308577016502

/-! ## A335441.P17034180335492801156

`A061017(A037918(n!))`
-/

namespace A335441.P17034180335492801156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061017 (A037918 (Nat.factorial n)).toNat

end

end A335441.P17034180335492801156

/-! ## A335441.P7884956661693146549

`A055930(A006389(n))+1`
-/

namespace A335441.P7884956661693146549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055930 (A006389 n).toNat + 1

end

end A335441.P7884956661693146549

/-!
# A335442: List enumerated in lexicographic order of (n, s, k), where for each n >= 1, for each s a subset of 1..n with n-1 elements, and for each k in 0..n-1, we give the value of (Sum_{t subset of s, Card(t)=k} Product_{x in t} x).

The programs for A335442, there is no canonical definition to state claims against.
-/

/-! ## A335442.P7934646896828344193

`A077592(∑[A324191(A083329(n))])`
-/

namespace A335442.P7934646896828344193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324191 (A083329 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077592 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A335442.P7934646896828344193

/-! ## A335442.P11777262049821254855

`A177903(A009998(record[A026741(n)]))`
-/

namespace A335442.P11777262049821254855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177903 (A009998 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat).toNat

end

end A335442.P11777262049821254855

/-! ## A335442.P11576020033529431374

`A011973(A187829(n+1))+char[7]`
-/

namespace A335442.P11576020033529431374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011973 (A187829 (n + 1)).toNat + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A335442.P11576020033529431374

/-! ## A335442.P2128130213901464902

`A037876(n+1)+A011973(A187829(n+1))`
-/

namespace A335442.P2128130213901464902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037876 (n + 1) + A011973 (A187829 (n + 1)).toNat

end

end A335442.P2128130213901464902

/-!
# A335443: Number of compositions of n where neighboring runs have different lengths.

The programs for A335443, there is no canonical definition to state claims against.
-/

/-! ## A335443.P7232459081682770323

`A001612(n)-A117498(A001612(n))`
-/

namespace A335443.P7232459081682770323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001612 n - A117498 (A001612 n).toNat

end

end A335443.P7232459081682770323

/-! ## A335443.P6715528974031613206

`A000196(A152035(n))-A346705(n)`
-/

namespace A335443.P6715528974031613206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A152035 n).toNat - A346705 n

end

end A335443.P6715528974031613206

/-! ## A335443.P6636096023603202526

`A328928(A298148(n+1)+A167606(n))`
-/

namespace A335443.P6636096023603202526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328928 (A298148 (n + 1) + A167606 n).toNat

end

end A335443.P6636096023603202526

/-! ## A335443.P910223398648387575

`A382019(A054226(n))`
-/

namespace A335443.P910223398648387575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382019 (A054226 n).toNat

end

end A335443.P910223398648387575

/-! ## A335443.P16477885823471199783

`A120887(A402178(n))`
-/

namespace A335443.P16477885823471199783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120887 (A402178 n).toNat

end

end A335443.P16477885823471199783

/-!
# A335445: Maximum number of rooks within an n X n chessboard, where each rook has a path to an edge.

The programs for A335445, there is no canonical definition to state claims against.
-/

/-! ## A335445.P14708118650703311099

`A151842(n)+A000969(n)`
-/

namespace A335445.P14708118650703311099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151842 n + A000969 n

end

end A335445.P14708118650703311099

/-!
# A335446: Number of (1,2,1)-matching permutations of the prime indices of n.

The programs for A335446, there is no canonical definition to state claims against.
-/

/-! ## A335446.P8608718604468087039

`∑{e}[n+1, #]!/∏{e}[n+1, #!]-A335449(n+1)`
-/

namespace A335446.P8608718604468087039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ) - (A335449 (n + 1) : ℚ)

end

end A335446.P8608718604468087039

/-! ## A335446.P765460766065081776

`A008480(n+1)-A335449(n+1)`
-/

namespace A335446.P765460766065081776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (n + 1) - A335449 (n + 1)

end

end A335446.P765460766065081776

/-! ## A335446.P1228769270424641954

`A335447(n+1)+1-A335449(n+1)`
-/

namespace A335446.P1228769270424641954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335447 (n + 1) + (1 - A335449 (n + 1))

end

end A335446.P1228769270424641954

/-! ## A335446.P11821075212850201698

`A335453(A069799(n+1))`
-/

namespace A335446.P11821075212850201698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335453 (A069799 (n + 1)).toNat

end

end A335446.P11821075212850201698

/-! ## A335446.P9370271635359388414

`A376514(n+1)%A096469(n+1)`
-/

namespace A335446.P9370271635359388414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A376514 (n + 1)) (A096469 (n + 1))

end

end A335446.P9370271635359388414

/-!
# A335447: Number of (1,2)-matching permutations of the prime indices of n.

The programs for A335447, the canonical program `A335447.P7231323323693740438` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335447 has offset 1).

The definition of A335447 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008480, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A335447.P7231323323693740438

`A008480(n+1)-1`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A335447

/-- `A008480(n+1)-1` -/
def P7231323323693740438.Spec : Prop :=
  ∀ n, P7231323323693740438.a n = A335447 (n + 1)

theorem P7231323323693740438.correct : P7231323323693740438.Spec := by
  intro n
  simp only [A335447, Nat.add_sub_cancel]

end A335447

/-! ## A335447.P11920666803210120722

`∑{e}[n+1, #]!/∏{e}[1+n, #!]-1`
-/

namespace A335447.P11920666803210120722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ) - 1

end

end A335447.P11920666803210120722

namespace A335447

/-- `∑{e}[n+1, #]!/∏{e}[1+n, #!]-1` -/
def P11920666803210120722.Spec : Prop :=
  ∀ n, P11920666803210120722.a n = (A335447 (n + 1) : ℚ)

end A335447

/-! ## A335447.P9104269550493585997

`row(C(∑{e}[n+1, #]!/∏{e}[n+1, #!], 2))`
-/

namespace A335447.P9104269550493585997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (SequenceMachineLib.roundAway ((Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ))).toNat 2)

end

end A335447.P9104269550493585997

namespace A335447

/-- `row(C(∑{e}[n+1, #]!/∏{e}[n+1, #!], 2))` -/
def P9104269550493585997.Spec : Prop :=
  ∀ n, (P9104269550493585997.a n : ℤ) = A335447 (n + 1)

end A335447

/-! ## A335447.P17728921266988935284

`abs(A355939(1+n))-1`
-/

namespace A335447.P17728921266988935284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A355939 (1 + n)| - 1

end

end A335447.P17728921266988935284

namespace A335447

/-- `abs(A355939(1+n))-1` -/
def P17728921266988935284.Spec : Prop :=
  ∀ n, P17728921266988935284.a n = A335447 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17728921266988935284.correct : P17728921266988935284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A335447] [A335447.P17728921266988935284.a, A335447.P7231323323693740438.a] [A008480, A008480.P11368251790691963799.a, A355939, A355939.P3567040578845444235.f1, A355939.P3567040578845444235.f2, A355939.P3567040578845444235.f3, A355939.P3567040578845444235.a]

end A335447

/-! ## A335447.P1821544124263747087

`A168324(ceil(sqrt(n²+4)))-1`
-/

namespace A335447.P1821544124263747087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168324 ⌈Real.sqrt (n ^ 2 + 4 : ℝ)⌉.toNat - 1

end

end A335447.P1821544124263747087

namespace A335447

/-- `A168324(ceil(sqrt(n²+4)))-1` -/
def P1821544124263747087.Spec : Prop :=
  ∀ n, P1821544124263747087.a n = A335447 (n + 1)

end A335447

/-! ## A335447.P12333787007714857760

`A135323(n+1)/(n+1)-1`
-/

namespace A335447.P12333787007714857760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135323 (n + 1) : ℚ) / (n + 1 : ℚ) - 1

end

end A335447.P12333787007714857760

namespace A335447

/-- `A135323(n+1)/(n+1)-1` -/
def P12333787007714857760.Spec : Prop :=
  ∀ n, P12333787007714857760.a n = (A335447 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P12333787007714857760.correct : P12333787007714857760.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A335447] [A335447.P12333787007714857760.a, A335447.P7231323323693740438.a] [A008480, A008480.P11368251790691963799.a, A135323, A135323.P6195842534897767785.a, A355939, A355939.P3567040578845444235.f1, A355939.P3567040578845444235.f2, A355939.P3567040578845444235.f3, A355939.P3567040578845444235.a]

end A335447

/-! ## A335447.P10649818136064777519

`A001222(n+1)!/∏{e}[n+1, #!]-1`
-/

namespace A335447.P10649818136064777519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A001222 (n + 1)).toNat : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), Nat.factorial (Nat.factorization (f1 n) p) : ℕ) : ℚ) - 1

end

end A335447.P10649818136064777519

namespace A335447

/-- `A001222(n+1)!/∏{e}[n+1, #!]-1` -/
def P10649818136064777519.Spec : Prop :=
  ∀ n, P10649818136064777519.a n = (A335447 (n + 1) : ℚ)

end A335447

/-! ## A335447.P16563043162145066324

`A023443(A008480(n+1))`
-/

namespace A335447.P16563043162145066324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A008480 (n + 1)).toNat

end

end A335447.P16563043162145066324

namespace A335447

/-- `A023443(A008480(n+1))` -/
def P16563043162145066324.Spec : Prop :=
  ∀ n, P16563043162145066324.a n = A335447 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16563043162145066324.correct : P16563043162145066324.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A335447] [A335447.P16563043162145066324.a, A335447.P7231323323693740438.a] [A008480, A008480.P11368251790691963799.a, A023443, A023443.P2966051066474347068.a, A355939, A355939.P3567040578845444235.f1, A355939.P3567040578845444235.f2, A355939.P3567040578845444235.f3, A355939.P3567040578845444235.a]

end A335447

/-! ## A335447.P12337805272200671752

`A050382(A101296(n+1))-1`
-/

namespace A335447.P12337805272200671752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050382 (A101296 (n + 1)).toNat - 1

end

end A335447.P12337805272200671752

namespace A335447

/-- `A050382(A101296(n+1))-1` -/
def P12337805272200671752.Spec : Prop :=
  ∀ n, P12337805272200671752.a n = A335447 (n + 1)

end A335447

/-! ## A335447.P7909853712308488623

`A028310(A168324(n+1))-1`
-/

namespace A335447.P7909853712308488623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A168324 (n + 1)).toNat - 1

end

end A335447.P7909853712308488623

namespace A335447

/-- `A028310(A168324(n+1))-1` -/
def P7909853712308488623.Spec : Prop :=
  ∀ n, P7909853712308488623.a n = A335447 (n + 1)

end A335447

/-! ## A335447.P1107726039334687826

`A318762(A181819(n+1))-1`
-/

namespace A335447.P1107726039334687826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (A181819 (n + 1)).toNat - 1

end

end A335447.P1107726039334687826

namespace A335447

/-- `A318762(A181819(n+1))-1` -/
def P1107726039334687826.Spec : Prop :=
  ∀ n, P1107726039334687826.a n = A335447 (n + 1)

end A335447

/-! ## A335447.P1428812009255072308

`A321648(A329607(n+1))-1`
-/

namespace A335447.P1428812009255072308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321648 (A329607 (n + 1)).toNat - 1

end

end A335447.P1428812009255072308

namespace A335447

/-- `A321648(A329607(n+1))-1` -/
def P1428812009255072308.Spec : Prop :=
  ∀ n, P1428812009255072308.a n = A335447 (n + 1)

end A335447

/-! ## A335447.P15767352162877556065

`A127229(n+5)%A008480(n+1)`
-/

namespace A335447.P15767352162877556065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A127229 (n + 5)) (A008480 (n + 1))

end

end A335447.P15767352162877556065

namespace A335447

/-- `A127229(n+5)%A008480(n+1)` -/
def P15767352162877556065.Spec : Prop :=
  ∀ n, P15767352162877556065.a n = A335447 (n + 1)

end A335447

/-! ## A335447.P16726575880028934183

`A321647(n+1)/A321648(n+1)-1`
-/

namespace A335447.P16726575880028934183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A321647 (n + 1) : ℚ) / (A321648 (n + 1) : ℚ) - 1

end

end A335447.P16726575880028934183

namespace A335447

/-- `A321647(n+1)/A321648(n+1)-1` -/
def P16726575880028934183.Spec : Prop :=
  ∀ n, P16726575880028934183.a n = (A335447 (n + 1) : ℚ)

end A335447

/-! ## A335447.P3788423131849232728

`(A016969(n)+A008480(n+1))%(n+1)`
-/

namespace A335447.P3788423131849232728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016969 n + A008480 (n + 1)) (n + 1 : ℤ)

end

end A335447.P3788423131849232728

namespace A335447

/-- `(A016969(n)+A008480(n+1))%(n+1)` -/
def P3788423131849232728.Spec : Prop :=
  ∀ n, P3788423131849232728.a n = A335447 (n + 1)

end A335447

/-! ## A335447.P17349391657434995114

`∑{d}[n+1, A008480(#)*A297155((n+1)/#)]`
-/

namespace A335447.P17349391657434995114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008480 d * A297155 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A335447.P17349391657434995114

namespace A335447

/-- `∑{d}[n+1, A008480(#)*A297155((n+1)/#)]` -/
def P17349391657434995114.Spec : Prop :=
  ∀ n, P17349391657434995114.a n = A335447 (n + 1)

end A335447

/-! ## A335447.P439479770041502530

`A200748(n)%A008480(n+1)`
-/

namespace A335447.P439479770041502530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A200748 n) (A008480 (n + 1))

end

end A335447.P439479770041502530

namespace A335447

/-- `A200748(n)%A008480(n+1)` -/
def P439479770041502530.Spec : Prop :=
  ∀ n, P439479770041502530.a n = A335447 (n + 1)

end A335447

/-! ## A335447.P2537982243819004259

`A298941(A087560(n+1))-1`
-/

namespace A335447.P2537982243819004259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298941 (A087560 (n + 1)).toNat - 1

end

end A335447.P2537982243819004259

namespace A335447

/-- `A298941(A087560(n+1))-1` -/
def P2537982243819004259.Spec : Prop :=
  ∀ n, P2537982243819004259.a n = A335447 (n + 1)

end A335447

/-! ## A335447.P8946638844818833558

`runs[A099848(n+1)]-1`
-/

namespace A335447.P8946638844818833558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099848 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ) - 1

end

end A335447.P8946638844818833558

namespace A335447

/-- `runs[A099848(n+1)]-1` -/
def P8946638844818833558.Spec : Prop :=
  ∀ n, P8946638844818833558.a n = A335447 (n + 1)

end A335447

/-! ## A335447.P1135923266373356991

`A153823(n)%A008480(n+1)`
-/

namespace A335447.P1135923266373356991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A153823 n) (A008480 (n + 1))

end

end A335447.P1135923266373356991

namespace A335447

/-- `A153823(n)%A008480(n+1)` -/
def P1135923266373356991.Spec : Prop :=
  ∀ n, P1135923266373356991.a n = A335447 (n + 1)

end A335447

/-!
# A335448: Numbers whose prime indices are inseparable.

The programs for A335448, there is no canonical definition to state claims against.
-/

/-! ## A335448.P2314178948558425743

`comp[A335433(1+n)-1]+1`
-/

namespace A335448.P2314178948558425743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335433 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A335448.P2314178948558425743

/-! ## A335448.P13150636058227899545

`lt[A335452(n+1), 1]+1`
-/

namespace A335448.P13150636058227899545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335452 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A335448.P13150636058227899545

/-! ## A335448.P12014871571228237664

`eq[0, A335452(round(acot(n)+n))]`
-/

namespace A335448.P12014871571228237664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335452 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A335448.P12014871571228237664

/-! ## A335448.P5013038262079552662

`eq[0, A335452(A028310(n))]`
-/

namespace A335448.P5013038262079552662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335452 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A335448.P5013038262079552662

/-! ## A335448.P6264619019058914213

`eq[4, A017668(a(A335452(n)))]` with `a(0)=2, a(1)=1`
-/

namespace A335448.P6264619019058914213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f2 =>
  A017668 (f2 (A335452 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A335448.P6264619019058914213

/-! ## A335448.P15155465877744915252

`eq[2, A241435(a(A335452(n)))]` with `a(0)=1, a(1)=4`
-/

namespace A335448.P15155465877744915252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n f2 =>
  A241435 (f2 (A335452 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A335448.P15155465877744915252

/-! ## A335448.P6048750094878378462

`eq[0, A335452(A233583(n+1))]`
-/

namespace A335448.P6048750094878378462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335452 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A335448.P6048750094878378462

/-! ## A335448.P8791402073196189050

`∪[A001248(n+1), A345193(n+1)]`
-/

namespace A335448.P8791402073196189050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345193 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335448.P8791402073196189050

/-! ## A335448.P2073544476711928430

`∪[A036454(n+1), A345193(n+1)]`
-/

namespace A335448.P2073544476711928430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036454 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345193 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335448.P2073544476711928430

/-! ## A335448.P18071635709729746360

`∪[A051676(n+1), A345193(n+1)]`
-/

namespace A335448.P18071635709729746360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051676 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345193 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335448.P18071635709729746360

/-!
# A335449: Number of (1,2,1)-avoiding permutations of the prime indices of n.

The programs for A335449, there is no canonical definition to state claims against.
-/

/-! ## A335449.P2675646876345404833

`A008480(n+1)-A335446(n+1)`
-/

namespace A335449.P2675646876345404833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (n + 1) - A335446 (n + 1)

end

end A335449.P2675646876345404833

/-! ## A335449.P9494091835666523432

`A335450(A069799(n+1))`
-/

namespace A335449.P9494091835666523432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335450 (A069799 (n + 1)).toNat

end

end A335449.P9494091835666523432

/-! ## A335449.P11361677141904716703

`A001227(A329600(n+1))`
-/

namespace A335449.P11361677141904716703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (A329600 (n + 1)).toNat

end

end A335449.P11361677141904716703

/-! ## A335449.P3945251863800000125

`A293810(A122111(n+1))`
-/

namespace A335449.P3945251863800000125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293810 (A122111 (n + 1)).toNat

end

end A335449.P3945251863800000125

/-! ## A335449.P13151978057525729228

`A018194(A290480(n+1))`
-/

namespace A335449.P13151978057525729228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018194 (A290480 (n + 1)).toNat

end

end A335449.P13151978057525729228

/-!
# A335450: Number of (2,1,2)-avoiding permutations of the prime indices of n.

The programs for A335450, the canonical program `A335450.P719437704762677880` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335450 has offset 1).

The definition of A335450 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A335450.P719437704762677880

`A306286(A334032(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A335450

/-- `A306286(A334032(n+1))` -/
def P719437704762677880.Spec : Prop :=
  ∀ n, P719437704762677880.a n = A335450 (n + 1)

theorem P719437704762677880.correct : P719437704762677880.Spec := by
  intro n
  simp only [A335450, Nat.add_sub_cancel]

end A335450

/-! ## A335450.P3862230131661959641

`A008480(n+1)-A335453(n+1)`
-/

namespace A335450.P3862230131661959641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (n + 1) - A335453 (n + 1)

end

end A335450.P3862230131661959641

namespace A335450

/-- `A008480(n+1)-A335453(n+1)` -/
def P3862230131661959641.Spec : Prop :=
  ∀ n, P3862230131661959641.a n = A335450 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3862230131661959641.correct : P3862230131661959641.Spec := by
  sequence_tactic Tactics.unfold_references [A335450] [A335450.P3862230131661959641.a, A335450.P719437704762677880.a] [A008480, A008480.P11368251790691963799.a, A306286, A306286.P7034646562799688644.a, A334032, A334032.P16026775321220110651.f1, A334032.P16026775321220110651.a, A335453, A335453.P14635436607943277312.a, A029578, A029578.P13296947064408646033.a, A070939, A070939.P14677302147902843740.a, A093178, A093178.P12085837158869515185.a, A156552, A156552.P8999755264744801691.a, A329607, A329607.P16260753851820396302.a, A355939, A355939.P3567040578845444235.f1, A355939.P3567040578845444235.f2, A355939.P3567040578845444235.f3, A355939.P3567040578845444235.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A122111, A122111.P18124015185857335041.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A087207, A087207.P11502774318173954539.a, A105560, A105560.P10934841406439867276.a] {features := ["zpow", "choose"]}

end A335450

/-! ## A335450.P12978801454662335123

`A335447(n+1)+1-A335453(n+1)`
-/

namespace A335450.P12978801454662335123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335447 (n + 1) + (1 - A335453 (n + 1))

end

end A335450.P12978801454662335123

namespace A335450

/-- `A335447(n+1)+1-A335453(n+1)` -/
def P12978801454662335123.Spec : Prop :=
  ∀ n, P12978801454662335123.a n = A335450 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12978801454662335123.correct : P12978801454662335123.Spec := by
  sequence_tactic Tactics.unfold_references [A335450] [A335450.P12978801454662335123.a, A335450.P719437704762677880.a] [A306286, A306286.P7034646562799688644.a, A334032, A334032.P16026775321220110651.f1, A334032.P16026775321220110651.a, A335447, A335447.P7231323323693740438.a, A335453, A335453.P14635436607943277312.a, A008480, A008480.P11368251790691963799.a, A029578, A029578.P13296947064408646033.a, A070939, A070939.P14677302147902843740.a, A093178, A093178.P12085837158869515185.a, A156552, A156552.P8999755264744801691.a, A329607, A329607.P16260753851820396302.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A122111, A122111.P18124015185857335041.a, A355939, A355939.P3567040578845444235.f1, A355939.P3567040578845444235.f2, A355939.P3567040578845444235.f3, A355939.P3567040578845444235.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A087207, A087207.P11502774318173954539.a, A105560, A105560.P10934841406439867276.a] {features := ["zpow", "choose"]}

end A335450

/-! ## A335450.P9001012944277009785

`A001222(n+1)!/∏{e}[n+1, #!]-A335453(n+1)`
-/

namespace A335450.P9001012944277009785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A001222 (n + 1)).toNat : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), Nat.factorial (Nat.factorization (f1 n) p) : ℕ) : ℚ) - (A335453 (n + 1) : ℚ)

end

end A335450.P9001012944277009785

namespace A335450

/-- `A001222(n+1)!/∏{e}[n+1, #!]-A335453(n+1)` -/
def P9001012944277009785.Spec : Prop :=
  ∀ n, P9001012944277009785.a n = (A335450 (n + 1) : ℚ)

end A335450

/-! ## A335450.P3377624159690024162

`A335449(A069799(n+1))`
-/

namespace A335450.P3377624159690024162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335449 (A069799 (n + 1)).toNat

end

end A335450.P3377624159690024162

namespace A335450

/-- `A335449(A069799(n+1))` -/
def P3377624159690024162.Spec : Prop :=
  ∀ n, P3377624159690024162.a n = A335450 (n + 1)

end A335450

/-! ## A335450.P2704192187727872736

`A323303(A243074(n+1))`
-/

namespace A335450.P2704192187727872736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323303 (A243074 (n + 1)).toNat

end

end A335450.P2704192187727872736

namespace A335450

/-- `A323303(A243074(n+1))` -/
def P2704192187727872736.Spec : Prop :=
  ∀ n, P2704192187727872736.a n = A335450 (n + 1)

end A335450

/-!
# A335451: Number of permutations of the prime indices of n with all equal parts contiguous and none appearing more than twice.

The programs for A335451, the canonical program `A335451.P14558922611164891000` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335451 has offset 1).

The definition of A335451 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A335451.P14558922611164891000

`∑{p}[n+1, gcd(n, #)]!*∏{e}[1+n, round(1/#)]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A335451

/-- `∑{p}[n+1, gcd(n, #)]!*∏{e}[1+n, round(1/#)]` -/
def P14558922611164891000.Spec : Prop :=
  ∀ n, P14558922611164891000.a n = A335451 (n + 1)

theorem P14558922611164891000.correct : P14558922611164891000.Spec := by
  intro n
  simp only [A335451, Nat.add_sub_cancel]

end A335451

/-! ## A335451.P5822761891807465415

`∏{e}[n+1, #!]²%3*∑{e}[∏{p}[n+1, #], #]!`
-/

namespace A335451.P5822761891807465415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f1 n), Nat.factorial (Nat.factorization (f1 n) p)) ^ 2 % 3 * Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

end

end A335451.P5822761891807465415

namespace A335451

/-- `∏{e}[n+1, #!]²%3*∑{e}[∏{p}[n+1, #], #]!` -/
def P5822761891807465415.Spec : Prop :=
  ∀ n, (P5822761891807465415.a n : ℤ) = A335451 (n + 1)

end A335451

/-! ## A335451.P14944689799754713104

`∑{e}[n+1, or(1, #-1)]!*∏{e}[n+1, round(1/#)]`
-/

namespace A335451.P14944689799754713104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Int.lor 1 ((Nat.factorization (f1 n) p : ℤ) - 1)).toNat : ℤ) * (∏ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.roundAway (1 / (Nat.factorization (f2 n) p : ℚ)))

end

end A335451.P14944689799754713104

namespace A335451

/-- `∑{e}[n+1, or(1, #-1)]!*∏{e}[n+1, round(1/#)]` -/
def P14944689799754713104.Spec : Prop :=
  ∀ n, P14944689799754713104.a n = A335451 (n + 1)

end A335451

/-! ## A335451.P1018186001784512995

`lcm(∏{e}[n+1, #!²]%3, ∑{e}[n+1, ceil(1/#)]!)`
-/

namespace A335451.P1018186001784512995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm ((∏ p ∈ Nat.primeFactors (f1 n), Nat.factorial (Nat.factorization (f1 n) p) ^ 2) % 3) (Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n), ⌈1 / (Nat.factorization (f2 n) p : ℚ)⌉).toNat)

end

end A335451.P1018186001784512995

namespace A335451

/-- `lcm(∏{e}[n+1, #!²]%3, ∑{e}[n+1, ceil(1/#)]!)` -/
def P1018186001784512995.Spec : Prop :=
  ∀ n, (P1018186001784512995.a n : ℤ) = A335451 (n + 1)

end A335451

/-! ## A335451.P15712222266713210569

`∑{e}[n+1, #-val(#!, 2)]!*∏{e}[n+1, round(1/#)]`
-/

namespace A335451.P15712222266713210569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℤ) - (SequenceMachineLib.valuation (Nat.factorial (Nat.factorization (f1 n) p)) 2 : ℤ))).toNat : ℤ) * (∏ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.roundAway (1 / (Nat.factorization (f2 n) p : ℚ)))

end

end A335451.P15712222266713210569

namespace A335451

/-- `∑{e}[n+1, #-val(#!, 2)]!*∏{e}[n+1, round(1/#)]` -/
def P15712222266713210569.Spec : Prop :=
  ∀ n, P15712222266713210569.a n = A335451 (n + 1)

end A335451

/-! ## A335451.P9967751533827208982

`lcm(∑{e}[n+1, #-val(#!, 2)]!, ∏{e}[n+1, round(1/#)])`
-/

namespace A335451.P9967751533827208982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℤ) - (SequenceMachineLib.valuation (Nat.factorial (Nat.factorization (f1 n) p)) 2 : ℤ))).toNat : ℤ) (∏ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.roundAway (1 / (Nat.factorization (f2 n) p : ℚ)))

end

end A335451.P9967751533827208982

namespace A335451

/-- `lcm(∑{e}[n+1, #-val(#!, 2)]!, ∏{e}[n+1, round(1/#)])` -/
def P9967751533827208982.Spec : Prop :=
  ∀ n, (P9967751533827208982.a n : ℤ) = A335451 (n + 1)

end A335451

/-! ## A335451.P18352700694565080967

`lcm(∏{e}[n+1, round(1/#)], A333175(n+1))`
-/

namespace A335451.P18352700694565080967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (∏ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.roundAway (1 / (Nat.factorization (f1 n) p : ℚ))) (A333175 (n + 1))

end

end A335451.P18352700694565080967

namespace A335451

/-- `lcm(∏{e}[n+1, round(1/#)], A333175(n+1))` -/
def P18352700694565080967.Spec : Prop :=
  ∀ n, (P18352700694565080967.a n : ℤ) = A335451 (n + 1)

end A335451

/-! ## A335451.P5444456727917577299

`A001221(n+1)!*∏{e}[n+1, round(1/#)]`
-/

namespace A335451.P5444456727917577299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A001221 (n + 1)).toNat : ℤ) * (∏ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.roundAway (1 / (Nat.factorization (f1 n) p : ℚ)))

end

end A335451.P5444456727917577299

namespace A335451

/-- `A001221(n+1)!*∏{e}[n+1, round(1/#)]` -/
def P5444456727917577299.Spec : Prop :=
  ∀ n, P5444456727917577299.a n = A335451 (n + 1)

end A335451

/-! ## A335451.P1814228114919502596

`A335489(A019554(n+1))`
-/

namespace A335451.P1814228114919502596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335489 (A019554 (n + 1)).toNat

end

end A335451.P1814228114919502596

namespace A335451

/-- `A335489(A019554(n+1))` -/
def P1814228114919502596.Spec : Prop :=
  ∀ n, P1814228114919502596.a n = A335451 (n + 1)

end A335451

/-! ## A335451.P13677810431840488371

`A281188(A350390(n+1))`
-/

namespace A335451.P13677810431840488371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281188 (A350390 (n + 1)).toNat

end

end A335451.P13677810431840488371

namespace A335451

/-- `A281188(A350390(n+1))` -/
def P13677810431840488371.Spec : Prop :=
  ∀ n, P13677810431840488371.a n = A335451 (n + 1)

end A335451

/-! ## A335451.P10169656138073395012

`A212793(n+1)*A333175(n+1)`
-/

namespace A335451.P10169656138073395012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212793 (n + 1) * A333175 (n + 1)

end

end A335451.P10169656138073395012

namespace A335451

/-- `A212793(n+1)*A333175(n+1)` -/
def P10169656138073395012.Spec : Prop :=
  ∀ n, P10169656138073395012.a n = A335451 (n + 1)

end A335451

/-! ## A335451.P3881070635737539250

`lcm(A053864(n+1), A333175(n+1))`
-/

namespace A335451.P3881070635737539250
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A053864 (n + 1)) (A333175 (n + 1))

end

end A335451.P3881070635737539250

namespace A335451

/-- `lcm(A053864(n+1), A333175(n+1))` -/
def P3881070635737539250.Spec : Prop :=
  ∀ n, (P3881070635737539250.a n : ℤ) = A335451 (n + 1)

end A335451

/-!
# A335452: Number of separations (Carlitz compositions or anti-runs) of the prime indices of n.

The programs for A335452, there is no canonical definition to state claims against.
-/

/-! ## A335452.P18435092194839866282

`abs(A355817(1+n))`
-/

namespace A335452.P18435092194839866282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A355817 (1 + n)|

end

end A335452.P18435092194839866282

/-! ## A335452.P13686736463077664321

`A335125(A181819(n+1))`
-/

namespace A335452.P13686736463077664321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335125 (A181819 (n + 1)).toNat

end

end A335452.P13686736463077664321

/-! ## A335452.P5493585906113096817

`gcd(A000038(n), A355817(n+1))`
-/

namespace A335452.P5493585906113096817
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A355817 (n + 1))

end

end A335452.P5493585906113096817

/-! ## A335452.P5678616006626812813

`lcm(A020985(n), A355817(n+1))`
-/

namespace A335452.P5678616006626812813
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A355817 (n + 1))

end

end A335452.P5678616006626812813

/-! ## A335452.P6130921517665078040

`A008480(n+1)-A336107(n+1)`
-/

namespace A335452.P6130921517665078040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (n + 1) - A336107 (n + 1)

end

end A335452.P6130921517665078040

/-! ## A335452.P690047357039442283

`A008836(n+1)*A355817(n+1)`
-/

namespace A335452.P690047357039442283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (n + 1) * A355817 (n + 1)

end

end A335452.P690047357039442283

/-! ## A335452.P7564828004811914416

`A008480(n+1)*A355817(n+1)/A355939(n+1)`
-/

namespace A335452.P7564828004811914416
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008480 (n + 1) * A355817 (n + 1) : ℚ) / (A355939 (n + 1) : ℚ)

end

end A335452.P7564828004811914416

/-! ## A335452.P11675501716820412867

`A000196(A355817(n+1)^2)`
-/

namespace A335452.P11675501716820412867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A355817 (n + 1) ^ 2).toNat

end

end A335452.P11675501716820412867

/-! ## A335452.P11183488391938645690

`A319571((2*A355817(n+1))²)`
-/

namespace A335452.P11183488391938645690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319571 ((2 * A355817 (n + 1)) ^ 2).toNat

end

end A335452.P11183488391938645690

/-!
# A335453: Number of (2,1,2)-matching permutations of the prime indices of n.

The programs for A335453, the canonical program `A335453.P14635436607943277312` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335453 has offset 1).

The definition of A335453 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A335453.P14635436607943277312

`A008480(n+1)-A335450(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A335453

/-- `A008480(n+1)-A335450(n+1)` -/
def P14635436607943277312.Spec : Prop :=
  ∀ n, P14635436607943277312.a n = A335453 (n + 1)

theorem P14635436607943277312.correct : P14635436607943277312.Spec := by
  intro n
  simp only [A335453, Nat.add_sub_cancel]

end A335453

/-! ## A335453.P17270805026787329576

`A335446(A069799(n+1))`
-/

namespace A335453.P17270805026787329576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335446 (A069799 (n + 1)).toNat

end

end A335453.P17270805026787329576

namespace A335453

/-- `A335446(A069799(n+1))` -/
def P17270805026787329576.Spec : Prop :=
  ∀ n, P17270805026787329576.a n = A335453 (n + 1)

end A335453

/-! ## A335453.P9062746424863072315

`∑{d}[n+1, A145522(#)*A353473((n+1)/#)]`
-/

namespace A335453.P9062746424863072315
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A145522 d * A353473 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A335453.P9062746424863072315

namespace A335453

/-- `∑{d}[n+1, A145522(#)*A353473((n+1)/#)]` -/
def P9062746424863072315.Spec : Prop :=
  ∀ n, P9062746424863072315.a n = A335453 (n + 1)

end A335453

/-! ## A335453.P14640725358244310308

`A332671(n+1)%A306019(n)`
-/

namespace A335453.P14640725358244310308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A332671 (n + 1)) (A306019 n)

end

end A335453.P14640725358244310308

namespace A335453

/-- `A332671(n+1)%A306019(n)` -/
def P14640725358244310308.Spec : Prop :=
  ∀ n, P14640725358244310308.a n = A335453 (n + 1)

end A335453

/-! ## A335453.P5827416925110455213

`and(A153919(n), A332671(n+1))`
-/

namespace A335453.P5827416925110455213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A153919 n) (A332671 (n + 1))

end

end A335453.P5827416925110455213

namespace A335453

/-- `and(A153919(n), A332671(n+1))` -/
def P5827416925110455213.Spec : Prop :=
  ∀ n, P5827416925110455213.a n = A335453 (n + 1)

end A335453

/-! ## A335453.P17079252882973875767

`∑{d}[n+1, A055234(#)*A353473((n+1)/#)]`
-/

namespace A335453.P17079252882973875767
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055234 d * A353473 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A335453.P17079252882973875767

namespace A335453

/-- `∑{d}[n+1, A055234(#)*A353473((n+1)/#)]` -/
def P17079252882973875767.Spec : Prop :=
  ∀ n, P17079252882973875767.a n = A335453 (n + 1)

end A335453

/-!
# A335454: Number of normal patterns matched by the n-th composition in standard order (A066099).

The programs for A335454, there is no canonical definition to state claims against.
-/

/-! ## A335454.P3561394772909422556

`A334300(n)+A202022(A261300(n))`
-/

namespace A335454.P3561394772909422556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334300 n + A202022 (A261300 n).toNat

end

end A335454.P3561394772909422556

/-! ## A335454.P8873232557077487327

`A002024(A245547(4*n+2))`
-/

namespace A335454.P8873232557077487327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A245547 (4 * n + 2)).toNat

end

end A335454.P8873232557077487327

/-! ## A335454.P669076352990006286

`A335458(n)+A089802(A080535(n))`
-/

namespace A335454.P669076352990006286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335458 n + A089802 (A080535 n).toNat

end

end A335454.P669076352990006286

/-! ## A335454.P14931945607849185790

`A289872(A001317(n))`
-/

namespace A335454.P14931945607849185790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289872 (A001317 n).toNat

end

end A335454.P14931945607849185790

/-! ## A335454.P12327902586461598239

`A383270(A158070(n))`
-/

namespace A335454.P12327902586461598239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383270 (A158070 n).toNat

end

end A335454.P12327902586461598239

/-!
# A335455: Number of compositions of n with some part appearing more than twice.

The programs for A335455, there is no canonical definition to state claims against.
-/

/-! ## A335455.P15537885496986616092

`ceil(2^(n-1))-A232432(n)`
-/

namespace A335455.P15537885496986616092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ - A232432 n

end

end A335455.P15537885496986616092

/-! ## A335455.P9533345440237326384

`A011782(n)-A243081(∑[n+3])`
-/

namespace A335455.P9533345440237326384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A243081 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A335455.P9533345440237326384

/-! ## A335455.P11122416709379285664

`A261982(n)-A242447(A133263(n))`
-/

namespace A335455.P11122416709379285664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261982 n - A242447 (A133263 n).toNat

end

end A335455.P11122416709379285664

/-! ## A335455.P10012372042979775833

`A261982(n)-A242447(A238531(n+1))`
-/

namespace A335455.P10012372042979775833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261982 n - A242447 (A238531 (n + 1)).toNat

end

end A335455.P10012372042979775833

/-!
# A335456: Number of normal patterns matched by compositions of n.

The programs for A335456, there is no canonical definition to state claims against.
-/

/-! ## A335456.P11386825397669798234

`A182276(ceil(2^(n-1)))+∑[ceil(2^(n-1))]`
-/

namespace A335456.P11386825397669798234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182276 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335456.P11386825397669798234

/-! ## A335456.P14590535324416167060

`A108141(A382574(n+1))`
-/

namespace A335456.P14590535324416167060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108141 (A382574 (n + 1)).toNat

end

end A335456.P14590535324416167060

/-! ## A335456.P5360005175649285206

`A032539(A050476(n)-n)`
-/

namespace A335456.P5360005175649285206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032539 (A050476 n - (n : ℤ)).toNat

end

end A335456.P5360005175649285206

/-!
# A335457: Number of normal patterns contiguously matched by compositions of n.

The programs for A335457, there is no canonical definition to state claims against.
-/

/-! ## A335457.P17610617353114959638

`A302478(A002379(2*n))+A281540(n+1)`
-/

namespace A335457.P17610617353114959638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302478 (A002379 (2 * n)).toNat + A281540 (n + 1)

end

end A335457.P17610617353114959638

/-! ## A335457.P10944142531813661524

`∑[A331912(A320733(n))]`
-/

namespace A335457.P10944142531813661524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331912 (A320733 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A335457.P10944142531813661524

/-!
# A335458: Number of normal patterns contiguously matched by the n-th composition in standard order (A066099).

The programs for A335458, there is no canonical definition to state claims against.
-/

/-! ## A335458.P16940603879779077034

`A335474(n)+1`
-/

namespace A335458.P16940603879779077034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335474 n + 1

end

end A335458.P16940603879779077034

/-! ## A335458.P17610228794407141907

`A008619(2*A335474(n))`
-/

namespace A335458.P17610228794407141907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A335474 n).toNat

end

end A335458.P17610228794407141907

/-! ## A335458.P3279611282223004202

`A028242(2*A335474(n))`
-/

namespace A335458.P3279611282223004202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (2 * A335474 n).toNat

end

end A335458.P3279611282223004202

/-! ## A335458.P6360023116094186778

`A029579(2*A335474(n))`
-/

namespace A335458.P6360023116094186778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 (2 * A335474 n).toNat

end

end A335458.P6360023116094186778

/-! ## A335458.P6167123567156255066

`A008611(3*A335474(n))`
-/

namespace A335458.P6167123567156255066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (3 * A335474 n).toNat

end

end A335458.P6167123567156255066

/-! ## A335458.P18368489728127530489

`A000005(2^A335474(n))`
-/

namespace A335458.P18368489728127530489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A335474 n : ℤ))).toNat

end

end A335458.P18368489728127530489

/-! ## A335458.P650945658458911543

`A001222(2*2^A335474(n))`
-/

namespace A335458.P650945658458911543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway (2 * (2 : ℚ) ^ (A335474 n : ℤ))).toNat

end

end A335458.P650945658458911543

/-! ## A335458.P2398863266340686851

`A005361(2*2^A335474(n))`
-/

namespace A335458.P2398863266340686851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (SequenceMachineLib.roundAway (2 * (2 : ℚ) ^ (A335474 n : ℤ))).toNat

end

end A335458.P2398863266340686851

/-! ## A335458.P15761103353950041804

`A001511(2^A335474(n))`
-/

namespace A335458.P15761103353950041804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A335474 n : ℤ))).toNat

end

end A335458.P15761103353950041804

/-!
# A335459: Number of permutations of the prime indices of n! with at least one non-singleton run.

The programs for A335459, there is no canonical definition to state claims against.
-/

/-! ## A335459.P9962400452500302464

`A325617(n)-A335407(n)`
-/

namespace A335459.P9962400452500302464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325617 n - A335407 n

end

end A335459.P9962400452500302464

/-! ## A335459.P7579082896618239893

`A318762(A325508(n))-A335407(n)`
-/

namespace A335459.P7579082896618239893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (A325508 n).toNat - A335407 n

end

end A335459.P7579082896618239893

/-! ## A335459.P18374638616747958676

`abs(A355939(n!))-A335407(n)`
-/

namespace A335459.P18374638616747958676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A355939 (Nat.factorial n)| - A335407 n

end

end A335459.P18374638616747958676

/-! ## A335459.P8294205817284878591

`A321648(A329607(n!))-A335407(n)`
-/

namespace A335459.P8294205817284878591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321648 (A329607 (Nat.factorial n)).toNat - A335407 n

end

end A335459.P8294205817284878591

/-!
# A335460: Number of (1,2,1) or (2,1,2)-matching permutations of the prime indices of n.

The programs for A335460, the canonical program `A335460.P9247589622186270465` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335460 has offset 1).

The definition of A335460 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A335460.P2677682677935000263

`∑{e}[n+1, #]!/∏{e}[n+1, #!]-∑{p}[n+1, gcd(n, #)]!`
-/

namespace A335460.P2677682677935000263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ) - (Nat.factorial (∑ p ∈ Nat.primeFactors (f3 n), Nat.gcd n p) : ℚ)

end

end A335460.P2677682677935000263

namespace A335460

/-- `∑{e}[n+1, #]!/∏{e}[n+1, #!]-∑{p}[n+1, gcd(n, #)]!` -/
def P2677682677935000263.Spec : Prop :=
  ∀ n, P2677682677935000263.a n = (A335460 (n + 1) : ℚ)

end A335460

/-! ## A335460.P12535996288123857462

`∑{e}[n+1, #]!/∏{e}[n+1, #!]-∑{e}[∏{p}[n+1, #], #]!`
-/

namespace A335460.P12535996288123857462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f4 n), p

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ) - (Nat.factorial (∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p) : ℚ)

end

end A335460.P12535996288123857462

namespace A335460

/-- `∑{e}[n+1, #]!/∏{e}[n+1, #!]-∑{e}[∏{p}[n+1, #], #]!` -/
def P12535996288123857462.Spec : Prop :=
  ∀ n, P12535996288123857462.a n = (A335460 (n + 1) : ℚ)

end A335460

/-! ## A335460.P8966501004457462160

`∑{e}[n+1, #]!/∏{e}[n+1, #!]-∑{p}[n+1, C(#%n, #)]!`
-/

namespace A335460.P8966501004457462160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ) - (Nat.factorial (∑ p ∈ Nat.primeFactors (f3 n), Nat.choose (p % n) p) : ℚ)

end

end A335460.P8966501004457462160

namespace A335460

/-- `∑{e}[n+1, #]!/∏{e}[n+1, #!]-∑{p}[n+1, C(#%n, #)]!` -/
def P8966501004457462160.Spec : Prop :=
  ∀ n, P8966501004457462160.a n = (A335460 (n + 1) : ℚ)

end A335460

/-! ## A335460.P9247589622186270465

`A008480(n+1)-∑{p}[n+1, gcd(n, #)]!`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A335460

/-- `A008480(n+1)-∑{p}[n+1, gcd(n, #)]!` -/
def P9247589622186270465.Spec : Prop :=
  ∀ n, P9247589622186270465.a n = A335460 (n + 1)

theorem P9247589622186270465.correct : P9247589622186270465.Spec := by
  intro n
  simp only [A335460, Nat.add_sub_cancel]

end A335460

/-! ## A335460.P5387450821824799134

`∑{e}[n+1, #]!/∏{e}[n+1, #!]-A333175(n+1)`
-/

namespace A335460.P5387450821824799134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ) - (A333175 (n + 1) : ℚ)

end

end A335460.P5387450821824799134

namespace A335460

/-- `∑{e}[n+1, #]!/∏{e}[n+1, #!]-A333175(n+1)` -/
def P5387450821824799134.Spec : Prop :=
  ∀ n, P5387450821824799134.a n = (A335460 (n + 1) : ℚ)

end A335460

/-! ## A335460.P13003417422220273680

`∑{e}[n+1, #]!/∏{e}[n+1, #!]-A001221(n+1)!`
-/

namespace A335460.P13003417422220273680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ) - (Nat.factorial (A001221 (n + 1)).toNat : ℚ)

end

end A335460.P13003417422220273680

namespace A335460

/-- `∑{e}[n+1, #]!/∏{e}[n+1, #!]-A001221(n+1)!` -/
def P13003417422220273680.Spec : Prop :=
  ∀ n, P13003417422220273680.a n = (A335460 (n + 1) : ℚ)

end A335460

/-! ## A335460.P4010617329395416470

`∑{e}[n+1, #]!/∏{e}[n+1, #!]-A008480(∏{p}[n+1, #])`
-/

namespace A335460.P4010617329395416470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ) - (A008480 (∏ p ∈ Nat.primeFactors (f3 n), p) : ℚ)

end

end A335460.P4010617329395416470

namespace A335460

/-- `∑{e}[n+1, #]!/∏{e}[n+1, #!]-A008480(∏{p}[n+1, #])` -/
def P4010617329395416470.Spec : Prop :=
  ∀ n, P4010617329395416470.a n = (A335460 (n + 1) : ℚ)

end A335460

/-! ## A335460.P18443184853393918320

`A008480(n+1)-A333175(n+1)`
-/

namespace A335460.P18443184853393918320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (n + 1) - A333175 (n + 1)

end

end A335460.P18443184853393918320

namespace A335460

/-- `A008480(n+1)-A333175(n+1)` -/
def P18443184853393918320.Spec : Prop :=
  ∀ n, P18443184853393918320.a n = A335460 (n + 1)

end A335460

/-! ## A335460.P1648677467030754817

`A008480(n+1)-A001221(n+1)!`
-/

namespace A335460.P1648677467030754817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (n + 1) - (Nat.factorial (A001221 (n + 1)).toNat : ℤ)

end

end A335460.P1648677467030754817

namespace A335460

/-- `A008480(n+1)-A001221(n+1)!` -/
def P1648677467030754817.Spec : Prop :=
  ∀ n, P1648677467030754817.a n = A335460 (n + 1)

end A335460

/-! ## A335460.P17671359565091121537

`∑{e}[n+1, #]!/∏{e}[n+1, #!]-A335452(∏{p}[n+1, #])`
-/

namespace A335460.P17671359565091121537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ) - (A335452 (∏ p ∈ Nat.primeFactors (f3 n), p) : ℚ)

end

end A335460.P17671359565091121537

namespace A335460

/-- `∑{e}[n+1, #]!/∏{e}[n+1, #!]-A335452(∏{p}[n+1, #])` -/
def P17671359565091121537.Spec : Prop :=
  ∀ n, P17671359565091121537.a n = (A335460 (n + 1) : ℚ)

end A335460

/-!
# A335461: Triangle read by rows where T(n,k) is the number of patterns of length n with k runs.

The programs for A335461, the canonical program `A335461.P11126499880155539187` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335461 has offset 0).

The definition of A335461 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A335461.P11126499880155539187

`A337506(A038722(n+1)+A000007(n))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A335461

/-- `A337506(A038722(n+1)+A000007(n))` -/
def P11126499880155539187.Spec : Prop :=
  ∀ n, P11126499880155539187.a n = A335461 n

theorem P11126499880155539187.correct : P11126499880155539187.Spec := by
  intro n
  simp only [A335461]

end A335461

/-! ## A335461.P16036372445591310017

`A129600(A290776(n))`
-/

namespace A335461.P16036372445591310017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129600 (A290776 n).toNat

end

end A335461.P16036372445591310017

namespace A335461

/-- `A129600(A290776(n))` -/
def P16036372445591310017.Spec : Prop :=
  ∀ n, P16036372445591310017.a n = A335461 n

end A335461

/-! ## A335461.P14549929802607779164

`A007895(A291452(n))`
-/

namespace A335461.P14549929802607779164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (A291452 n).toNat

end

end A335461.P14549929802607779164

namespace A335461

/-- `A007895(A291452(n))` -/
def P14549929802607779164.Spec : Prop :=
  ∀ n, P14549929802607779164.a n = A335461 n

end A335461

/-! ## A335461.P2578442907137093854

`A131849(A371994(n))`
-/

namespace A335461.P2578442907137093854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131849 (A371994 n).toNat

end

end A335461.P2578442907137093854

namespace A335461

/-- `A131849(A371994(n))` -/
def P2578442907137093854.Spec : Prop :=
  ∀ n, P2578442907137093854.a n = A335461 n

end A335461

/-! ## A335461.P17908291921639266691

`A159918(A387597(n))`
-/

namespace A335461.P17908291921639266691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159918 (A387597 n).toNat

end

end A335461.P17908291921639266691

namespace A335461

/-- `A159918(A387597(n))` -/
def P17908291921639266691.Spec : Prop :=
  ∀ n, P17908291921639266691.a n = A335461 n

end A335461

/-!
# A335462: Number of (1,2,1) and (2,1,2)-matching permutations of the prime indices of n.

The programs for A335462, there is no canonical definition to state claims against.
-/

/-! ## A335462.P18040285716587415126

`A309865(n)*A353625(n+1)`
-/

namespace A335462.P18040285716587415126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309865 n * A353625 (n + 1)

end

end A335462.P18040285716587415126

/-! ## A335462.P5424669236148590500

`A342017(A276086(n))-1`
-/

namespace A335462.P5424669236148590500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342017 (A276086 n).toNat - 1

end

end A335462.P5424669236148590500

/-! ## A335462.P4367686508047310824

`A028613(A036606(n))`
-/

namespace A335462.P4367686508047310824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028613 (A036606 n).toNat

end

end A335462.P4367686508047310824

/-! ## A335462.P14344462350936695567

`and(A153919(n), A241541(n))`
-/

namespace A335462.P14344462350936695567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A153919 n) (A241541 n)

end

end A335462.P14344462350936695567

/-! ## A335462.P9575801884801535956

`A089267(n)*A322437(n+1)`
-/

namespace A335462.P9575801884801535956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089267 n * A322437 (n + 1)

end

end A335462.P9575801884801535956

/-! ## A335462.P14806790066847712272

`A089267(n)*A322438(n+1)`
-/

namespace A335462.P14806790066847712272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089267 n * A322438 (n + 1)

end

end A335462.P14806790066847712272

/-! ## A335462.P13715169895517449074

`A089267(n)*A328959(n+1)`
-/

namespace A335462.P13715169895517449074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089267 n * A328959 (n + 1)

end

end A335462.P13715169895517449074

/-! ## A335462.P10914863608983997348

`A089267(n)*A353625(n+1)`
-/

namespace A335462.P10914863608983997348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089267 n * A353625 (n + 1)

end

end A335462.P10914863608983997348

/-! ## A335462.P2850985189003883455

`A089267(n)*A379958(n+1)`
-/

namespace A335462.P2850985189003883455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089267 n * A379958 (n + 1)

end

end A335462.P2850985189003883455

/-!
# A335463: Numbers k such that there exists a permutation of the prime indices of k matching both (1,2,1) and (2,1,2).

The programs for A335463, there is no canonical definition to state claims against.
-/

/-! ## A335463.P88732059964104068

`filter[A375397(n+1), A065202(#)]`
-/

namespace A335463.P88732059964104068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375397 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065202 (f1 j).toNat = 1) n)

end

end A335463.P88732059964104068

/-! ## A335463.P7355879814802123025

`∩[A065201(n+1), A375397(n+1)]`
-/

namespace A335463.P7355879814802123025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375397 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A335463.P7355879814802123025

/-! ## A335463.P7275872516179024233

`∪[A036785(n+1), A332642(n+1)]`
-/

namespace A335463.P7275872516179024233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036785 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332642 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335463.P7275872516179024233

/-! ## A335463.P9933805010780328184

`∪[A036785(n+1), A332831(n+1)]`
-/

namespace A335463.P9933805010780328184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036785 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332831 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335463.P9933805010780328184

/-! ## A335463.P9590754170724492249

`∩[A350353(n+1), A398375(n+1)]`
-/

namespace A335463.P9590754170724492249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350353 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398375 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A335463.P9590754170724492249

/-!
# A335464: Number of compositions of n with a run of length > 2.

The programs for A335464, there is no canonical definition to state claims against.
-/

/-! ## A335464.P5600614783818411967

`A011782(n)-A128695(n)`
-/

namespace A335464.P5600614783818411967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A128695 n

end

end A335464.P5600614783818411967

/-! ## A335464.P15742558419648071217

`A000032(C(3, n²))^(n-1)-A128695(n)`
-/

namespace A335464.P15742558419648071217
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (Nat.choose 3 (n ^ 2)) : ℚ) ^ ((n : ℤ) - 1 : ℤ) - (A128695 n : ℚ)

end

end A335464.P15742558419648071217

/-! ## A335464.P984912729094041381

`2^(n-and(1, A000040(n+1)))-A128695(n)`
-/

namespace A335464.P984912729094041381
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - Int.land 1 (A000040 (n + 1)) : ℤ) - (A128695 n : ℚ)

end

end A335464.P984912729094041381

/-! ## A335464.P6147271128004336088

`Δ[A056469(n)]-A128695(n)`
-/

namespace A335464.P6147271128004336088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056469 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A128695 n

end

end A335464.P6147271128004336088

/-! ## A335464.P7957712013229805746

`ceil(2^(n-1))-A232435(A022856(n+2))`
-/

namespace A335464.P7957712013229805746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ - A232435 (A022856 (n + 2)).toNat

end

end A335464.P7957712013229805746

/-!
# A335466: Numbers k such that the k-th composition in standard order (A066099) matches (1,2,1).

The programs for A335466, there is no canonical definition to state claims against.
-/

/-! ## A335466.P8459354749074138194

`comp[A335467(1+n)]`
-/

namespace A335466.P8459354749074138194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335467 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335466.P8459354749074138194

/-! ## A335466.P11530924399145509272

`A375295(comp[A264354(n+1)-A319728(n+4)]+1)`
-/

namespace A335466.P11530924399145509272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264354 (n + 1) - A319728 (n + 4)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375295 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A335466.P11530924399145509272

/-! ## A335466.P6253675077765332631

`filter[A375295(n+1), A368281(#)]`
-/

namespace A335466.P6253675077765332631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375295 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368281 (f1 j).toNat = 1) n)

end

end A335466.P6253675077765332631

/-! ## A335466.P4646541440069787196

`∩[A132016(n+1), A375295(n+1)]`
-/

namespace A335466.P4646541440069787196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132016 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375295 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A335466.P4646541440069787196

/-! ## A335466.P5482678162337898448

`∩[A242485(n+1), A375295(n+1)]`
-/

namespace A335466.P5482678162337898448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375295 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A335466.P5482678162337898448

/-!
# A335467: Numbers k such that the k-th composition in standard order (A066099) avoids the pattern (1,2,1).

The programs for A335467, there is no canonical definition to state claims against.
-/

/-! ## A335467.P1200926585070333337

`comp[A335466(1+n)]`
-/

namespace A335467.P1200926585070333337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335466 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335467.P1200926585070333337

/-! ## A335467.P16932209833087978120

`comp[record[A335466(A286551(n))]]`
-/

namespace A335467.P16932209833087978120
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335466 (A286551 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335467.P16932209833087978120

/-! ## A335467.P15216341935594007892

`comp[record[A335466(A128227(n))]]`
-/

namespace A335467.P15216341935594007892
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335466 (A128227 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335467.P15216341935594007892

/-! ## A335467.P12399981547424478011

`comp[record[A335466(A193738(n))]]`
-/

namespace A335467.P12399981547424478011
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335466 (A193738 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335467.P12399981547424478011

/-!
# A335468: Numbers k such that the k-th composition in standard order (A066099) matches the pattern (2,1,2).

The programs for A335468, there is no canonical definition to state claims against.
-/

/-! ## A335468.P17678734818202923335

`comp[A335469(n+1)]`
-/

namespace A335468.P17678734818202923335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335469 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335468.P17678734818202923335

/-!
# A335469: Numbers k such that the k-th composition in standard order (A066099) avoids the pattern (2,1,2).

The programs for A335469, there is no canonical definition to state claims against.
-/

/-! ## A335469.P10195707818864142796

`comp[A335468(1+n)]`
-/

namespace A335469.P10195707818864142796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335468 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335469.P10195707818864142796

/-!
# A335470: Number of compositions of n matching the pattern (1,2,1).

The programs for A335470, there is no canonical definition to state claims against.
-/

/-! ## A335470.P6216244562250065128

`abs(A335471(n)-ceil(2^(n-1)))`
-/

namespace A335470.P6216244562250065128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A335471 n - ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉|

end

end A335470.P6216244562250065128

/-! ## A335470.P7228662986152619356

`A011782(n)-A335471(n)`
-/

namespace A335470.P7228662986152619356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A335471 n

end

end A335470.P7228662986152619356

/-! ## A335470.P3135576990950820707

`∑[A034008(n)]-A335471(n)`
-/

namespace A335470.P3135576990950820707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A335471 n

end

end A335470.P3135576990950820707

/-! ## A335470.P245799941050315662

`A016116(A004273(n))-A335471(n)`
-/

namespace A335470.P245799941050315662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (A004273 n).toNat - A335471 n

end

end A335470.P245799941050315662

/-! ## A335470.P7858813463620597816

`A003242(n)+A261983(n)-A335471(n)`
-/

namespace A335470.P7858813463620597816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003242 n + (A261983 n - A335471 n)

end

end A335470.P7858813463620597816

/-! ## A335470.P3042119667979583394

`Δ[A131577(n)]-A335471(n)`
-/

namespace A335470.P3042119667979583394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A335471 n

end

end A335470.P3042119667979583394

/-! ## A335470.P13157531942895304295

`A335472(n)+A335473(n)-A335471(n)`
-/

namespace A335470.P13157531942895304295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335472 n + (A335473 n - A335471 n)

end

end A335470.P13157531942895304295

/-! ## A335470.P12301159349202005446

`A038207(A161680(n))-A335471(n)`
-/

namespace A335470.P12301159349202005446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038207 (A161680 n).toNat - A335471 n

end

end A335470.P12301159349202005446

/-!
# A335471: Number of compositions of n avoiding the pattern (1,2,1).

The programs for A335471, there is no canonical definition to state claims against.
-/

/-! ## A335471.P5367026930071528328

`A011782(n)-A335470(n)`
-/

namespace A335471.P5367026930071528328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A335470 n

end

end A335471.P5367026930071528328

/-! ## A335471.P4509745487377040171

`∑[A034008(n)]-A335470(n)`
-/

namespace A335471.P4509745487377040171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A335470 n

end

end A335471.P4509745487377040171

/-! ## A335471.P14708368280779021537

`A003242(n)+A261983(n)-A335470(n)`
-/

namespace A335471.P14708368280779021537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003242 n + (A261983 n - A335470 n)

end

end A335471.P14708368280779021537

/-! ## A335471.P9651222319466120014

`A102726(n)+A335514(n)-A335470(n)`
-/

namespace A335471.P9651222319466120014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102726 n + (A335514 n - A335470 n)

end

end A335471.P9651222319466120014

/-! ## A335471.P15397885956918440193

`A336269(n)+A336273(n)-A335470(n)`
-/

namespace A335471.P15397885956918440193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336269 n + (A336273 n - A335470 n)

end

end A335471.P15397885956918440193

/-! ## A335471.P6189025570698028730

`Δ[A094373(n)]-A335470(n)`
-/

namespace A335471.P6189025570698028730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094373 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A335470 n

end

end A335471.P6189025570698028730

/-! ## A335471.P3853493778843446874

`Δ[A131577(n)]-A335470(n)`
-/

namespace A335471.P3853493778843446874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A335470 n

end

end A335471.P3853493778843446874

/-! ## A335471.P9904920328688066324

`A335472(n)+A335473(n)-A335470(n)`
-/

namespace A335471.P9904920328688066324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335472 n + (A335473 n - A335470 n)

end

end A335471.P9904920328688066324

/-!
# A335472: Number of compositions of n matching the pattern (2,1,2).

The programs for A335472, there is no canonical definition to state claims against.
-/

/-! ## A335472.P3345801040895712313

`ceil(2^(n-1))-A335473(n)`
-/

namespace A335472.P3345801040895712313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ - A335473 n

end

end A335472.P3345801040895712313

/-! ## A335472.P16528466170396377567

`A307835(A042581(n))`
-/

namespace A335472.P16528466170396377567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307835 (A042581 n).toNat

end

end A335472.P16528466170396377567

/-! ## A335472.P13584320807378061873

`A098357(A369530(n+1))`
-/

namespace A335472.P13584320807378061873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098357 (A369530 (n + 1)).toNat

end

end A335472.P13584320807378061873

/-!
# A335473: Number of compositions of n avoiding the pattern (2,1,2).

The programs for A335473, there is no canonical definition to state claims against.
-/

/-! ## A335473.P16153106534207691182

`A011782(n)-A335472(n)`
-/

namespace A335473.P16153106534207691182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A335472 n

end

end A335473.P16153106534207691182

/-! ## A335473.P4438192557683709317

`Δ[A131577(n)]-A335472(n)`
-/

namespace A335473.P4438192557683709317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A335472 n

end

end A335473.P4438192557683709317

/-! ## A335473.P17906807449775926455

`A003242(n)+A261983(n)-A335472(n)`
-/

namespace A335473.P17906807449775926455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003242 n + (A261983 n - A335472 n)

end

end A335473.P17906807449775926455

/-! ## A335473.P15022404257872404313

`A102726(n)+A335514(n)-A335472(n)`
-/

namespace A335473.P15022404257872404313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102726 n + (A335514 n - A335472 n)

end

end A335473.P15022404257872404313

/-! ## A335473.P11637480456676152824

`A335470(n)+A335471(n)-A335472(n)`
-/

namespace A335473.P11637480456676152824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335470 n + (A335471 n - A335472 n)

end

end A335473.P11637480456676152824

/-! ## A335473.P15449532951742172535

`A059268(A055998(n))-A335472(n)`
-/

namespace A335473.P15449532951742172535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 (A055998 n).toNat - A335472 n

end

end A335473.P15449532951742172535

/-!
# A335474: Number of nonempty normal patterns contiguously matched by the n-th composition in standard order.

The programs for A335474, there is no canonical definition to state claims against.
-/

/-! ## A335474.P10394112692869821138

`A335458(n)-1`
-/

namespace A335474.P10394112692869821138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335458 n - 1

end

end A335474.P10394112692869821138

/-! ## A335474.P14309528635080395440

`A057918(A335458(n)²)`
-/

namespace A335474.P14309528635080395440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057918 (A335458 n ^ 2).toNat

end

end A335474.P14309528635080395440

/-! ## A335474.P10016099580083660421

`A086520(A335458(n)²)`
-/

namespace A335474.P10016099580083660421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086520 (A335458 n ^ 2).toNat

end

end A335474.P10016099580083660421

/-! ## A335474.P1110538400283941335

`A088226(A335458(n)²)`
-/

namespace A335474.P1110538400283941335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088226 (A335458 n ^ 2).toNat

end

end A335474.P1110538400283941335

/-! ## A335474.P14596084353612247200

`A214526(A335458(n)²)`
-/

namespace A335474.P14596084353612247200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214526 (A335458 n ^ 2).toNat

end

end A335474.P14596084353612247200

/-! ## A335474.P328447556531263349

`A023444(A335458(n)+1)`
-/

namespace A335474.P328447556531263349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A335458 n + 1).toNat

end

end A335474.P328447556531263349

/-! ## A335474.P1319964202739355455

`A289207(A335458(n)+1)`
-/

namespace A335474.P1319964202739355455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A335458 n + 1).toNat

end

end A335474.P1319964202739355455

/-! ## A335474.P4578088262174641231

`A023445(A335458(n)+2)`
-/

namespace A335474.P4578088262174641231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (A335458 n + 2).toNat

end

end A335474.P4578088262174641231

/-! ## A335474.P4096311618816938731

`A200748(n)%A335458(n)`
-/

namespace A335474.P4096311618816938731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A200748 n) (A335458 n)

end

end A335474.P4096311618816938731

/-! ## A335474.P12603493632268557531

`A070198(n)%A335458(n)`
-/

namespace A335474.P12603493632268557531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A335458 n)

end

end A335474.P12603493632268557531

/-! ## A335474.P16133090216068430408

`A079782(n+1)%A335458(n)`
-/

namespace A335474.P16133090216068430408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A335458 n)

end

end A335474.P16133090216068430408

/-! ## A335474.P8704549036059508300

`A083685(n+1)%A335458(n)`
-/

namespace A335474.P8704549036059508300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A335458 n)

end

end A335474.P8704549036059508300

/-! ## A335474.P582781780642950692

`A121934(n+1)%A335458(n)`
-/

namespace A335474.P582781780642950692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A335458 n)

end

end A335474.P582781780642950692

/-! ## A335474.P6456688844881276798

`A030494(n+1)%A335458(n)`
-/

namespace A335474.P6456688844881276798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030494 (n + 1)) (A335458 n)

end

end A335474.P6456688844881276798

/-! ## A335474.P10284879978384175278

`A072828(n+1)%A335458(n)`
-/

namespace A335474.P10284879978384175278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A335458 n)

end

end A335474.P10284879978384175278

/-!
# A335475: Numbers k such that the k-th composition in standard order (A066099) matches the pattern (1,2,2).

The programs for A335475, there is no canonical definition to state claims against.
-/

/-! ## A335475.P3699088589292561168

`comp[A335525(n+1)]`
-/

namespace A335475.P3699088589292561168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335525 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335475.P3699088589292561168

/-!
# A335476: Numbers k such that the k-th composition in standard order (A066099) matches the pattern (1,1,2).

The programs for A335476, there is no canonical definition to state claims against.
-/

/-! ## A335476.P10330840111404597301

`comp[A335522(n+1)]`
-/

namespace A335476.P10330840111404597301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335522 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335476.P10330840111404597301

/-! ## A335476.P12214477616617229627

`lt[2, gcd(A245195(n), A245538(n+1))]`
-/

namespace A335476.P12214477616617229627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A245195 n) (A245538 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A335476.P12214477616617229627

/-!
# A335477: Numbers k such that the k-th composition in standard order (A066099) matches the pattern (2,2,1).

The programs for A335477, there is no canonical definition to state claims against.
-/

/-! ## A335477.P1046964990397224831

`comp[A335524(n+1)]`
-/

namespace A335477.P1046964990397224831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335524 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335477.P1046964990397224831

/-!
# A335478: Numbers k such that the k-th composition in standard order (A066099) matches the pattern (2,1,1).

The programs for A335478, there is no canonical definition to state claims against.
-/

/-! ## A335478.P13977984651085253008

`comp[A335523(n+1)]`
-/

namespace A335478.P13977984651085253008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335523 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335478.P13977984651085253008

/-!
# A335479: Numbers k such that the k-th composition in standard order (A066099) matches the pattern (1,2,3).

The programs for A335479, there is no canonical definition to state claims against.
-/

/-! ## A335479.P13674112939772890667

`lt[A351449(A152947(n+1)), A124760(n)]`
-/

namespace A335479.P13674112939772890667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351449 (A152947 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124760 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A335479.P13674112939772890667

/-!
# A335480: Numbers k such that the k-th composition in standard order (A066099) matches the pattern (1,3,2).

The programs for A335480, there is no canonical definition to state claims against.
-/

/-! ## A335480.P3870714274805648066

`eq[3, A227752(n*gcd(4, n)%4)]-1`
-/

namespace A335480.P3870714274805648066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227752 (n * (Nat.gcd 4 n % 4))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A335480.P3870714274805648066

/-!
# A335481: Numbers k such that the k-th composition in standard order (A066099) matches the pattern (2,1,3).

The programs for A335481, there is no canonical definition to state claims against.
-/

/-! ## A335481.P15731132979272835589

`A161821(C(A335482(n+1), A073201(n)))`
-/

namespace A335481.P15731132979272835589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161821 (Nat.choose (A335482 (n + 1)).toNat (A073201 n).toNat)

end

end A335481.P15731132979272835589

/-!
# A335482: Numbers k such that the k-th composition in standard order (A066099) matches the pattern (2,3,1).

The programs for A335482, there is no canonical definition to state claims against.
-/

/-! ## A335482.P2683787365370307736

`A000408(A294297(n+1)%A259365(n+1))`
-/

namespace A335482.P2683787365370307736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000408 (Int.tmod (A294297 (n + 1)) (A259365 (n + 1))).toNat

end

end A335482.P2683787365370307736

/-!
# A335483: Numbers k such that the k-th composition in standard order (A066099) matches the pattern (3,1,2).

The programs for A335483, there is no canonical definition to state claims against.
-/

/-! ## A335483.P6694956312184204437

`A335484(n+1)+A008479(A001077(n))`
-/

namespace A335483.P6694956312184204437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335484 (n + 1) + A008479 (A001077 n).toNat

end

end A335483.P6694956312184204437

/-!
# A335484: Numbers k such that the k-th composition in standard order (A066099) matches the pattern (3,2,1).

The programs for A335484, there is no canonical definition to state claims against.
-/

/-! ## A335484.P14058362140655181832

`A335483(n+1)-A329325(A335837(n))`
-/

namespace A335484.P14058362140655181832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335483 (n + 1) - A329325 (A335837 n).toNat

end

end A335484.P14058362140655181832

/-! ## A335484.P9377909669727282262

`A335483(n+1)-A211097(A131178(n+1))`
-/

namespace A335484.P9377909669727282262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335483 (n + 1) - A211097 (A131178 (n + 1)).toNat

end

end A335484.P9377909669727282262

/-!
# A335485: Numbers k such that the k-th composition in standard order (A066099) is not weakly decreasing.

The programs for A335485, there is no canonical definition to state claims against.
-/

/-! ## A335485.P3333609108923254071

`comp[A114994(n)]`
-/

namespace A335485.P3333609108923254071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114994 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335485.P3333609108923254071

/-! ## A335485.P5758440680596680615

`lt[0, A124760(n)]`
-/

namespace A335485.P5758440680596680615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124760 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A335485.P5758440680596680615

/-! ## A335485.P15328353689514713002

`lt[1, A124765(n)]`
-/

namespace A335485.P15328353689514713002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124765 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A335485.P15328353689514713002

/-! ## A335485.P14990276531007500251

`eq[0, A001222(a(A124760(n)))]` with `a(0)=2`
-/

namespace A335485.P14990276531007500251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  A001222 (f2 (A124760 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A335485.P14990276531007500251

/-! ## A335485.P14991850701546232660

`comp[eq[A000120(n), A124768(n)]]`
-/

namespace A335485.P14991850701546232660
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124768 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A335485.P14991850701546232660

/-! ## A335485.P14954792740638916248

`comp[eq[0, A124760(2*n+1)]]`
-/

namespace A335485.P14954792740638916248
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124760 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A335485.P14954792740638916248

/-! ## A335485.P4952250298975719764

`comp[eq[1, A124765(2*n+1)]]`
-/

namespace A335485.P4952250298975719764
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124765 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A335485.P4952250298975719764

/-! ## A335485.P5097222415729629950

`eq[2, A040000(n*A124760(n))]`
-/

namespace A335485.P5097222415729629950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 ((n : ℤ) * A124760 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A335485.P5097222415729629950

/-! ## A335485.P7116039099184575043

`comp[A233249(n+1)]`
-/

namespace A335485.P7116039099184575043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233249 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335485.P7116039099184575043

/-! ## A335485.P9587278685130703211

`eq[0, A322585(A057335(n))]`
-/

namespace A335485.P9587278685130703211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322585 (A057335 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A335485.P9587278685130703211

/-!
# A335486: Numbers k such that the k-th composition in standard order (A066099) is not weakly increasing.

The programs for A335486, there is no canonical definition to state claims against.
-/

/-! ## A335486.P12873003917583627810

`comp[A225620(n+1)-1]+1`
-/

namespace A335486.P12873003917583627810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225620 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A335486.P12873003917583627810

/-! ## A335486.P8542690896953302995

`lt[0, A124761(n)]`
-/

namespace A335486.P8542690896953302995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124761 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A335486.P8542690896953302995

/-! ## A335486.P10661795482757053347

`lt[1, A124766(n)]`
-/

namespace A335486.P10661795482757053347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124766 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A335486.P10661795482757053347

/-! ## A335486.P7700886235497999431

`lt[A124769(n), A000120(n)]`
-/

namespace A335486.P7700886235497999431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124769 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A335486.P7700886235497999431

/-! ## A335486.P3960769993351975997

`lt[A124762(n), A124763(n)]`
-/

namespace A335486.P3960769993351975997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124762 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124763 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A335486.P3960769993351975997

/-! ## A335486.P5537977448708268379

`eq[0, A001222(a(A124761(n)))]` with `a(0)=2`
-/

namespace A335486.P5537977448708268379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  A001222 (f2 (A124761 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A335486.P5537977448708268379

/-! ## A335486.P12966901606695773822

`eq[1, A025854(a(A124761(n)))]` with `a(0)=2`
-/

namespace A335486.P12966901606695773822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  A025854 (f2 (A124761 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A335486.P12966901606695773822

/-! ## A335486.P18080216087974789095

`eq[1, A000010(a(A124761(n)))]` with `a(0)=3`
-/

namespace A335486.P18080216087974789095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A000010 (f2 (A124761 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A335486.P18080216087974789095

/-! ## A335486.P14787118765670793570

`lt[n+1, A233569(n+1)]+1`
-/

namespace A335486.P14787118765670793570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233569 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A335486.P14787118765670793570

/-! ## A335486.P3048152473070936028

`comp[A333220(n+1)]`
-/

namespace A335486.P3048152473070936028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333220 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335486.P3048152473070936028

/-! ## A335486.P12184650950043622653

`comp[A233569(n)]`
-/

namespace A335486.P12184650950043622653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233569 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335486.P12184650950043622653

/-!
# A335487: Number of (1,1)-matching permutations of the prime indices of n.

The programs for A335487, the canonical program `A335487.P12532228903726520883` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335487 has offset 1).

The definition of A335487 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A335487.P12532228903726520883

`(∑{e}[n+1, #]!/∏{e}[n+1, #!])%∑{e}[n+1, #]!`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A335487

/-- `(∑{e}[n+1, #]!/∏{e}[n+1, #!])%∑{e}[n+1, #]!` -/
def P12532228903726520883.Spec : Prop :=
  ∀ n, P12532228903726520883.a n = A335487 (n + 1)

theorem P12532228903726520883.correct : P12532228903726520883.Spec := by
  intro n
  simp only [A335487, Nat.add_sub_cancel]

end A335487

/-! ## A335487.P3134335883903279825

`A008480(n+1)%∑{e}[n+1, #]!`
-/

namespace A335487.P3134335883903279825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008480 (n + 1)) (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℤ)

end

end A335487.P3134335883903279825

namespace A335487

/-- `A008480(n+1)%∑{e}[n+1, #]!` -/
def P3134335883903279825.Spec : Prop :=
  ∀ n, P3134335883903279825.a n = A335487 (n + 1)

end A335487

/-! ## A335487.P9976855080379854979

`(∑{e}[n+1, #]!/∏{e}[n+1, #!])%A130675(n+1)`
-/

namespace A335487.P9976855080379854979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ))) (A130675 (n + 1))

end

end A335487.P9976855080379854979

namespace A335487

/-- `(∑{e}[n+1, #]!/∏{e}[n+1, #!])%A130675(n+1)` -/
def P9976855080379854979.Spec : Prop :=
  ∀ n, P9976855080379854979.a n = A335487 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9976855080379854979.correct : P9976855080379854979.Spec := by
  sequence_tactic Tactics.offset_window_closers [A335487] [A335487.P9976855080379854979.f1, A335487.P9976855080379854979.f2, A335487.P9976855080379854979.a, A335487.P12532228903726520883.f1, A335487.P12532228903726520883.f2, A335487.P12532228903726520883.f3, A335487.P12532228903726520883.a] []

end A335487

/-! ## A335487.P12348805937729935250

`ceil(∑{e}[n+1, #]!/∏{e}[n+1, #!])%A351310(n+1)`
-/

namespace A335487.P12348805937729935250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈(Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ)⌉ (A351310 (n + 1))

end

end A335487.P12348805937729935250

namespace A335487

/-- `ceil(∑{e}[n+1, #]!/∏{e}[n+1, #!])%A351310(n+1)` -/
def P12348805937729935250.Spec : Prop :=
  ∀ n, P12348805937729935250.a n = A335487 (n + 1)

end A335487

/-! ## A335487.P15752342937057714116

`∑{e}[n+1, #]!/∏{e}[n+1, #!]*A353235(2^∑{e}[n+1, #-1])`
-/

namespace A335487.P15752342937057714116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ) * (A353235 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f3 n), ((Nat.factorization (f3 n) p : ℤ) - 1) : ℤ))).toNat : ℚ)

end

end A335487.P15752342937057714116

namespace A335487

/-- `∑{e}[n+1, #]!/∏{e}[n+1, #!]*A353235(2^∑{e}[n+1, #-1])` -/
def P15752342937057714116.Spec : Prop :=
  ∀ n, P15752342937057714116.a n = (A335487 (n + 1) : ℚ)

end A335487

/-! ## A335487.P3795378345417279950

`A008480(n+1)-A335489(n+1)`
-/

namespace A335487.P3795378345417279950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (n + 1) - A335489 (n + 1)

end

end A335487.P3795378345417279950

namespace A335487

/-- `A008480(n+1)-A335489(n+1)` -/
def P3795378345417279950.Spec : Prop :=
  ∀ n, P3795378345417279950.a n = A335487 (n + 1)

end A335487

/-! ## A335487.P11417696665458222697

`A008480(n+1)*A107078(n+1)`
-/

namespace A335487.P11417696665458222697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (n + 1) * A107078 (n + 1)

end

end A335487.P11417696665458222697

namespace A335487

/-- `A008480(n+1)*A107078(n+1)` -/
def P11417696665458222697.Spec : Prop :=
  ∀ n, P11417696665458222697.a n = A335487 (n + 1)

end A335487

/-! ## A335487.P4552974259536208010

`A107078(n+1)*A168324(n+1)`
-/

namespace A335487.P4552974259536208010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107078 (n + 1) * A168324 (n + 1)

end

end A335487.P4552974259536208010

namespace A335487

/-- `A107078(n+1)*A168324(n+1)` -/
def P4552974259536208010.Spec : Prop :=
  ∀ n, P4552974259536208010.a n = A335487 (n + 1)

end A335487

/-! ## A335487.P347044951960739576

`A008480(n+1)%A351316(n+1)`
-/

namespace A335487.P347044951960739576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008480 (n + 1)) (A351316 (n + 1))

end

end A335487.P347044951960739576

namespace A335487

/-- `A008480(n+1)%A351316(n+1)` -/
def P347044951960739576.Spec : Prop :=
  ∀ n, P347044951960739576.a n = A335487 (n + 1)

end A335487

/-! ## A335487.P13477308445570016132

`A168324(n+1)%A351316(n+1)`
-/

namespace A335487.P13477308445570016132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A168324 (n + 1)) (A351316 (n + 1))

end

end A335487.P13477308445570016132

namespace A335487

/-- `A168324(n+1)%A351316(n+1)` -/
def P13477308445570016132.Spec : Prop :=
  ∀ n, P13477308445570016132.a n = A335487 (n + 1)

end A335487

/-! ## A335487.P16399583389706140031

`(1-A008966(n+1))*A008480(n+1)`
-/

namespace A335487.P16399583389706140031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A008966 (n + 1)) * A008480 (n + 1)

end

end A335487.P16399583389706140031

namespace A335487

/-- `(1-A008966(n+1))*A008480(n+1)` -/
def P16399583389706140031.Spec : Prop :=
  ∀ n, P16399583389706140031.a n = A335487 (n + 1)

end A335487

/-! ## A335487.P8648226874558012269

`A008480(n+1)-lcm(A008480(n+1), A008683(n+1))`
-/

namespace A335487.P8648226874558012269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (n + 1) - (Int.lcm (A008480 (n + 1)) (A008683 (n + 1)) : ℤ)

end

end A335487.P8648226874558012269

namespace A335487

/-- `A008480(n+1)-lcm(A008480(n+1), A008683(n+1))` -/
def P8648226874558012269.Spec : Prop :=
  ∀ n, P8648226874558012269.a n = A335487 (n + 1)

end A335487

/-! ## A335487.P9616647416144744592

`(1-char[∏{p}[n, #]-1])*∑{e}[n+1, #]!/∏{e}[n+1, #!]`
-/

namespace A335487.P9616647416144744592
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℤ) - 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) : ℚ) * ((Nat.factorial (∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f4 n), Nat.factorial (Nat.factorization (f4 n) p) : ℕ) : ℚ))

end

end A335487.P9616647416144744592

namespace A335487

/-- `(1-char[∏{p}[n, #]-1])*∑{e}[n+1, #]!/∏{e}[n+1, #!]` -/
def P9616647416144744592.Spec : Prop :=
  ∀ n, P9616647416144744592.a n = (A335487 (n + 1) : ℚ)

end A335487

/-!
# A335488: Numbers k such that the k-th composition in standard order (A066099) matches the pattern (1,1).

The programs for A335488, there is no canonical definition to state claims against.
-/

/-! ## A335488.P13979761463170510098

`comp[A233564(1+n)]`
-/

namespace A335488.P13979761463170510098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233564 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335488.P13979761463170510098

/-! ## A335488.P16886105476294757870

`comp[record[A233564(A022446(n))]]`
-/

namespace A335488.P16886105476294757870
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233564 (A022446 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335488.P16886105476294757870

/-! ## A335488.P18414720067373904792

`comp[record[A233564(A065648(n))]]`
-/

namespace A335488.P18414720067373904792
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233564 (A065648 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335488.P18414720067373904792

/-! ## A335488.P14680184612707820131

`comp[record[A233564(A133310(n))]]`
-/

namespace A335488.P14680184612707820131
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233564 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335488.P14680184612707820131

/-! ## A335488.P2865897805230457233

`comp[record[A233564(A152271(n))]]`
-/

namespace A335488.P2865897805230457233
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233564 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335488.P2865897805230457233

/-! ## A335488.P16271143788247639824

`∪[A348612(n+1), A351291(n+1)]`
-/

namespace A335488.P16271143788247639824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348612 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351291 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335488.P16271143788247639824

/-! ## A335488.P10672992241425387142

`∪[A348612(n+1), A374253(n+1)]`
-/

namespace A335488.P10672992241425387142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348612 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335488.P10672992241425387142

/-! ## A335488.P15261694950779026896

`∪[A348612(n+1), A374254(n+1)]`
-/

namespace A335488.P15261694950779026896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348612 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374254 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335488.P15261694950779026896

/-! ## A335488.P14028815571885031881

`comp[record[A233564(A028920(n))]]`
-/

namespace A335488.P14028815571885031881
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233564 (A028920 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A335488.P14028815571885031881

/-! ## A335488.P15553782515786214249

`lt[1, A327499(A057335(n))]`
-/

namespace A335488.P15553782515786214249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327499 (A057335 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A335488.P15553782515786214249

/-!
# A335489: Number of strict permutations of the prime indices of n.

The programs for A335489, the canonical program `A335489.P12372388035441520252` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A335489 has offset 1).

The definition of A335489 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A335489.P10117416098982704718

`A281188(n+1)-char[3]`
-/

namespace A335489.P10117416098982704718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281188 (n + 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A335489.P10117416098982704718

namespace A335489

/-- `A281188(n+1)-char[3]` -/
def P10117416098982704718.Spec : Prop :=
  ∀ n, P10117416098982704718.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P9303878265737307426

`A382773(A046523(n+1))`
-/

namespace A335489.P9303878265737307426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382773 (A046523 (n + 1)).toNat

end

end A335489.P9303878265737307426

namespace A335489

/-- `A382773(A046523(n+1))` -/
def P9303878265737307426.Spec : Prop :=
  ∀ n, P9303878265737307426.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P12372388035441520252

`A267866(n)*A281188(n+1)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A335489

/-- `A267866(n)*A281188(n+1)` -/
def P12372388035441520252.Spec : Prop :=
  ∀ n, P12372388035441520252.a n = A335489 (n + 1)

theorem P12372388035441520252.correct : P12372388035441520252.Spec := by
  intro n
  simp only [A335489, Nat.add_sub_cancel]

end A335489

/-! ## A335489.P15638780774316263450

`A267871(n)*A281188(n+1)`
-/

namespace A335489.P15638780774316263450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267871 n * A281188 (n + 1)

end

end A335489.P15638780774316263450

namespace A335489

/-- `A267871(n)*A281188(n+1)` -/
def P15638780774316263450.Spec : Prop :=
  ∀ n, P15638780774316263450.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P249932904228955027

`A281188(n+1)%A030434(n)`
-/

namespace A335489.P249932904228955027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A281188 (n + 1)) (A030434 n)

end

end A335489.P249932904228955027

namespace A335489

/-- `A281188(n+1)%A030434(n)` -/
def P249932904228955027.Spec : Prop :=
  ∀ n, P249932904228955027.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P10553977609338989613

`xor(A185013(n), A281188(n+1))`
-/

namespace A335489.P10553977609338989613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A185013 n) (A281188 (n + 1))

end

end A335489.P10553977609338989613

namespace A335489

/-- `xor(A185013(n), A281188(n+1))` -/
def P10553977609338989613.Spec : Prop :=
  ∀ n, P10553977609338989613.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P60922654147313355

`A008480(n+1)-A335487(n+1)`
-/

namespace A335489.P60922654147313355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (n + 1) - A335487 (n + 1)

end

end A335489.P60922654147313355

namespace A335489

/-- `A008480(n+1)-A335487(n+1)` -/
def P60922654147313355.Spec : Prop :=
  ∀ n, P60922654147313355.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P10977518801390276249

`A008480(n+1)*A008966(n+1)`
-/

namespace A335489.P10977518801390276249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (n + 1) * A008966 (n + 1)

end

end A335489.P10977518801390276249

namespace A335489

/-- `A008480(n+1)*A008966(n+1)` -/
def P10977518801390276249.Spec : Prop :=
  ∀ n, P10977518801390276249.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P13845911070732263300

`A008966(n+1)*A050363(n+1)`
-/

namespace A335489.P13845911070732263300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) * A050363 (n + 1)

end

end A335489.P13845911070732263300

namespace A335489

/-- `A008966(n+1)*A050363(n+1)` -/
def P13845911070732263300.Spec : Prop :=
  ∀ n, P13845911070732263300.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P3024781619170415729

`A008966(n+1)*A050379(n+1)`
-/

namespace A335489.P3024781619170415729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) * A050379 (n + 1)

end

end A335489.P3024781619170415729

namespace A335489

/-- `A008966(n+1)*A050379(n+1)` -/
def P3024781619170415729.Spec : Prop :=
  ∀ n, P3024781619170415729.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P15799153813586881138

`A008966(n+1)*A130675(n+1)`
-/

namespace A335489.P15799153813586881138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) * A130675 (n + 1)

end

end A335489.P15799153813586881138

namespace A335489

/-- `A008966(n+1)*A130675(n+1)` -/
def P15799153813586881138.Spec : Prop :=
  ∀ n, P15799153813586881138.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P12406249430370345659

`A008966(n+1)*A281188(n+1)`
-/

namespace A335489.P12406249430370345659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) * A281188 (n + 1)

end

end A335489.P12406249430370345659

namespace A335489

/-- `A008966(n+1)*A281188(n+1)` -/
def P12406249430370345659.Spec : Prop :=
  ∀ n, P12406249430370345659.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P7263436961166447705

`A008966(n+1)*A329617(n+1)`
-/

namespace A335489.P7263436961166447705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) * A329617 (n + 1)

end

end A335489.P7263436961166447705

namespace A335489

/-- `A008966(n+1)*A329617(n+1)` -/
def P7263436961166447705.Spec : Prop :=
  ∀ n, P7263436961166447705.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P7591288497173911833

`A008966(n+1)*A333175(n+1)`
-/

namespace A335489.P7591288497173911833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) * A333175 (n + 1)

end

end A335489.P7591288497173911833

namespace A335489

/-- `A008966(n+1)*A333175(n+1)` -/
def P7591288497173911833.Spec : Prop :=
  ∀ n, P7591288497173911833.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P173551254556797679

`A008966(n+1)*A335449(n+1)`
-/

namespace A335489.P173551254556797679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) * A335449 (n + 1)

end

end A335489.P173551254556797679

namespace A335489

/-- `A008966(n+1)*A335449(n+1)` -/
def P173551254556797679.Spec : Prop :=
  ∀ n, P173551254556797679.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P8788644560353944142

`A008966(n+1)*A335450(n+1)`
-/

namespace A335489.P8788644560353944142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) * A335450 (n + 1)

end

end A335489.P8788644560353944142

namespace A335489

/-- `A008966(n+1)*A335450(n+1)` -/
def P8788644560353944142.Spec : Prop :=
  ∀ n, P8788644560353944142.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P491575086446484258

`A008966(n+1)*A335451(n+1)`
-/

namespace A335489.P491575086446484258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) * A335451 (n + 1)

end

end A335489.P491575086446484258

namespace A335489

/-- `A008966(n+1)*A335451(n+1)` -/
def P491575086446484258.Spec : Prop :=
  ∀ n, P491575086446484258.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P12399837100080765225

`A008966(n+1)*A335511(n+1)`
-/

namespace A335489.P12399837100080765225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) * A335511 (n + 1)

end

end A335489.P12399837100080765225

namespace A335489

/-- `A008966(n+1)*A335511(n+1)` -/
def P12399837100080765225.Spec : Prop :=
  ∀ n, P12399837100080765225.a n = A335489 (n + 1)

end A335489

/-! ## A335489.P6773933706185425194

`lcm(A008480(n+1), A008683(n+1))`
-/

namespace A335489.P6773933706185425194
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008480 (n + 1)) (A008683 (n + 1))

end

end A335489.P6773933706185425194

namespace A335489

/-- `lcm(A008480(n+1), A008683(n+1))` -/
def P6773933706185425194.Spec : Prop :=
  ∀ n, (P6773933706185425194.a n : ℤ) = A335489 (n + 1)

end A335489

/-! ## A335489.P10143221938597081621

`lcm(A050379(n+1), A069158(n+1))`
-/

namespace A335489.P10143221938597081621
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A050379 (n + 1)) (A069158 (n + 1))

end

end A335489.P10143221938597081621

namespace A335489

/-- `lcm(A050379(n+1), A069158(n+1))` -/
def P10143221938597081621.Spec : Prop :=
  ∀ n, (P10143221938597081621.a n : ℤ) = A335489 (n + 1)

end A335489

/-! ## A335489.P4825539372495414682

`∑{e}[n+1, #]!*char[∏{p}[n, #]-1]`
-/

namespace A335489.P4825539372495414682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) * (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

end

end A335489.P4825539372495414682

namespace A335489

/-- `∑{e}[n+1, #]!*char[∏{p}[n, #]-1]` -/
def P4825539372495414682.Spec : Prop :=
  ∀ n, (P4825539372495414682.a n : ℤ) = A335489 (n + 1)

end A335489

/-!
# A335490: Isosceles triangle read by rows in which each term is the least positive integer satisfying the condition that no row, diagonal, or antidiagonal contains a repeated term.

The programs for A335490, there is no canonical definition to state claims against.
-/

/-! ## A335490.P720148777327149191

`A296339(n)+1`
-/

namespace A335490.P720148777327149191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296339 n + 1

end

end A335490.P720148777327149191

/-! ## A335490.P17586073102400694099

`A348553(A296339(n))`
-/

namespace A335490.P17586073102400694099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348553 (A296339 n).toNat

end

end A335490.P17586073102400694099

/-! ## A335490.P12020688090245039779

`A175213(A296339(n)²)`
-/

namespace A335490.P12020688090245039779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175213 (A296339 n ^ 2).toNat

end

end A335490.P12020688090245039779

/-! ## A335490.P18220922720835683297

`A260056(A296339(n)²)`
-/

namespace A335490.P18220922720835683297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260056 (A296339 n ^ 2).toNat

end

end A335490.P18220922720835683297

/-! ## A335490.P2983232550003586556

`A264766(A296339(n)²)`
-/

namespace A335490.P2983232550003586556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264766 (A296339 n ^ 2).toNat

end

end A335490.P2983232550003586556

/-! ## A335490.P546952155878515985

`A008619(2*A296339(n))`
-/

namespace A335490.P546952155878515985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A296339 n).toNat

end

end A335490.P546952155878515985

/-! ## A335490.P14002229554224887790

`A028242(2*A296339(n))`
-/

namespace A335490.P14002229554224887790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (2 * A296339 n).toNat

end

end A335490.P14002229554224887790

/-! ## A335490.P16673715018801669057

`A029579(2*A296339(n))`
-/

namespace A335490.P16673715018801669057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 (2 * A296339 n).toNat

end

end A335490.P16673715018801669057

/-! ## A335490.P1952571887156483380

`A008611(3*A296339(n))`
-/

namespace A335490.P1952571887156483380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (3 * A296339 n).toNat

end

end A335490.P1952571887156483380

/-! ## A335490.P4305871224736756720

`A008612(6*A296339(n))`
-/

namespace A335490.P4305871224736756720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (6 * A296339 n).toNat

end

end A335490.P4305871224736756720

/-!
# A335491: a(n) is the smallest number m with exactly n divisors whose last digit equals the last digit of m.

The programs for A335491, there is no canonical definition to state claims against.
-/

/-! ## A335491.P874288330254959064

`20*A349526(a(n-1)+1)` with `a(0)=1, a(1)=11`
-/

namespace A335491.P874288330254959064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n a =>
  20 * A349526 (a (n - 1) + 1).toNat

end

end A335491.P874288330254959064

/-!
# A335495: Numbers k with a Goldbach partition (p,q) such that k | (p*q +- 1).

The programs for A335495, there is no canonical definition to state claims against.
-/

/-! ## A335495.P2590887070715031662

`∪[A336582(1+n), A336583(n+1)]`
-/

namespace A335495.P2590887070715031662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336582 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336583 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A335495.P2590887070715031662

/-!
# A335497: a(1) = 1, and for any n > 0, a(n+1) is the number of times the decimal representation of a(n) appears in the concatenation of the first n terms, possibly with overlap.

The programs for A335497, there is no canonical definition to state claims against.
-/

/-! ## A335497.P7014871985721980591

`A309872(n+1)%(A134829(n)+5)`
-/

namespace A335497.P7014871985721980591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A309872 (n + 1)) (A134829 n + 5)

end

end A335497.P7014871985721980591

