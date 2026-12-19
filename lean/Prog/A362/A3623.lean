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
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C048
import Seq.B000.C049
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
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
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A362300: a(n) = n! * Sum_{k=0..floor(n/3)} (n/3)^k * binomial(n-2*k,k)/(n-2*k)!.

The programs for A362300, there is no canonical definition to state claims against.
-/

/-! ## A362300.P3186051077505102036

`A362043(C(n+2*n+1, 2)+n)`
-/

namespace A362300.P3186051077505102036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362043 (Nat.choose (n + 2 * n + 1) 2 + n)

end

end A362300.P3186051077505102036

/-! ## A362300.P14698892639141767039

`A140274(A047136(n))`
-/

namespace A362300.P14698892639141767039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140274 (A047136 n).toNat

end

end A362300.P14698892639141767039

/-!
# A362301: a(n) = n! * Sum_{k=0..floor(n/3)} n^k * binomial(n-2*k,k)/(n-2*k)!.

The programs for A362301, there is no canonical definition to state claims against.
-/

/-! ## A362301.P1560104833085083293

`A020488(n+2)*C(n, 3)+1`
-/

namespace A362301.P1560104833085083293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020488 (n + 2) * (Nat.choose n 3 : ℤ) + 1

end

end A362301.P1560104833085083293

/-! ## A362301.P5636449527527967241

`A002330(48*a(n-1)+1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A362301.P5636449527527967241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A002330 (48 * a (n - 1) + 1).toNat

end

end A362301.P5636449527527967241

/-!
# A362302: Square array T(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where T(n,k) = n! * Sum_{j=0..floor(n/3)} (-k/6)^j * binomial(n-2*j,j)/(n-2*j)!.

The programs for A362302, there is no canonical definition to state claims against.
-/

/-! ## A362302.P11794149269104428833

`1-A351831(A362043(n))`
-/

namespace A362302.P11794149269104428833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A351831 (A362043 n).toNat

end

end A362302.P11794149269104428833

/-! ## A362302.P1914612862961062614

`A030057(A085104(n+1))-A362043(n)`
-/

namespace A362302.P1914612862961062614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030057 (A085104 (n + 1)).toNat - A362043 n

end

end A362302.P1914612862961062614

/-! ## A362302.P14025314052397549637

`A040000(A128824(n+1))-A362043(n)`
-/

namespace A362302.P14025314052397549637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 (A128824 (n + 1)).toNat - A362043 n

end

end A362302.P14025314052397549637

/-! ## A362302.P12988707112798792110

`A048272(A142114(n+1))-A362043(n)`
-/

namespace A362302.P12988707112798792110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048272 (A142114 (n + 1)).toNat - A362043 n

end

end A362302.P12988707112798792110

/-! ## A362302.P2481960287920416755

`A287841(A085041(n+1))-A362043(n)`
-/

namespace A362302.P2481960287920416755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287841 (A085041 (n + 1)).toNat - A362043 n

end

end A362302.P2481960287920416755

/-!
# A362303: a(n) = n! * Sum_{k=0..floor(n/3)} (-n/6)^k * binomial(n-2*k,k)/(n-2*k)!.

The programs for A362303, the canonical program `A362303.P1146238917330856846` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362303 has offset 0).

The definition of A362303 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362303.P1146238917330856846

`n!*∑{#}[floor(n/3), (-n/6)^#*C(n-2*#, #)/(n-2*#)!]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362303

/-- `n!*∑{#}[floor(n/3), (-n/6)^#*C(n-2*#, #)/(n-2*#)!]` -/
def P1146238917330856846.Spec : Prop :=
  ∀ n, P1146238917330856846.a n = (A362303 n : ℚ)

end A362303

/-! ## A362303.P9538649055125587021

`A362302(∑[4*n])`
-/

namespace A362303.P9538649055125587021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362302 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A362303.P9538649055125587021

namespace A362303

/-- `A362302(∑[4*n])` -/
def P9538649055125587021.Spec : Prop :=
  ∀ n, P9538649055125587021.a n = A362303 n

end A362303

/-!
# A362304: a(n) = n! * Sum_{k=0..floor(n/3)} (-n/3)^k * binomial(n-2*k,k)/(n-2*k)!.

The programs for A362304, there is no canonical definition to state claims against.
-/

/-! ## A362304.P5509804932953723941

`A362302(C(n+2*n+1, 2)+n)`
-/

namespace A362304.P5509804932953723941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362302 (Nat.choose (n + 2 * n + 1) 2 + n)

end

end A362304.P5509804932953723941

/-!
# A362305: a(n) = n! * Sum_{k=0..floor(n/3)} (-n)^k * binomial(n-2*k,k)/(n-2*k)!.

The programs for A362305, the canonical program `A362305.P14402447885765661287` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362305 has offset 0).

The definition of A362305 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362305.P14402447885765661287

`n!*∑{#}[floor(n/3), (-n)^#*C(n-2*#, #)/(n-2*#)!]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362305

/-- `n!*∑{#}[floor(n/3), (-n)^#*C(n-2*#, #)/(n-2*#)!]` -/
def P14402447885765661287.Spec : Prop :=
  ∀ n, P14402447885765661287.a n = (A362305 n : ℚ)

end A362305

/-! ## A362305.P4910484422783659971

`A022958(A362301(n))`
-/

namespace A362305.P4910484422783659971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022958 (A362301 n).toNat

end

end A362305.P4910484422783659971

namespace A362305

/-- `A022958(A362301(n))` -/
def P4910484422783659971.Spec : Prop :=
  ∀ n, P4910484422783659971.a n = A362305 n

end A362305

/-!
# A362306: a(n) is the least squarefree semiprime > a(n-1) and coprime to a(n-1), with a(1) = 6.

The programs for A362306, there is no canonical definition to state claims against.
-/

/-! ## A362306.P130618078678012983

`A094548(a(n-1))` with `a(0)=6`
-/

namespace A362306.P130618078678012983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  A094548 (a (n - 1)).toNat

end

end A362306.P130618078678012983

/-! ## A362306.P5380781818438410072

`∩[A006881(A250042(n+1)), A291166(n+1)]`
-/

namespace A362306.P5380781818438410072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006881 (A250042 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291166 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A362306.P5380781818438410072

/-!
# A362308: Triangle read by rows. Number of perfect matchings by number of connected components.

The programs for A362308, there is no canonical definition to state claims against.
-/

/-! ## A362308.P14022258608135652375

`A384362(n)%A111382(A286785(n))`
-/

namespace A362308.P14022258608135652375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A384362 n) (A111382 (A286785 n).toNat)

end

end A362308.P14022258608135652375

/-! ## A362308.P5410641122540416562

`A245898(A026780(n))-char[A098568(n)]`
-/

namespace A362308.P5410641122540416562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098568 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245898 (A026780 n).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A362308.P5410641122540416562

/-! ## A362308.P15502226983424401313

`A293881(n)+A002262(A083961(n+1))`
-/

namespace A362308.P15502226983424401313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293881 n + A002262 (A083961 (n + 1)).toNat

end

end A362308.P15502226983424401313

/-! ## A362308.P12429592332033109062

`A347635(A001987(n+1))+A293881(n)`
-/

namespace A362308.P12429592332033109062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347635 (A001987 (n + 1)).toNat + A293881 n

end

end A362308.P12429592332033109062

/-! ## A362308.P12872400395128323917

`A185285(n)-A185245(A255543(n+1))`
-/

namespace A362308.P12872400395128323917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185285 n - A185245 (A255543 (n + 1)).toNat

end

end A362308.P12872400395128323917

/-!
# A362309: Expansion of e.g.f. exp(x - x^3/3).

The programs for A362309, the canonical program `A362309.P15362503408340145356` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362309 has offset 0).

The definition of A362309 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362309.P15362503408340145356

`a(n-1)-2*C(n-1, 2)*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362309

/-- `a(n-1)-2*C(n-1, 2)*a(n-3)` -/
def P15362503408340145356.Spec : Prop :=
  ∀ n, P15362503408340145356.a n = A362309 n

theorem P15362503408340145356.correct : P15362503408340145356.Spec := by
  intro n
  simp only [A362309]

end A362309

/-! ## A362309.P6932477701125598389

`a(n-1)-(n-2)*(n-1)*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A362309.P6932477701125598389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (n - 1) - ((n : ℤ) - 2) * ((n : ℤ) - 1) * a (n - 3)

end

end A362309.P6932477701125598389

namespace A362309

/-- `a(n-1)-(n-2)*(n-1)*a(n-3)` -/
def P6932477701125598389.Spec : Prop :=
  ∀ n, P6932477701125598389.a n = A362309 n

end A362309

/-! ## A362309.P8790173605990830414

`A362302(∑[n+3])`
-/

namespace A362309.P8790173605990830414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362302 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A362309.P8790173605990830414

namespace A362309

/-- `A362302(∑[n+3])` -/
def P8790173605990830414.Spec : Prop :=
  ∀ n, P8790173605990830414.a n = A362309 n

end A362309

/-!
# A362312: Sierpinski triangle read by rows and filled in the greedy way such that each row, each diagonal and each antidiagonal contains distinct nonnegative values.

The programs for A362312, there is no canonical definition to state claims against.
-/

/-! ## A362312.P3047786285682235837

`and(A100929(A312079(n)), A116619(n+1))`
-/

namespace A362312.P3047786285682235837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A100929 (A312079 n).toNat) (A116619 (n + 1))

end

end A362312.P3047786285682235837

/-!
# A362314: a(n) = n! * Sum_{k=0..floor(n/4)} (n/4)^k /(k! * (n-4*k)!).

The programs for A362314, there is no canonical definition to state claims against.
-/

/-! ## A362314.P2181703461625748903

`A002265(A362321(n))+1`
-/

namespace A362314.P2181703461625748903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A362321 n).toNat + 1

end

end A362314.P2181703461625748903

/-! ## A362314.P6242785494960809130

`A351565(A362321(n)+1)`
-/

namespace A362314.P6242785494960809130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351565 (A362321 n + 1).toNat

end

end A362314.P6242785494960809130

/-! ## A362314.P18055983103505931142

`A000265(A362321(n)+3)`
-/

namespace A362314.P18055983103505931142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A362321 n + 3).toNat

end

end A362314.P18055983103505931142

/-! ## A362314.P5169815902658995816

`A302044(A362321(n)+3)`
-/

namespace A362314.P5169815902658995816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302044 (A362321 n + 3).toNat

end

end A362314.P5169815902658995816

/-!
# A362315: a(n) = n! * Sum_{k=0..floor(n/4)} (-n/4)^k /(k! * (n-4*k)!).

The programs for A362315, the canonical program `A362315.P18388786569880439596` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362315 has offset 0).

The definition of A362315 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362315.P18388786569880439596

`n!*∑{#}[floor(n/4), (-n/4)^#/(#!*(n-4*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362315

/-- `n!*∑{#}[floor(n/4), (-n/4)^#/(#!*(n-4*#)!)]` -/
def P18388786569880439596.Spec : Prop :=
  ∀ n, P18388786569880439596.a n = (A362315 n : ℚ)

end A362315

/-! ## A362315.P12415500603589879903

`A022958(A362314(n))`
-/

namespace A362315.P12415500603589879903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022958 (A362314 n).toNat

end

end A362315.P12415500603589879903

namespace A362315

/-- `A022958(A362314(n))` -/
def P12415500603589879903.Spec : Prop :=
  ∀ n, P12415500603589879903.a n = A362315 n

end A362315

/-! ## A362315.P11071351054693971956

`1-A002265(A362321(n))`
-/

namespace A362315.P11071351054693971956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A002265 (A362321 n).toNat

end

end A362315.P11071351054693971956

namespace A362315

/-- `1-A002265(A362321(n))` -/
def P11071351054693971956.Spec : Prop :=
  ∀ n, P11071351054693971956.a n = A362315 n

end A362315

/-! ## A362315.P2487355939603421004

`A024000(A362314(n)-1)`
-/

namespace A362315.P2487355939603421004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (A362314 n - 1).toNat

end

end A362315.P2487355939603421004

namespace A362315

/-- `A024000(A362314(n)-1)` -/
def P2487355939603421004.Spec : Prop :=
  ∀ n, P2487355939603421004.a n = A362315 n

end A362315

/-!
# A362316: Expansion of e.g.f (exp(x)-1)*(exp(2*x)-1).

The programs for A362316, the canonical program `A362316.P6306542640608271837` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362316 has offset 0).

The definition of A362316 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362316.P6306542640608271837

`ogf((4x^2-6x^3)/(1-6x+11x^2-6x^3))`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362316

/-- `ogf((4x^2-6x^3)/(1-6x+11x^2-6x^3))` -/
def P6306542640608271837.Spec : Prop :=
  ∀ n, P6306542640608271837.a n = A362316 n

theorem P6306542640608271837.correct : P6306542640608271837.Spec := by
  intro n
  simp only [A362316]

end A362316

/-! ## A362316.P6035728552831684486

`3^n-or(1, 2^n)`
-/

namespace A362316.P6035728552831684486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - (Nat.lor 1 (2 ^ n) : ℤ)

end

end A362316.P6035728552831684486

namespace A362316

/-- `3^n-or(1, 2^n)` -/
def P6035728552831684486.Spec : Prop :=
  ∀ n, P6035728552831684486.a n = A362316 n

end A362316

/-! ## A362316.P294522880856104276

`and(3^n-2^n, -2)`
-/

namespace A362316.P294522880856104276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((3 ^ n : ℤ) - (2 ^ n : ℤ)) (-2)

end

end A362316.P294522880856104276

namespace A362316

/-- `and(3^n-2^n, -2)` -/
def P294522880856104276.Spec : Prop :=
  ∀ n, P294522880856104276.a n = A362316 n

end A362316

/-! ## A362316.P17183499260976663289

`∑[ogf((4x^2-6x^3)/(1-5x+6x^2))]`
-/

namespace A362316.P17183499260976663289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 4, -6] [1, -5, 6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A362316.P17183499260976663289

namespace A362316

/-- `∑[ogf((4x^2-6x^3)/(1-5x+6x^2))]` -/
def P17183499260976663289.Spec : Prop :=
  ∀ n, P17183499260976663289.a n = A362316 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17183499260976663289.correct : P17183499260976663289.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A362316, Nat.add_sub_cancel, A362316.P17183499260976663289.f1, A362316.P17183499260976663289.a, A362316.P6306542640608271837.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 4, -6] [1, -6, 11, -6] [1] [1, -6, 11, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 4, -6] [1, -5, 6] [1] [1, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A362316

/-! ## A362316.P7917851376239929857

`abs(3^n-2^n-ceil(abs(sin(n))))`
-/

namespace A362316.P7917851376239929857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((3 ^ n : ℤ) - (2 ^ n : ℤ) - ⌈|Real.sin (n : ℝ)|⌉)|

end

end A362316.P7917851376239929857

namespace A362316

/-- `abs(3^n-2^n-ceil(abs(sin(n))))` -/
def P7917851376239929857.Spec : Prop :=
  ∀ n, P7917851376239929857.a n = A362316 n

end A362316

/-! ## A362316.P590852032297928146

`A103453(n)-2^n`
-/

namespace A362316.P590852032297928146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103453 n - (2 ^ n : ℤ)

end

end A362316.P590852032297928146

namespace A362316

/-- `A103453(n)-2^n` -/
def P590852032297928146.Spec : Prop :=
  ∀ n, P590852032297928146.a n = A362316 n

/-- Found by the tactic `common_recurrence`. -/
theorem P590852032297928146.correct : P590852032297928146.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A362316, Nat.add_sub_cancel, A362316.P590852032297928146.a, A362316.P6306542640608271837.a, A103453, A103453.P259737519639379403.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 4, -6] [1, -6, 11, -6] [1] [1, -6, 11, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A362316

/-! ## A362316.P11916493574072587465

`3^n-A083318(n)`
-/

namespace A362316.P11916493574072587465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - A083318 n

end

end A362316.P11916493574072587465

namespace A362316

/-- `3^n-A083318(n)` -/
def P11916493574072587465.Spec : Prop :=
  ∀ n, P11916493574072587465.a n = A362316 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11916493574072587465.correct : P11916493574072587465.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A362316, Nat.add_sub_cancel, A362316.P11916493574072587465.a, A362316.P6306542640608271837.a, A083318, A083318.P12261063635234226654.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 4, -6] [1, -6, 11, -6] [1] [1, -6, 11, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -2] [1, -3, 2] [1, -3] [1, -6, 11, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A362316

/-! ## A362316.P8325657130460071598

`3^n-A127904(n+1)`
-/

namespace A362316.P8325657130460071598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - A127904 (n + 1)

end

end A362316.P8325657130460071598

namespace A362316

/-- `3^n-A127904(n+1)` -/
def P8325657130460071598.Spec : Prop :=
  ∀ n, P8325657130460071598.a n = A362316 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8325657130460071598.correct : P8325657130460071598.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362316] [A362316.P8325657130460071598.a, A362316.P6306542640608271837.a] [A127904, A127904.P13798271488026204075.a]

end A362316

/-! ## A362316.P2255050180671595501

`A057428(n)+A001047(n)`
-/

namespace A362316.P2255050180671595501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + A001047 n

end

end A362316.P2255050180671595501

namespace A362316

/-- `A057428(n)+A001047(n)` -/
def P2255050180671595501.Spec : Prop :=
  ∀ n, P2255050180671595501.a n = A362316 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2255050180671595501.correct : P2255050180671595501.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A362316, Nat.add_sub_cancel, A362316.P2255050180671595501.a, A362316.P6306542640608271837.a, A001047, A001047.P13659031121335709313.a, A057428, A057428.P8574537373872850588.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 4, -6] [1, -6, 11, -6] [1] [1, -6, 11, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1] [1, -1] [1, -5, 6] [1, -6, 11, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A362316

/-! ## A362316.P15212761589082505859

`A001047(n)-A057427(n)`
-/

namespace A362316.P15212761589082505859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 n - A057427 n

end

end A362316.P15212761589082505859

namespace A362316

/-- `A001047(n)-A057427(n)` -/
def P15212761589082505859.Spec : Prop :=
  ∀ n, P15212761589082505859.a n = A362316 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15212761589082505859.correct : P15212761589082505859.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A362316, Nat.add_sub_cancel, A362316.P15212761589082505859.a, A362316.P6306542640608271837.a, A001047, A001047.P13659031121335709313.a, A057427, A057427.P17645173493419391152.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 4, -6] [1, -6, 11, -6] [1] [1, -6, 11, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1] [1, -1] [1, -5, 6] [1, -6, 11, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A362316

/-! ## A362316.P16341058064222828473

`A083323(n)-A040000(n)`
-/

namespace A362316.P16341058064222828473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083323 n - A040000 n

end

end A362316.P16341058064222828473

namespace A362316

/-- `A083323(n)-A040000(n)` -/
def P16341058064222828473.Spec : Prop :=
  ∀ n, P16341058064222828473.a n = A362316 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16341058064222828473.correct : P16341058064222828473.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A362316, Nat.add_sub_cancel, A362316.P16341058064222828473.a, A362316.P6306542640608271837.a, A040000, A040000.P13981935369101830614.a, A083323, A083323.P7131212959900331336.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 4, -6] [1, -6, 11, -6] [1] [1, -6, 11, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1] [1, -1] [1, -5, 6] [1, -6, 11, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A362316

/-! ## A362316.P16980945917908566562

`A024024(n)-A132045(n)`
-/

namespace A362316.P16980945917908566562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024024 n - A132045 n

end

end A362316.P16980945917908566562

namespace A362316

/-- `A024024(n)-A132045(n)` -/
def P16980945917908566562.Spec : Prop :=
  ∀ n, P16980945917908566562.a n = A362316 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16980945917908566562.correct : P16980945917908566562.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A362316, Nat.add_sub_cancel, A362316.P16980945917908566562.a, A362316.P6306542640608271837.a, A024024, A024024.P10852439479803095698.a, A132045, A132045.P7577447969113283511.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 4, -6] [1, -6, 11, -6] [1, -4, 5, -2] [1, -10, 40, -82, 91, -52, 12] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A362316

/-! ## A362316.P2541839239318606318

`A081673(n)-A081669(n)`
-/

namespace A362316.P2541839239318606318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081673 n - A081669 n

end

end A362316.P2541839239318606318

namespace A362316

/-- `A081673(n)-A081669(n)` -/
def P2541839239318606318.Spec : Prop :=
  ∀ n, P2541839239318606318.a n = A362316 n

end A362316

/-! ## A362316.P3878102335286036547

`A034472(n)-A133140(n)`
-/

namespace A362316.P3878102335286036547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034472 n - A133140 n

end

end A362316.P3878102335286036547

namespace A362316

/-- `A034472(n)-A133140(n)` -/
def P3878102335286036547.Spec : Prop :=
  ∀ n, P3878102335286036547.a n = A362316 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3878102335286036547.correct : P3878102335286036547.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362316] [A362316.P3878102335286036547.a, A362316.P6306542640608271837.a] [A034472, A034472.P6935477064191477456.a, A133140, A133140.P6737886990711371856.a]

end A362316

/-! ## A362316.P5425275321798654477

`A083313(n)-A094373(n)`
-/

namespace A362316.P5425275321798654477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083313 n - A094373 n

end

end A362316.P5425275321798654477

namespace A362316

/-- `A083313(n)-A094373(n)` -/
def P5425275321798654477.Spec : Prop :=
  ∀ n, P5425275321798654477.a n = A362316 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5425275321798654477.correct : P5425275321798654477.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A362316, Nat.add_sub_cancel, A362316.P5425275321798654477.a, A362316.P6306542640608271837.a, A083313, A083313.P17753142552359292385.a, A094373, A094373.P16878444854315470639.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 4, -6] [1, -6, 11, -6] [1] [1, -6, 11, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, -1] [1, -3, 2] [1, -3] [1, -6, 11, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, 3] [1, -5, 6] [1, -1] [1, -6, 11, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A362316

/-! ## A362316.P1137540865824302808

`A024023(n)-A155559(n)`
-/

namespace A362316.P1137540865824302808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024023 n - A155559 n

end

end A362316.P1137540865824302808

namespace A362316

/-- `A024023(n)-A155559(n)` -/
def P1137540865824302808.Spec : Prop :=
  ∀ n, P1137540865824302808.a n = A362316 n

end A362316

/-! ## A362316.P5664856052853505252

`A084171(n)-A100702(n)`
-/

namespace A362316.P5664856052853505252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084171 n - A100702 n

end

end A362316.P5664856052853505252

namespace A362316

/-- `A084171(n)-A100702(n)` -/
def P5664856052853505252.Spec : Prop :=
  ∀ n, P5664856052853505252.a n = A362316 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5664856052853505252.correct : P5664856052853505252.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362316] [A362316.P5664856052853505252.a, A362316.P6306542640608271837.a] [A084171, A084171.P6228664004075729660.a, A100702, A100702.P932307620097519804.a]

end A362316

/-! ## A362316.P14014103678777616141

`A123109(n)-A094374(n)`
-/

namespace A362316.P14014103678777616141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123109 n - A094374 n

end

end A362316.P14014103678777616141

namespace A362316

/-- `A123109(n)-A094374(n)` -/
def P14014103678777616141.Spec : Prop :=
  ∀ n, P14014103678777616141.a n = A362316 n

end A362316

/-! ## A362316.P12040798334921147184

`A093833(n)-A135231(n)`
-/

namespace A362316.P12040798334921147184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093833 n - A135231 n

end

end A362316.P12040798334921147184

namespace A362316

/-- `A093833(n)-A135231(n)` -/
def P12040798334921147184.Spec : Prop :=
  ∀ n, P12040798334921147184.a n = A362316 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12040798334921147184.correct : P12040798334921147184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362316] [A362316.P12040798334921147184.a, A362316.P6306542640608271837.a] [A093833, A093833.P10897547034452739328.a, A135231, A135231.P6562093207475340991.f1, A135231.P6562093207475340991.a]

end A362316

/-! ## A362316.P749885230316589605

`A259821(n)-A062709(n)`
-/

namespace A362316.P749885230316589605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259821 n - A062709 n

end

end A362316.P749885230316589605

namespace A362316

/-- `A259821(n)-A062709(n)` -/
def P749885230316589605.Spec : Prop :=
  ∀ n, P749885230316589605.a n = A362316 n

end A362316

/-!
# A362317: a(n) = n! * Sum_{k=0..floor(n/4)} (n/24)^k /(k! * (n-4*k)!).

The programs for A362317, the canonical program `A362317.P1719534948393761308` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362317 has offset 0).

The definition of A362317 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362317.P1719534948393761308

`n!*∑{#}[floor(n/4), (n/24)^#/(#!*(n-4*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362317

/-- `n!*∑{#}[floor(n/4), (n/24)^#/(#!*(n-4*#)!)]` -/
def P1719534948393761308.Spec : Prop :=
  ∀ n, P1719534948393761308.a n = (A362317 n : ℚ)

end A362317

/-!
# A362318: Number of odd semiprimes between 2^(n-1) and 2^n.

The programs for A362318, there is no canonical definition to state claims against.
-/

/-! ## A362318.P17648532915310929277

`Δ[A362042(abs(1-n))]`
-/

namespace A362318.P17648532915310929277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362042 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A362318.P17648532915310929277

/-! ## A362318.P6521323061883034404

`Δ[A144740(Δ[floor(2^(n-1))])]`
-/

namespace A362318.P6521323061883034404
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144740 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A362318.P6521323061883034404

/-! ## A362318.P9974721698600591718

`A321402(n)-∑{p}[A007916(n+1), C(#, 2)%3]`
-/

namespace A362318.P9974721698600591718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007916 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321402 n - ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.choose p 2 % 3 : ℕ) : ℤ)

end

end A362318.P9974721698600591718

/-! ## A362318.P13968479620178254224

`A162200(or(1, A004111(n)))`
-/

namespace A362318.P13968479620178254224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162200 (Int.lor 1 (A004111 n)).toNat

end

end A362318.P13968479620178254224

/-! ## A362318.P2790025761521992028

`A059966(n+1)-A195109(A000045(n+1))`
-/

namespace A362318.P2790025761521992028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059966 (n + 1) - A195109 (A000045 (n + 1)).toNat

end

end A362318.P2790025761521992028

/-!
# A362319: a(n) = n! * Sum_{k=0..floor(n/5)} (n/5)^k / (k! * (n-5*k)!).

The programs for A362319, there is no canonical definition to state claims against.
-/

/-! ## A362319.P4975999997993953562

`2-A362320(A306593(n))`
-/

namespace A362319.P4975999997993953562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A362320 (A306593 n).toNat

end

end A362319.P4975999997993953562

/-! ## A362319.P234955743004409252

`2-A362320(A023052(n+1))`
-/

namespace A362319.P234955743004409252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A362320 (A023052 (n + 1)).toNat

end

end A362319.P234955743004409252

/-! ## A362319.P13147113343717671320

`2-A362320(A050783(n+1))`
-/

namespace A362319.P13147113343717671320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A362320 (A050783 (n + 1)).toNat

end

end A362319.P13147113343717671320

/-! ## A362319.P5556422957489294995

`2-A362320(A135385(n+1))`
-/

namespace A362319.P5556422957489294995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A362320 (A135385 (n + 1)).toNat

end

end A362319.P5556422957489294995

/-! ## A362319.P7204338220281611249

`2-A362320(A193409(n+1))`
-/

namespace A362319.P7204338220281611249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A362320 (A193409 (n + 1)).toNat

end

end A362319.P7204338220281611249

/-!
# A362320: a(n) = n! * Sum_{k=0..floor(n/5)} (-n/5)^k / (k! * (n-5*k)!).

The programs for A362320, there is no canonical definition to state claims against.
-/

/-! ## A362320.P1462383272709711405

`2-A000027(A362319(n))`
-/

namespace A362320.P1462383272709711405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A000027 (A362319 n).toNat

end

end A362320.P1462383272709711405

/-! ## A362320.P14089959170996429413

`2-A362319(A039723(n))`
-/

namespace A362320.P14089959170996429413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A362319 (A039723 n).toNat

end

end A362320.P14089959170996429413

/-! ## A362320.P3927456181121899907

`2-A362319(A023052(n+1))`
-/

namespace A362320.P3927456181121899907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A362319 (A023052 (n + 1)).toNat

end

end A362320.P3927456181121899907

/-! ## A362320.P6758885822062895698

`2-A362319(A029966(n+1))`
-/

namespace A362320.P6758885822062895698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A362319 (A029966 (n + 1)).toNat

end

end A362320.P6758885822062895698

/-! ## A362320.P16977174630770721078

`2-A362319(A050783(n+1))`
-/

namespace A362320.P16977174630770721078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A362319 (A050783 (n + 1)).toNat

end

end A362320.P16977174630770721078

/-!
# A362321: a(n) = n! * Sum_{k=0..floor(n/4)} n^k /(k! * (n-4*k)!).

The programs for A362321, the canonical program `A362321.P8486845260187828352` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362321 has offset 0).

The definition of A362321 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362321.P8486845260187828352

`n!*∑{#}[floor(n/4), n^#/(#!*(n-4*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362321

/-- `n!*∑{#}[floor(n/4), n^#/(#!*(n-4*#)!)]` -/
def P8486845260187828352.Spec : Prop :=
  ∀ n, P8486845260187828352.a n = (A362321 n : ℚ)

end A362321

/-! ## A362321.P10238303434207419503

`A004442(n*24*C(n, 4))`
-/

namespace A362321.P10238303434207419503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (n * (24 * Nat.choose n 4))

end

end A362321.P10238303434207419503

namespace A362321

/-- `A004442(n*24*C(n, 4))` -/
def P10238303434207419503.Spec : Prop :=
  ∀ n, P10238303434207419503.a n = A362321 n

end A362321

/-! ## A362321.P9350171282718129728

`A110560(n*24*C(n, 4))`
-/

namespace A362321.P9350171282718129728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110560 (n * (24 * Nat.choose n 4))

end

end A362321.P9350171282718129728

namespace A362321

/-- `A110560(n*24*C(n, 4))` -/
def P9350171282718129728.Spec : Prop :=
  ∀ n, P9350171282718129728.a n = A362321 n

end A362321

/-! ## A362321.P11024127152439795561

`A117571(n*24*C(n, 4))`
-/

namespace A362321.P11024127152439795561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117571 (n * (24 * Nat.choose n 4))

end

end A362321.P11024127152439795561

namespace A362321

/-- `A117571(n*24*C(n, 4))` -/
def P11024127152439795561.Spec : Prop :=
  ∀ n, P11024127152439795561.a n = A362321 n

end A362321

/-!
# A362322: a(n) = n! * Sum_{k=0..floor(n/4)} (-n)^k / (k! * (n-4*k)!).

The programs for A362322, the canonical program `A362322.P1237585012537622020` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362322 has offset 0).

The definition of A362322 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362322.P1237585012537622020

`n!*∑{#}[floor(n/4), (-n)^#/(#!*(n-4*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362322

/-- `n!*∑{#}[floor(n/4), (-n)^#/(#!*(n-4*#)!)]` -/
def P1237585012537622020.Spec : Prop :=
  ∀ n, P1237585012537622020.a n = (A362322 n : ℚ)

end A362322

/-! ## A362322.P12048778389570339613

`A024000(n*24*C(n, 4))`
-/

namespace A362322.P12048778389570339613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (n * (24 * Nat.choose n 4))

end

end A362322.P12048778389570339613

namespace A362322

/-- `A024000(n*24*C(n, 4))` -/
def P12048778389570339613.Spec : Prop :=
  ∀ n, P12048778389570339613.a n = A362322 n

end A362322

/-! ## A362322.P1827930545555355225

`2-A004442(n*24*C(n, 4))`
-/

namespace A362322.P1827930545555355225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A004442 (n * (24 * Nat.choose n 4))

end

end A362322.P1827930545555355225

namespace A362322

/-- `2-A004442(n*24*C(n, 4))` -/
def P1827930545555355225.Spec : Prop :=
  ∀ n, P1827930545555355225.a n = A362322 n

end A362322

/-! ## A362322.P14751922619824255480

`2-A110560(n*24*C(n, 4))`
-/

namespace A362322.P14751922619824255480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A110560 (n * (24 * Nat.choose n 4))

end

end A362322.P14751922619824255480

namespace A362322

/-- `2-A110560(n*24*C(n, 4))` -/
def P14751922619824255480.Spec : Prop :=
  ∀ n, P14751922619824255480.a n = A362322 n

end A362322

/-!
# A362323: a(n) = n! * Sum_{k=0..floor(n/5)} n^k / (k! * (n-5*k)!).

The programs for A362323, the canonical program `A362323.P11924666280626994098` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362323 has offset 0).

The definition of A362323 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362323.P11924666280626994098

`n!*∑{#}[floor(n/5), n^#/(#!*(n-5*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362323

/-- `n!*∑{#}[floor(n/5), n^#/(#!*(n-5*#)!)]` -/
def P11924666280626994098.Spec : Prop :=
  ∀ n, P11924666280626994098.a n = (A362323 n : ℚ)

end A362323

/-! ## A362323.P6139915529448717392

`A040000(A107667(n))-A362324(n)`
-/

namespace A362323.P6139915529448717392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 (A107667 n).toNat - A362324 n

end

end A362323.P6139915529448717392

namespace A362323

/-- `A040000(A107667(n))-A362324(n)` -/
def P6139915529448717392.Spec : Prop :=
  ∀ n, P6139915529448717392.a n = A362323 n

end A362323

/-! ## A362323.P1651315752813027583

`A362367(A001470(n))-A362324(n)`
-/

namespace A362323.P1651315752813027583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362367 (A001470 n).toNat - A362324 n

end

end A362323.P1651315752813027583

namespace A362323

/-- `A362367(A001470(n))-A362324(n)` -/
def P1651315752813027583.Spec : Prop :=
  ∀ n, P1651315752813027583.a n = A362323 n

end A362323

/-! ## A362323.P8177046955674981362

`A040000(A000958(n+1))-A362324(n)`
-/

namespace A362323.P8177046955674981362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 (A000958 (n + 1)).toNat - A362324 n

end

end A362323.P8177046955674981362

namespace A362323

/-- `A040000(A000958(n+1))-A362324(n)` -/
def P8177046955674981362.Spec : Prop :=
  ∀ n, P8177046955674981362.a n = A362323 n

end A362323

/-! ## A362323.P4523266144113216170

`A125747(A125738(n+1))-A362324(n)`
-/

namespace A362323.P4523266144113216170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125747 (A125738 (n + 1)).toNat - A362324 n

end

end A362323.P4523266144113216170

namespace A362323

/-- `A125747(A125738(n+1))-A362324(n)` -/
def P4523266144113216170.Spec : Prop :=
  ∀ n, P4523266144113216170.a n = A362323 n

end A362323

/-!
# A362324: a(n) = n! * Sum_{k=0..floor(n/5)} (-n)^k / (k! * (n-5*k)!).

The programs for A362324, the canonical program `A362324.P10477283613962475746` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362324 has offset 0).

The definition of A362324 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362324.P10477283613962475746

`n!*∑{#}[floor(n/5), (-n)^#/(#!*(n-5*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362324

/-- `n!*∑{#}[floor(n/5), (-n)^#/(#!*(n-5*#)!)]` -/
def P10477283613962475746.Spec : Prop :=
  ∀ n, P10477283613962475746.a n = (A362324 n : ℚ)

end A362324

/-! ## A362324.P9706548375295876977

`2-A000027(A362323(n))`
-/

namespace A362324.P9706548375295876977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A000027 (A362323 n).toNat

end

end A362324.P9706548375295876977

namespace A362324

/-- `2-A000027(A362323(n))` -/
def P9706548375295876977.Spec : Prop :=
  ∀ n, P9706548375295876977.a n = A362324 n

end A362324

/-! ## A362324.P9090809422057690134

`2-A362323(A061479(n))`
-/

namespace A362324.P9090809422057690134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A362323 (A061479 n).toNat

end

end A362324.P9090809422057690134

namespace A362324

/-- `2-A362323(A061479(n))` -/
def P9090809422057690134.Spec : Prop :=
  ∀ n, P9090809422057690134.a n = A362324 n

end A362324

/-! ## A362324.P14919536768113617422

`2-A362323(A023052(n+1))`
-/

namespace A362324.P14919536768113617422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A362323 (A023052 (n + 1)).toNat

end

end A362324.P14919536768113617422

namespace A362324

/-- `2-A362323(A023052(n+1))` -/
def P14919536768113617422.Spec : Prop :=
  ∀ n, P14919536768113617422.a n = A362324 n

end A362324

/-! ## A362324.P12202038493069289575

`2-A362323(A050783(n+1))`
-/

namespace A362324.P12202038493069289575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A362323 (A050783 (n + 1)).toNat

end

end A362324.P12202038493069289575

namespace A362324

/-- `2-A362323(A050783(n+1))` -/
def P12202038493069289575.Spec : Prop :=
  ∀ n, P12202038493069289575.a n = A362324 n

end A362324

/-!
# A362325: Table read by antidiagonals: T(n,k) = number of numbers <= n that can be fully factored using the first k prime numbers.

The programs for A362325, there is no canonical definition to state claims against.
-/

/-! ## A362325.P5933780965192225715

`A008619(A329501(n+2)%A333220(2*(n+2)))`
-/

namespace A362325.P5933780965192225715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (Int.tmod (A329501 (n + 2)) (A333220 (2 * (n + 2)))).toNat

end

end A362325.P5933780965192225715

/-! ## A362325.P10145489646536614304

`A390256(A035607(n+1))`
-/

namespace A362325.P10145489646536614304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390256 (A035607 (n + 1)).toNat

end

end A362325.P10145489646536614304

/-! ## A362325.P4561995965263403599

`A238418(A248433(n+1))`
-/

namespace A362325.P4561995965263403599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238418 (A248433 (n + 1)).toNat

end

end A362325.P4561995965263403599

/-! ## A362325.P16963438045683212096

`A358371(A235798(n+1))`
-/

namespace A362325.P16963438045683212096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358371 (A235798 (n + 1)).toNat

end

end A362325.P16963438045683212096

/-!
# A362326: Pairs (i, j) of nonnegative integers whose ternary expansions have no common digit 1 sorted first by i + j then by i.

The programs for A362326, there is no canonical definition to state claims against.
-/

/-! ## A362326.P11216563523197722282

`A352909(n+1)%A010704(A326080(n))`
-/

namespace A362326.P11216563523197722282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A352909 (n + 1)) (A010704 (A326080 n).toNat)

end

end A362326.P11216563523197722282

/-!
# A362327: The i-values of pairs (i, j) listed in A362326.

The programs for A362327, there is no canonical definition to state claims against.
-/

/-! ## A362327.P6369584948913556749

`A002262(lt[0, A153490(1+n)])`
-/

namespace A362327.P6369584948913556749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153490 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A362327.P6369584948913556749

/-! ## A362327.P10326954698300591658

`A362326(Δ[n²])`
-/

namespace A362327.P10326954698300591658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362326 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A362327.P10326954698300591658

/-!
# A362328: The j-values of pairs (i, j) listed in A362326.

The programs for A362328, there is no canonical definition to state claims against.
-/

/-! ## A362328.P5136541611393403512

`A025581(lt[0, A153490(n+1)])`
-/

namespace A362328.P5136541611393403512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153490 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A362328.P5136541611393403512

/-! ## A362328.P10941358514208132227

`A362326(2*(n+1))`
-/

namespace A362328.P10941358514208132227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362326 (2 * (n + 1))

end

end A362328.P10941358514208132227

/-!
# A362330: The i-values of pairs (i, j) listed in A362329.

The programs for A362330, the canonical program `A362330.P5349946893343051785` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362330 has offset 1).

The definition of A362330 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3577 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A362330.P5349946893343051785

`A002260(lt[A211312(n), 1])`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A362330

/-- `A002260(lt[A211312(n), 1])` -/
def P5349946893343051785.Spec : Prop :=
  ∀ n, P5349946893343051785.a n = A362330 (n + 1)

theorem P5349946893343051785.correct : P5349946893343051785.Spec := by
  intro n
  simp only [A362330, Nat.add_sub_cancel]

end A362330

/-! ## A362330.P4481595145038476662

`A362329(Δ[n²])`
-/

namespace A362330.P4481595145038476662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362329 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A362330.P4481595145038476662

namespace A362330

/-- `A362329(Δ[n²])` -/
def P4481595145038476662.Spec : Prop :=
  ∀ n, P4481595145038476662.a n = A362330 (n + 1)

end A362330

/-!
# A362331: The j-values of pairs (i, j) listed in A362329.

The programs for A362331, there is no canonical definition to state claims against.
-/

/-! ## A362331.P14609479215286939011

`A362329(2*(n+1))`
-/

namespace A362331.P14609479215286939011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362329 (2 * (n + 1))

end

end A362331.P14609479215286939011

/-! ## A362331.P274320314116588523

`A025581(eq[0, A153490(n+1)])`
-/

namespace A362331.P274320314116588523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153490 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A362331.P274320314116588523

/-!
# A362332: For n > 1, if n appears in the sequence then a(n) = lastindex(n), where lastindex(n) is the index of the last appearance of n. Otherwise a(n+1) = a(n)/(n+1) if (n+1)|a(n), otherwise a(n)*(n+1), a(1) = 1 and a(2) = 1*2.

The programs for A362332, there is no canonical definition to state claims against.
-/

/-! ## A362332.P4067449693919573120

`((n+1)*a(n-1))%A019276(3*n+1)` with `a(0)=1`
-/

namespace A362332.P4067449693919573120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod ((n + 1 : ℤ) * a (n - 1)) (A019276 (3 * n + 1))

end

end A362332.P4067449693919573120

/-! ## A362332.P17152533073867385141

`A000142(n+1)%A027891(A118960(n+3))`
-/

namespace A362332.P17152533073867385141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000142 (n + 1)) (A027891 (A118960 (n + 3)).toNat)

end

end A362332.P17152533073867385141

/-! ## A362332.P13112142150816468910

`A248779(∑[n+2]+4)/A318360(A248765(n+1)^4)`
-/

namespace A362332.P13112142150816468910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248779 (∑ j ∈ Finset.range (n + 1), f1 j + 4) : ℚ) / (A318360 (A248765 (n + 1) ^ 4).toNat : ℚ)

end

end A362332.P13112142150816468910

/-!
# A362333: Least nonnegative integer k such that (gpf(n)!)^k is divisible by n, where gpf(n) is the greatest prime factor of n.

The programs for A362333, there is no canonical definition to state claims against.
-/

/-! ## A362333.P7454240964582576538

`A071178(A385216(1+n))`
-/

namespace A362333.P7454240964582576538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071178 (A385216 (1 + n)).toNat

end

end A362333.P7454240964582576538

/-! ## A362333.P9092542265217499256

`gcd(A062845(A022559(n+2)), A088388(n+1))`
-/

namespace A362333.P9092542265217499256
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A062845 (A022559 (n + 2)).toNat) (A088388 (n + 1))

end

end A362333.P9092542265217499256

/-! ## A362333.P18102152906906321225

`A341644(A225004(n+1))`
-/

namespace A362333.P18102152906906321225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341644 (A225004 (n + 1)).toNat

end

end A362333.P18102152906906321225

/-! ## A362333.P12892063280394947523

`A052409(A225004(n+1)/(n+1))`
-/

namespace A362333.P12892063280394947523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052409 (SequenceMachineLib.roundAway ((A225004 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat

end

end A362333.P12892063280394947523

/-! ## A362333.P11189188078438419322

`A067029(A225004(n+1)/(n+1))`
-/

namespace A362333.P11189188078438419322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (SequenceMachineLib.roundAway ((A225004 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat

end

end A362333.P11189188078438419322

/-! ## A362333.P715461125519261931

`A088388(n+1)%A166597(A246318(n+2))`
-/

namespace A362333.P715461125519261931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088388 (n + 1)) (A166597 (A246318 (n + 2)).toNat)

end

end A362333.P715461125519261931

/-!
# A362334: a(n) = A000010(n) + A000010(n+2), where A000010 is the Euler phi-function.

The programs for A362334, the canonical program `A362334.P13106116435762041529` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362334 has offset 1).

The definition of A362334 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000010(n+1)+A000010(n+3)` (program `A362334.P13106116435762041529`, by `A362334.P13106116435762041529.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A362334.P13106116435762041529

`A000010(n+1)+A000010(n+3)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A362334

/-- `A000010(n+1)+A000010(n+3)` -/
def P13106116435762041529.Spec : Prop :=
  ∀ n, P13106116435762041529.a n = A362334 (n + 1)

theorem P13106116435762041529.correct : P13106116435762041529.Spec := by
  intro n
  simp only [A362334, Nat.add_sub_cancel]

end A362334

/-! ## A362334.P18313725277600771111

`A000010(n+3)+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]`
-/

namespace A362334.P18313725277600771111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 3) : ℚ) + (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)

end

end A362334.P18313725277600771111

namespace A362334

/-- `A000010(n+3)+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]` -/
def P18313725277600771111.Spec : Prop :=
  ∀ n, P18313725277600771111.a n = (A362334 (n + 1) : ℚ)

end A362334

/-! ## A362334.P197905757126592811

`Δ[A002088(n+2)]+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]`
-/

namespace A362334.P197905757126592811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) + (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f3 n), ((p : ℤ) - 1) : ℤ) : ℚ)

end

end A362334.P197905757126592811

namespace A362334

/-- `Δ[A002088(n+2)]+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]` -/
def P197905757126592811.Spec : Prop :=
  ∀ n, P197905757126592811.a n = (A362334 (n + 1) : ℚ)

end A362334

/-! ## A362334.P9760866160744905767

`Δ[A005728(n+2)]+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]`
-/

namespace A362334.P9760866160744905767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) + (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f3 n), ((p : ℤ) - 1) : ℤ) : ℚ)

end

end A362334.P9760866160744905767

namespace A362334

/-- `Δ[A005728(n+2)]+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]` -/
def P9760866160744905767.Spec : Prop :=
  ∀ n, P9760866160744905767.a n = (A362334 (n + 1) : ℚ)

end A362334

/-! ## A362334.P453289032418197928

`A065387(n+1)-A078119(n+1)`
-/

namespace A362334.P453289032418197928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065387 (n + 1) - A078119 (n + 1)

end

end A362334.P453289032418197928

namespace A362334

/-- `A065387(n+1)-A078119(n+1)` -/
def P453289032418197928.Spec : Prop :=
  ∀ n, P453289032418197928.a n = A362334 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P453289032418197928.correct : P453289032418197928.Spec := by
  intro n
  simp only [A362334, Nat.add_sub_cancel, A362334.P453289032418197928.a, A362334.P13106116435762041529.a, A000010, A000010.P4673923239450215316.a, A065387, A065387.P11284875715279330998.a, A078119, A078119.P5996308189816255006.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A362334

/-! ## A362334.P3810804952023155727

`A092404(n+1)+A057000(n+2)`
-/

namespace A362334.P3810804952023155727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092404 (n + 1) + A057000 (n + 2)

end

end A362334.P3810804952023155727

namespace A362334

/-- `A092404(n+1)+A057000(n+2)` -/
def P3810804952023155727.Spec : Prop :=
  ∀ n, P3810804952023155727.a n = A362334 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3810804952023155727.correct : P3810804952023155727.Spec := by
  intro n
  simp only [A362334, Nat.add_sub_cancel, A362334.P3810804952023155727.a, A362334.P13106116435762041529.a, A000010, A000010.P4673923239450215316.a, A057000, A057000.P1784928744238617975.a, A092404, A092404.P2775860006979489995.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A362334

/-! ## A362334.P7612425178166376243

`sqrt(A127473(n+3))+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]`
-/

namespace A362334.P7612425178166376243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A127473 (n + 3) : ℝ) + ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) : ℝ)

end

end A362334.P7612425178166376243

namespace A362334

/-- `sqrt(A127473(n+3))+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]` -/
def P7612425178166376243.Spec : Prop :=
  ∀ n, P7612425178166376243.a n = (A362334 (n + 1) : ℝ)

end A362334

/-! ## A362334.P3566848171920131068

`A349137(2*n+5)+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]`
-/

namespace A362334.P3566848171920131068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A349137 (2 * n + 5) : ℚ) + (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)

end

end A362334.P3566848171920131068

namespace A362334

/-- `A349137(2*n+5)+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]` -/
def P3566848171920131068.Spec : Prop :=
  ∀ n, P3566848171920131068.a n = (A362334 (n + 1) : ℚ)

end A362334

/-! ## A362334.P3527959840677383778

`A109606(n+1)+A039649(n+3)`
-/

namespace A362334.P3527959840677383778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (n + 1) + A039649 (n + 3)

end

end A362334.P3527959840677383778

namespace A362334

/-- `A109606(n+1)+A039649(n+3)` -/
def P3527959840677383778.Spec : Prop :=
  ∀ n, P3527959840677383778.a n = A362334 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3527959840677383778.correct : P3527959840677383778.Spec := by
  intro n
  simp only [A362334, Nat.add_sub_cancel, A362334.P3527959840677383778.a, A362334.P13106116435762041529.a, A000010, A000010.P4673923239450215316.a, A039649, A039649.P16717312505280968063.a, A109606, A109606.P2415810041766612210.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A362334

/-! ## A362334.P7053693690424468899

`Δ[A018805(n+1)+Δ[A039649(n+1)]]`
-/

namespace A362334.P7053693690424468899
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018805 (n + 1) + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A362334.P7053693690424468899

namespace A362334

/-- `Δ[A018805(n+1)+Δ[A039649(n+1)]]` -/
def P7053693690424468899.Spec : Prop :=
  ∀ n, P7053693690424468899.a n = A362334 (n + 1)

end A362334

/-! ## A362334.P1560328375934170920

`Δ[A018805(n+1)+Δ[A109606(n+1)]]`
-/

namespace A362334.P1560328375934170920
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018805 (n + 1) + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A362334.P1560328375934170920

namespace A362334

/-- `Δ[A018805(n+1)+Δ[A109606(n+1)]]` -/
def P1560328375934170920.Spec : Prop :=
  ∀ n, P1560328375934170920.a n = A362334 (n + 1)

end A362334

/-! ## A362334.P11913818063379541905

`Δ[A049634(n)-A040000(n)]`
-/

namespace A362334.P11913818063379541905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049634 n - A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A362334.P11913818063379541905

namespace A362334

/-- `Δ[A049634(n)-A040000(n)]` -/
def P11913818063379541905.Spec : Prop :=
  ∀ n, P11913818063379541905.a n = A362334 (n + 1)

end A362334

/-! ## A362334.P11510503360981831388

`Δ[or(A049634(n), A266514(n))]`
-/

namespace A362334.P11510503360981831388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A049634 n) (A266514 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A362334.P11510503360981831388

namespace A362334

/-- `Δ[or(A049634(n), A266514(n))]` -/
def P11510503360981831388.Spec : Prop :=
  ∀ n, P11510503360981831388.a n = A362334 (n + 1)

end A362334

/-! ## A362334.P9616370425052005576

`Δ[A049698(n)]`
-/

namespace A362334.P9616370425052005576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049698 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A362334.P9616370425052005576

namespace A362334

/-- `Δ[A049698(n)]` -/
def P9616370425052005576.Spec : Prop :=
  ∀ n, P9616370425052005576.a n = A362334 (n + 1)

end A362334

/-! ## A362334.P12045640754180774290

`A049698(n+1)-A049698(n)`
-/

namespace A362334.P12045640754180774290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049698 (n + 1) - A049698 n

end

end A362334.P12045640754180774290

namespace A362334

/-- `A049698(n+1)-A049698(n)` -/
def P12045640754180774290.Spec : Prop :=
  ∀ n, P12045640754180774290.a n = A362334 (n + 1)

end A362334

/-! ## A362334.P17634921345474521472

`A225530(n+3)+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]`
-/

namespace A362334.P17634921345474521472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A225530 (n + 3) : ℚ) + (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)

end

end A362334.P17634921345474521472

namespace A362334

/-- `A225530(n+3)+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]` -/
def P17634921345474521472.Spec : Prop :=
  ∀ n, P17634921345474521472.a n = (A362334 (n + 1) : ℚ)

end A362334

/-!
# A362335: Lexicographically earliest sequence of distinct nonnegative terms wherein every digit of a(n) is the absolute difference of two adjacent digits in a(n+1).

The programs for A362335, there is no canonical definition to state claims against.
-/

/-! ## A362335.P15937143253391642953

`A104326(n+1)-A054533(A005054(n))`
-/

namespace A362335.P15937143253391642953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104326 (n + 1) - A054533 (A005054 n).toNat

end

end A362335.P15937143253391642953

/-! ## A362335.P1780733760801518946

`A231920(C(A330100(n), A072493(n+1)))`
-/

namespace A362335.P1780733760801518946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231920 (Nat.choose (A330100 n).toNat (A072493 (n + 1)).toNat)

end

end A362335.P1780733760801518946

/-!
# A362336: a(n) = n! * Sum_{k=0..floor(n/5)} (n/120)^k /(k! * (n-5*k)!).

The programs for A362336, the canonical program `A362336.P9924266507600865430` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362336 has offset 0).

The definition of A362336 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362336.P9924266507600865430

`n!*∑{#}[floor(n/5), (n/120)^#/(#!*(n-5*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362336

/-- `n!*∑{#}[floor(n/5), (n/120)^#/(#!*(n-5*#)!)]` -/
def P9924266507600865430.Spec : Prop :=
  ∀ n, P9924266507600865430.a n = (A362336 n : ℚ)

end A362336

/-! ## A362336.P6934257811649995623

`A335472(∑{e}[n!+1, #])+n*C(n, 5)+1`
-/

namespace A362336.P6934257811649995623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335472 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) + (n * Nat.choose n 5 : ℤ) + 1

end

end A362336.P6934257811649995623

namespace A362336

/-- `A335472(∑{e}[n!+1, #])+n*C(n, 5)+1` -/
def P6934257811649995623.Spec : Prop :=
  ∀ n, P6934257811649995623.a n = A362336 n

end A362336

/-! ## A362336.P12636240700938162062

`2-A362346(A023052(n+1))`
-/

namespace A362336.P12636240700938162062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A362346 (A023052 (n + 1)).toNat

end

end A362336.P12636240700938162062

namespace A362336

/-- `2-A362346(A023052(n+1))` -/
def P12636240700938162062.Spec : Prop :=
  ∀ n, P12636240700938162062.a n = A362336 n

end A362336

/-! ## A362336.P14007904776985338817

`A056239(A000040(n*C(n, 5)+1))`
-/

namespace A362336.P14007904776985338817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A000040 (n * Nat.choose n 5 + 1)).toNat

end

end A362336.P14007904776985338817

namespace A362336

/-- `A056239(A000040(n*C(n, 5)+1))` -/
def P14007904776985338817.Spec : Prop :=
  ∀ n, P14007904776985338817.a n = A362336 n

end A362336

/-! ## A362336.P2314176790552738269

`A054977(A002805(n+1))+n*C(n, 5)`
-/

namespace A362336.P2314176790552738269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 (A002805 (n + 1)).toNat + (n * Nat.choose n 5 : ℤ)

end

end A362336.P2314176790552738269

namespace A362336

/-- `A054977(A002805(n+1))+n*C(n, 5)` -/
def P2314176790552738269.Spec : Prop :=
  ∀ n, P2314176790552738269.a n = A362336 n

end A362336

/-!
# A362337: a(n) = n! * Sum_{k=0..floor(n/2)} (-k)^k / (k! * (n-2*k)!).

The programs for A362337, the canonical program `A362337.P17000638468253460194` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362337 has offset 0).

The definition of A362337 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362337.P17000638468253460194

`n!*∑{#}[floor(n/2), (-#)^#/(#!*(n-2*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362337

/-- `n!*∑{#}[floor(n/2), (-#)^#/(#!*(n-2*#)!)]` -/
def P17000638468253460194.Spec : Prop :=
  ∀ n, P17000638468253460194.a n = (A362337 n : ℚ)

end A362337

/-!
# A362338: a(n) = n! * Sum_{k=0..floor(n/3)} (-k)^k / (k! * (n-3*k)!).

The programs for A362338, the canonical program `A362338.P1179781962144438060` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362338 has offset 0).

The definition of A362338 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362338.P1179781962144438060

`n!*∑{#}[floor(n/3), (-#)^#/(#!*(n-3*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362338

/-- `n!*∑{#}[floor(n/3), (-#)^#/(#!*(n-3*#)!)]` -/
def P1179781962144438060.Spec : Prop :=
  ∀ n, P1179781962144438060.a n = (A362338 n : ℚ)

end A362338

/-!
# A362339: a(n) = n! * Sum_{k=0..floor(n/4)} (-k)^k / (k! * (n-4*k)!).

The programs for A362339, the canonical program `A362339.P7044054816332634597` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362339 has offset 0).

The definition of A362339 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362339.P7044054816332634597

`n!*∑{#}[floor(n/4), (-#)^#/(#!*(n-4*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362339

/-- `n!*∑{#}[floor(n/4), (-#)^#/(#!*(n-4*#)!)]` -/
def P7044054816332634597.Spec : Prop :=
  ∀ n, P7044054816332634597.a n = (A362339 n : ℚ)

end A362339

/-! ## A362339.P671086084516267717

`A362349(n)-A005843(A052762(n))`
-/

namespace A362339.P671086084516267717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362349 n - A005843 (A052762 n).toNat

end

end A362339.P671086084516267717

namespace A362339

/-- `A362349(n)-A005843(A052762(n))` -/
def P671086084516267717.Spec : Prop :=
  ∀ n, P671086084516267717.a n = A362339 n

end A362339

/-!
# A362341: a(n) = n! * Sum_{k=0..floor(n/3)} (-k/6)^k / (k! * (n-3*k)!).

The programs for A362341, the canonical program `A362341.P8999500053669104984` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362341 has offset 0).

The definition of A362341 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362341.P8999500053669104984

`n!*∑{#}[floor(n/3), (-#/6)^#/(#!*(n-3*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362341

/-- `n!*∑{#}[floor(n/3), (-#/6)^#/(#!*(n-3*#)!)]` -/
def P8999500053669104984.Spec : Prop :=
  ∀ n, P8999500053669104984.a n = (A362341 n : ℚ)

end A362341

/-!
# A362342: a(n) = n! * Sum_{k=0..floor(n/4)} (-k/24)^k / (k! * (n-4*k)!).

The programs for A362342, the canonical program `A362342.P10305771230422640484` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362342 has offset 0).

The definition of A362342 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362342.P10305771230422640484

`n!*∑{#}[floor(n/4), (-#/24)^#/(#!*(n-4*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362342

/-- `n!*∑{#}[floor(n/4), (-#/24)^#/(#!*(n-4*#)!)]` -/
def P10305771230422640484.Spec : Prop :=
  ∀ n, P10305771230422640484.a n = (A362342 n : ℚ)

end A362342

/-! ## A362342.P8455479491422979807

`A000332(n)*A057077(A186902(3*n+2))+1`
-/

namespace A362342.P8455479491422979807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 n * A057077 (A186902 (3 * n + 2)).toNat + 1

end

end A362342.P8455479491422979807

namespace A362342

/-- `A000332(n)*A057077(A186902(3*n+2))+1` -/
def P8455479491422979807.Spec : Prop :=
  ∀ n, P8455479491422979807.a n = A362342 n

end A362342

/-!
# A362343: Sequence that alternately doubles and squares the previous number; a(0) = 1.

The programs for A362343, there is no canonical definition to state claims against.
-/

/-! ## A362343.P205242805523762161

`2^lt[and(n, n+2), 2]`
-/

namespace A362343.P205242805523762161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A362343.P205242805523762161

/-! ## A362343.P5680768163992034555

`2^lt[n, xor(n, n+2)]`
-/

namespace A362343.P5680768163992034555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A362343.P5680768163992034555

/-! ## A362343.P12813079040300291426

`2^lt[2*n, or(n, n+2)]`
-/

namespace A362343.P12813079040300291426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A362343.P12813079040300291426

/-! ## A362343.P11121906362621807229

`a(n-2)²*2*gcd(2, n)` with `a(0)=1, a(1)=2`
-/

namespace A362343.P11121906362621807229
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) ^ 2 * (2 * Nat.gcd 2 n)

end

end A362343.P11121906362621807229

/-! ## A362343.P18244349255510451678

`a(gcd(1-n, n%2))*a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A362343.P18244349255510451678
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (Int.gcd (1 - (n : ℤ)) ((n % 2 : ℕ) : ℤ)) * a (n - 1)

end

end A362343.P18244349255510451678

/-!
# A362344: Maximum number of distinct real roots of degree-n polynomial with coefficients 0,1.

The programs for A362344, there is no canonical definition to state claims against.
-/

/-! ## A362344.P7615712041277941541

`∑[char[Δ[3*T(n-2,k)]]]` with `a(0)=2, a(1)=3`
-/

namespace A362344.P7615712041277941541
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [2, 3] fun n f3 =>
  3 * SequenceMachineLib.triUp2 f3 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A362344.P7615712041277941541

/-! ## A362344.P9036230499578048218

`∑[char[∪[9*n, 6^n]]]`
-/

namespace A362344.P9036230499578048218
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 ^ n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f3 j = x) ∨ ∃ j, f4 j = x) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A362344.P9036230499578048218

/-! ## A362344.P1216097659970868660

`ceil(sqrt(n+1-(n-3)%3))`
-/

namespace A362344.P1216097659970868660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((n + 1 : ℤ) - Int.tmod ((n : ℤ) - 3) 3 : ℝ)⌉

end

end A362344.P1216097659970868660

/-! ## A362344.P14260831029919947304

`∑[char[or(col(n)+1, n²)]]+1`
-/

namespace A362344.P14260831029919947304
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (SequenceMachineLib.triCol n + 1) (n ^ 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A362344.P14260831029919947304

/-! ## A362344.P10892571575777025165

`∑[char[ogf((x+5x^2+2x^3+3x^4)/(1-x-x^2))]]`
-/

namespace A362344.P10892571575777025165
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 5, 2, 3] [1, -1, -1] n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A362344.P10892571575777025165

/-!
# A362345: a(n) = n! * Sum_{k=0..floor(n/4)} (-n/24)^k /(k! * (n-4*k)!).

The programs for A362345, the canonical program `A362345.P11230798470222644407` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362345 has offset 0).

The definition of A362345 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362345.P11230798470222644407

`n!*∑{#}[floor(n/4), (-n/24)^#/(#!*(n-4*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362345

/-- `n!*∑{#}[floor(n/4), (-n/24)^#/(#!*(n-4*#)!)]` -/
def P11230798470222644407.Spec : Prop :=
  ∀ n, P11230798470222644407.a n = (A362345 n : ℚ)

end A362345

/-! ## A362345.P8957454122069902665

`4/2-(C(n, 4)*A051903(5^n)+1)`
-/

namespace A362345.P8957454122069902665
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) / 2 - ((Nat.choose n 4 : ℤ) * A051903 (5 ^ n) + 1 : ℚ)

end

end A362345.P8957454122069902665

namespace A362345

/-- `4/2-(C(n, 4)*A051903(5^n)+1)` -/
def P8957454122069902665.Spec : Prop :=
  ∀ n, P8957454122069902665.a n = (A362345 n : ℚ)

end A362345

/-! ## A362345.P1596072502259978736

`2-(A037835(3^(n+1))+n*C(n, 4))`
-/

namespace A362345.P1596072502259978736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (A037835 (3 ^ (n + 1)) + (n * Nat.choose n 4 : ℤ))

end

end A362345.P1596072502259978736

namespace A362345

/-- `2-(A037835(3^(n+1))+n*C(n, 4))` -/
def P1596072502259978736.Spec : Prop :=
  ∀ n, P1596072502259978736.a n = A362345 n

end A362345

/-! ## A362345.P1846866441659857379

`1-A008615(A362314(n))`
-/

namespace A362345.P1846866441659857379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A008615 (A362314 n).toNat

end

end A362345.P1846866441659857379

namespace A362345

/-- `1-A008615(A362314(n))` -/
def P1846866441659857379.Spec : Prop :=
  ∀ n, P1846866441659857379.a n = A362345 n

end A362345

/-!
# A362346: a(n) = n! * Sum_{k=0..floor(n/5)} (-n/120)^k /(k! * (n-5*k)!).

The programs for A362346, the canonical program `A362346.P6181723118971181510` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362346 has offset 0).

The definition of A362346 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362346.P6181723118971181510

`n!*∑{#}[floor(n/5), (-n/120)^#/(#!*(n-5*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362346

/-- `n!*∑{#}[floor(n/5), (-n/120)^#/(#!*(n-5*#)!)]` -/
def P6181723118971181510.Spec : Prop :=
  ∀ n, P6181723118971181510.a n = (A362346 n : ℚ)

end A362346

/-! ## A362346.P10797721549137037140

`4/2-(A335472(∑{e}[n!+1, #])+n*C(n, 5)+1)`
-/

namespace A362346.P10797721549137037140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) / 2 - (A335472 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) + (n * Nat.choose n 5 : ℤ) + 1 : ℚ)

end

end A362346.P10797721549137037140

namespace A362346

/-- `4/2-(A335472(∑{e}[n!+1, #])+n*C(n, 5)+1)` -/
def P10797721549137037140.Spec : Prop :=
  ∀ n, P10797721549137037140.a n = (A362346 n : ℚ)

end A362346

/-! ## A362346.P17673753162779696753

`1-A023443(A362336(n))`
-/

namespace A362346.P17673753162779696753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A023443 (A362336 n).toNat

end

end A362346.P17673753162779696753

namespace A362346

/-- `1-A023443(A362336(n))` -/
def P17673753162779696753.Spec : Prop :=
  ∀ n, P17673753162779696753.a n = A362346 n

end A362346

/-! ## A362346.P9055678673008688875

`2-A362336(A051022(n))`
-/

namespace A362346.P9055678673008688875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A362336 (A051022 n).toNat

end

end A362346.P9055678673008688875

namespace A362346

/-- `2-A362336(A051022(n))` -/
def P9055678673008688875.Spec : Prop :=
  ∀ n, P9055678673008688875.a n = A362346 n

end A362346

/-! ## A362346.P11477254103904237122

`2-A362336(A023052(n+1))`
-/

namespace A362346.P11477254103904237122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A362336 (A023052 (n + 1)).toNat

end

end A362346.P11477254103904237122

namespace A362346

/-- `2-A362336(A023052(n+1))` -/
def P11477254103904237122.Spec : Prop :=
  ∀ n, P11477254103904237122.a n = A362346 n

end A362346

/-!
# A362347: a(n) = n! * Sum_{k=0..floor(n/2)} k^k / (k! * (n-2*k)!).

The programs for A362347, the canonical program `A362347.P1597591157822131499` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362347 has offset 0).

The definition of A362347 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362347.P1597591157822131499

`n!*∑{#}[floor(n/2), #^#/(#!*(n-2*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362347

/-- `n!*∑{#}[floor(n/2), #^#/(#!*(n-2*#)!)]` -/
def P1597591157822131499.Spec : Prop :=
  ∀ n, P1597591157822131499.a n = (A362347 n : ℚ)

end A362347

/-! ## A362347.P5087442711992657361

`A008621(A293720(n))`
-/

namespace A362347.P5087442711992657361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A293720 n).toNat

end

end A362347.P5087442711992657361

namespace A362347

/-- `A008621(A293720(n))` -/
def P5087442711992657361.Spec : Prop :=
  ∀ n, P5087442711992657361.a n = A362347 n

end A362347

/-!
# A362348: a(n) = n! * Sum_{k=0..floor(n/3)} k^k / (k! * (n-3*k)!).

The programs for A362348, the canonical program `A362348.P14943571337390075888` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362348 has offset 0).

The definition of A362348 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362348.P14943571337390075888

`n!*∑{#}[floor(n/3), #^#/(#!*(n-3*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362348

/-- `n!*∑{#}[floor(n/3), #^#/(#!*(n-3*#)!)]` -/
def P14943571337390075888.Spec : Prop :=
  ∀ n, P14943571337390075888.a n = (A362348 n : ℚ)

end A362348

/-! ## A362348.P9300001201545855756

`A193375(n)+A001281(A053625(n))`
-/

namespace A362348.P9300001201545855756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193375 n + A001281 (A053625 n).toNat

end

end A362348.P9300001201545855756

namespace A362348

/-- `A193375(n)+A001281(A053625(n))` -/
def P9300001201545855756.Spec : Prop :=
  ∀ n, P9300001201545855756.a n = A362348 n

end A362348

/-! ## A362348.P4744459934227772703

`A362523(n)+A001281(A053625(n))`
-/

namespace A362348.P4744459934227772703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362523 n + A001281 (A053625 n).toNat

end

end A362348.P4744459934227772703

namespace A362348

/-- `A362523(n)+A001281(A053625(n))` -/
def P4744459934227772703.Spec : Prop :=
  ∀ n, P4744459934227772703.a n = A362348 n

end A362348

/-!
# A362349: a(n) = n! * Sum_{k=0..floor(n/4)} k^k / (k! * (n-4*k)!).

The programs for A362349, the canonical program `A362349.P6666084074927837666` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362349 has offset 0).

The definition of A362349 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362349.P6666084074927837666

`n!*∑{#}[floor(n/4), #^#/(#!*(n-4*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362349

/-- `n!*∑{#}[floor(n/4), #^#/(#!*(n-4*#)!)]` -/
def P6666084074927837666.Spec : Prop :=
  ∀ n, P6666084074927837666.a n = (A362349 n : ℚ)

end A362349

/-! ## A362349.P2229459249421536796

`A362339(n)+A005843(A052762(n))`
-/

namespace A362349.P2229459249421536796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362339 n + A005843 (A052762 n).toNat

end

end A362349.P2229459249421536796

namespace A362349

/-- `A362339(n)+A005843(A052762(n))` -/
def P2229459249421536796.Spec : Prop :=
  ∀ n, P2229459249421536796.a n = A362349 n

end A362349

/-!
# A362350: a(n) = n! * Sum_{k=0..floor(n/2)} (k/2)^k / (k! * (n-2*k)!).

The programs for A362350, the canonical program `A362350.P15802507064405378807` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362350 has offset 0).

The definition of A362350 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362350.P15802507064405378807

`n!*∑{#}[floor(n/2), (#/2)^#/(#!*(n-2*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362350

/-- `n!*∑{#}[floor(n/2), (#/2)^#/(#!*(n-2*#)!)]` -/
def P15802507064405378807.Spec : Prop :=
  ∀ n, P15802507064405378807.a n = (A362350 n : ℚ)

end A362350

/-!
# A362351: a(n) = n! * Sum_{k=0..floor(n/3)} (k/6)^k / (k! * (n-3*k)!).

The programs for A362351, the canonical program `A362351.P10983949906486191095` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362351 has offset 0).

The definition of A362351 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362351.P10983949906486191095

`n!*∑{#}[floor(n/3), (#/6)^#/(#!*(n-3*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362351

/-- `n!*∑{#}[floor(n/3), (#/6)^#/(#!*(n-3*#)!)]` -/
def P10983949906486191095.Spec : Prop :=
  ∀ n, P10983949906486191095.a n = (A362351 n : ℚ)

end A362351

/-!
# A362352: a(n) = n! * Sum_{k=0..floor(n/4)} (k/24)^k / (k! * (n-4*k)!).

The programs for A362352, the canonical program `A362352.P2570581734254417375` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362352 has offset 0).

The definition of A362352 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362352.P2570581734254417375

`n!*∑{#}[floor(n/4), (#/24)^#/(#!*(n-4*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362352

/-- `n!*∑{#}[floor(n/4), (#/24)^#/(#!*(n-4*#)!)]` -/
def P2570581734254417375.Spec : Prop :=
  ∀ n, P2570581734254417375.a n = (A362352 n : ℚ)

end A362352

/-! ## A362352.P3157361325167531925

`C(A079208(A002113(3*n+5))+n, 4)+1`
-/

namespace A362352.P3157361325167531925
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A079208 (A002113 (3 * n + 5)).toNat + (n : ℤ)).toNat 4 + 1

end

end A362352.P3157361325167531925

namespace A362352

/-- `C(A079208(A002113(3*n+5))+n, 4)+1` -/
def P3157361325167531925.Spec : Prop :=
  ∀ n, (P3157361325167531925.a n : ℤ) = A362352 n

end A362352

/-! ## A362352.P10343181066488401721

`A351971(n)+A169908(A174645(n+1))`
-/

namespace A362352.P10343181066488401721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351971 n + A169908 (A174645 (n + 1)).toNat

end

end A362352.P10343181066488401721

namespace A362352

/-- `A351971(n)+A169908(A174645(n+1))` -/
def P10343181066488401721.Spec : Prop :=
  ∀ n, P10343181066488401721.a n = A362352 n

end A362352

/-! ## A362352.P6256899354550161451

`A000332(n)*A348037(A087214(n)+1)+1`
-/

namespace A362352.P6256899354550161451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 n * A348037 (A087214 n + 1).toNat + 1

end

end A362352.P6256899354550161451

namespace A362352

/-- `A000332(n)*A348037(A087214(n)+1)+1` -/
def P6256899354550161451.Spec : Prop :=
  ∀ n, P6256899354550161451.a n = A362352 n

end A362352

/-! ## A362352.P8097568810679662886

`A348289(C(A160766(n+1), A326538(n+2)))`
-/

namespace A362352.P8097568810679662886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348289 (Nat.choose (A160766 (n + 1)).toNat (A326538 (n + 2)).toNat)

end

end A362352.P8097568810679662886

namespace A362352

/-- `A348289(C(A160766(n+1), A326538(n+2)))` -/
def P8097568810679662886.Spec : Prop :=
  ∀ n, P8097568810679662886.a n = A362352 n

end A362352

/-!
# A362353: Triangle read by rows: T(n,k) = (-1)^(n-k)*binomial(n, k)*(k+3)^n, for n >= 0, and k = 0,1, ..., n. Coefficients of certain Sidi polynomials.

The programs for A362353, the canonical program `A362353.P4950443132025012513` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362353 has offset 0).

The definition of A362353 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A362353.anchor (n : ℕ) : (A362353 n : ℚ) = (-1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℚ) * ((SequenceMachineLib.triCol n + 3) ^ SequenceMachineLib.triRow n : ℚ)` in `Proof.A362.A362353`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A362353.P4950443132025012513

`(-1)^(row(n)-col(n))*C(row(n), col(n))*(col(n)+3)^row(n)`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362353

/-- `(-1)^(row(n)-col(n))*C(row(n), col(n))*(col(n)+3)^row(n)` -/
def P4950443132025012513.Spec : Prop :=
  ∀ n, P4950443132025012513.a n = (A362353 n : ℚ)

end A362353

/-!
# A362354: a(n) = 3*(n+3)^(n-1).

The programs for A362354, the canonical program `A362354.P17109913677295693850` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362354 has offset 0).

The definition of A362354 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A362354.anchor (n : ℕ) : (A362354 n : ℚ) = 3 * (n + 3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)` in `Proof.A362.A362354`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A362354.P17109913677295693850

`3*(n+3)^(n-1)`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362354

/-- `3*(n+3)^(n-1)` -/
def P17109913677295693850.Spec : Prop :=
  ∀ n, P17109913677295693850.a n = (A362354 n : ℚ)

end A362354

/-! ## A362354.P15478698455937169635

`(n+3)^(n-1)/tan(acot(3))`
-/

namespace A362354.P15478698455937169635
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n + 3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) : ℝ) / Real.tan (SequenceMachineLib.acot (3 : ℝ))

end

end A362354.P15478698455937169635

namespace A362354

/-- `(n+3)^(n-1)/tan(acot(3))` -/
def P15478698455937169635.Spec : Prop :=
  ∀ n, P15478698455937169635.a n = (A362354 n : ℝ)

end A362354

/-! ## A362354.P17482617529449057918

`(n+3)^(n-1)/cot(atan(3))`
-/

namespace A362354.P17482617529449057918
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n + 3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) : ℝ) / Real.cot (Real.arctan (3 : ℝ))

end

end A362354.P17482617529449057918

namespace A362354

/-- `(n+3)^(n-1)/cot(atan(3))` -/
def P17482617529449057918.Spec : Prop :=
  ∀ n, P17482617529449057918.a n = (A362354 n : ℝ)

end A362354

/-! ## A362354.P15901195946053296927

`A058127(A034856(n+2))`
-/

namespace A362354.P15901195946053296927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058127 (A034856 (n + 2)).toNat

end

end A362354.P15901195946053296927

namespace A362354

/-- `A058127(A034856(n+2))` -/
def P15901195946053296927.Spec : Prop :=
  ∀ n, P15901195946053296927.a n = A362354 n

end A362354

/-! ## A362354.P10505562634460002694

`A232006(A167614(n+2))`
-/

namespace A362354.P10505562634460002694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232006 (A167614 (n + 2)).toNat

end

end A362354.P10505562634460002694

namespace A362354

/-- `A232006(A167614(n+2))` -/
def P10505562634460002694.Spec : Prop :=
  ∀ n, P10505562634460002694.a n = A362354 n

end A362354

/-! ## A362354.P15698290686347479152

`A053507(n+3)/A000292(n+1)`
-/

namespace A362354.P15698290686347479152
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053507 (n + 3) : ℚ) / (A000292 (n + 1) : ℚ)

end

end A362354.P15698290686347479152

namespace A362354

/-- `A053507(n+3)/A000292(n+1)` -/
def P15698290686347479152.Spec : Prop :=
  ∀ n, P15698290686347479152.a n = (A362354 n : ℚ)

end A362354

/-! ## A362354.P3779663702687038949

`A089463(∑[n])`
-/

namespace A362354.P3779663702687038949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089463 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A362354.P3779663702687038949

namespace A362354

/-- `A089463(∑[n])` -/
def P3779663702687038949.Spec : Prop :=
  ∀ n, P3779663702687038949.a n = A362354 n

end A362354

/-! ## A362354.P12238714287774381758

`record[A089463(n)]`
-/

namespace A362354.P12238714287774381758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089463 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A362354.P12238714287774381758

namespace A362354

/-- `record[A089463(n)]` -/
def P12238714287774381758.Spec : Prop :=
  ∀ n, P12238714287774381758.a n = A362354 n

end A362354

/-!
# A362355: a(n) = 4*(n+4)^(n-1).

The programs for A362355, the canonical program `A362355.P17304355573090640097` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362355 has offset 0).

The definition of A362355 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A362355.anchor (n : ℕ) : (A362355 n : ℚ) = 4 * (n + 4 : ℚ) ^ ((n : ℤ) - 1 : ℤ)` in `Proof.A362.A362355`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A362355.P17304355573090640097

`4*(n+4)^(n-1)`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362355

/-- `4*(n+4)^(n-1)` -/
def P17304355573090640097.Spec : Prop :=
  ∀ n, P17304355573090640097.a n = (A362355 n : ℚ)

end A362355

/-! ## A362355.P9458267461054787563

`A058127(A000217(n+4)-3)`
-/

namespace A362355.P9458267461054787563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058127 (A000217 (n + 4) - 3).toNat

end

end A362355.P9458267461054787563

namespace A362355

/-- `A058127(A000217(n+4)-3)` -/
def P9458267461054787563.Spec : Prop :=
  ∀ n, P9458267461054787563.a n = A362355 n

end A362355

/-! ## A362355.P5006925742410609765

`A232006(eq[4, A002262(n)])`
-/

namespace A362355.P5006925742410609765
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232006 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A362355.P5006925742410609765

namespace A362355

/-- `A232006(eq[4, A002262(n)])` -/
def P5006925742410609765.Spec : Prop :=
  ∀ n, P5006925742410609765.a n = A362355 n

end A362355

/-!
# A362356: a(n) = 5*(n + 5)^(n-1).

The programs for A362356, the canonical program `A362356.P13436729005755047429` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362356 has offset 0).

The definition of A362356 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A362356.anchor (n : ℕ) : (A362356 n : ℚ) = 5 * (n + 5 : ℚ) ^ ((n : ℤ) - 1 : ℤ)` in `Proof.A362.A362356`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A362356.P13436729005755047429

`5*(n+5)^(n-1)`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362356

/-- `5*(n+5)^(n-1)` -/
def P13436729005755047429.Spec : Prop :=
  ∀ n, P13436729005755047429.a n = (A362356 n : ℚ)

end A362356

/-! ## A362356.P3291946492510468920

`A058127(Δ[A023545(n+1)])`
-/

namespace A362356.P3291946492510468920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023545 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058127 (f1 (n + 1) - f1 n).toNat

end

end A362356.P3291946492510468920

namespace A362356

/-- `A058127(Δ[A023545(n+1)])` -/
def P3291946492510468920.Spec : Prop :=
  ∀ n, P3291946492510468920.a n = A362356 n

end A362356

/-! ## A362356.P16886228077108379038

`A232006(eq[5, A002262(n)])`
-/

namespace A362356.P16886228077108379038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232006 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A362356.P16886228077108379038

namespace A362356

/-- `A232006(eq[5, A002262(n)])` -/
def P16886228077108379038.Spec : Prop :=
  ∀ n, P16886228077108379038.a n = A362356 n

end A362356

/-!
# A362357: Bisection of Chebyshev {S(n, 5)}_{n>=0}; the even part.

The programs for A362357, the canonical program `A362357.P14046036007180536138` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362357 has offset 0).

The definition of A362357 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362357.P13426877937852326342

`ogf((1+x)/(1-23x+x^2))`
-/

namespace A362357.P13426877937852326342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -23, 1] n

end

end A362357.P13426877937852326342

namespace A362357

/-- `ogf((1+x)/(1-23x+x^2))` -/
def P13426877937852326342.Spec : Prop :=
  ∀ n, P13426877937852326342.a n = A362357 n

/-- Found by the tactic `generating_function`. -/
theorem P13426877937852326342.correct : P13426877937852326342.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A362357, Nat.add_sub_cancel, A362357.P13426877937852326342.a, A362357.P14046036007180536138.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A362357

/-! ## A362357.P14046036007180536138

`23*a(n-1)-a(n-2)` with `a(0)=1, a(1)=24`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362357

/-- `23*a(n-1)-a(n-2)` -/
def P14046036007180536138.Spec : Prop :=
  ∀ n, P14046036007180536138.a n = A362357 n

theorem P14046036007180536138.correct : P14046036007180536138.Spec := by
  intro n
  simp only [A362357]

end A362357

/-! ## A362357.P14287293267039745508

`A004254(Δ[n²])`
-/

namespace A362357.P14287293267039745508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004254 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A362357.P14287293267039745508

namespace A362357

/-- `A004254(Δ[n²])` -/
def P14287293267039745508.Spec : Prop :=
  ∀ n, P14287293267039745508.a n = A362357 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14287293267039745508.correct : P14287293267039745508.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362357] [A362357.P14287293267039745508.f1, A362357.P14287293267039745508.a, A362357.P14046036007180536138.a] [A004254, A004254.P3368397127393006179.a]

end A362357

/-! ## A362357.P13694430501339183880

`∑[A090731(n)]-1`
-/

namespace A362357.P13694430501339183880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090731 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A362357.P13694430501339183880

namespace A362357

/-- `∑[A090731(n)]-1` -/
def P13694430501339183880.Spec : Prop :=
  ∀ n, P13694430501339183880.a n = A362357 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13694430501339183880.correct : P13694430501339183880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362357] [A362357.P13694430501339183880.f1, A362357.P13694430501339183880.a, A362357.P14046036007180536138.a] [A090731, A090731.P14130489889869903197.a]

end A362357

/-! ## A362357.P11350321596486496682

`Δ[A004254(n)^2]`
-/

namespace A362357.P11350321596486496682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004254 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A362357.P11350321596486496682

namespace A362357

/-- `Δ[A004254(n)^2]` -/
def P11350321596486496682.Spec : Prop :=
  ∀ n, P11350321596486496682.a n = A362357 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11350321596486496682.correct : P11350321596486496682.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362357] [A362357.P11350321596486496682.f1, A362357.P11350321596486496682.a, A362357.P14046036007180536138.a] [A004254, A004254.P3368397127393006179.a]

end A362357

/-! ## A362357.P16094651396683938085

`record[A004254(xor(1, n))]`
-/

namespace A362357.P16094651396683938085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004254 (Nat.xor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A362357.P16094651396683938085

namespace A362357

/-- `record[A004254(xor(1, n))]` -/
def P16094651396683938085.Spec : Prop :=
  ∀ n, P16094651396683938085.a n = A362357 n

end A362357

/-! ## A362357.P17536419892386938994

`A290902(2*n)/3`
-/

namespace A362357.P17536419892386938994
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290902 (2 * n) : ℚ) / 3

end

end A362357.P17536419892386938994

namespace A362357

/-- `A290902(2*n)/3` -/
def P17536419892386938994.Spec : Prop :=
  ∀ n, P17536419892386938994.a n = (A362357 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17536419892386938994.correct : P17536419892386938994.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362357] [A362357.P17536419892386938994.a, A362357.P14046036007180536138.a] [A290902, A290902.P14111088191317817625.a]

end A362357

/-! ## A362357.P7440388575311307236

`∑[A003501(2*n)]-1`
-/

namespace A362357.P7440388575311307236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003501 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A362357.P7440388575311307236

namespace A362357

/-- `∑[A003501(2*n)]-1` -/
def P7440388575311307236.Spec : Prop :=
  ∀ n, P7440388575311307236.a n = A362357 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7440388575311307236.correct : P7440388575311307236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362357] [A362357.P7440388575311307236.f1, A362357.P7440388575311307236.a, A362357.P14046036007180536138.a] [A003501, A003501.P7233180597746246201.a]

end A362357

/-! ## A362357.P9188291821543312873

`A136211(4*(n-1)+5)`
-/

namespace A362357.P9188291821543312873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136211 (4 * ((n : ℤ) - 1) + 5).toNat

end

end A362357.P9188291821543312873

namespace A362357

/-- `A136211(4*(n-1)+5)` -/
def P9188291821543312873.Spec : Prop :=
  ∀ n, P9188291821543312873.a n = A362357 n

end A362357

/-! ## A362357.P6767377355075892699

`record[A004254(and(n, n-1)+1)]`
-/

namespace A362357.P6767377355075892699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004254 (Int.land (n : ℤ) ((n : ℤ) - 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A362357.P6767377355075892699

namespace A362357

/-- `record[A004254(and(n, n-1)+1)]` -/
def P6767377355075892699.Spec : Prop :=
  ∀ n, P6767377355075892699.a n = A362357 n

end A362357

/-!
# A362358: Alternating sum of digits of the Fibonacci numbers, with a plus sign for the last digit.

The programs for A362358, the canonical program `A362358.P8778076653575427930` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362358 has offset 0).

The definition of A362358 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A055017, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A362358.P8778076653575427930

`A055017(A000045(n))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A362358

/-- `A055017(A000045(n))` -/
def P8778076653575427930.Spec : Prop :=
  ∀ n, P8778076653575427930.a n = A362358 n

theorem P8778076653575427930.correct : P8778076653575427930.Spec := by
  intro n
  simp only [A362358]

end A362358

/-! ## A362358.P11079605362128063659

`A055017(2-(∑[a(n-1)-(1-a(n-2))]-n))` with `a(0)=2, a(1)=0`
-/

namespace A362358.P11079605362128063659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 0] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055017 (2 - (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ))).toNat

end

end A362358.P11079605362128063659

namespace A362358

/-- `A055017(2-(∑[a(n-1)-(1-a(n-2))]-n))` -/
def P11079605362128063659.Spec : Prop :=
  ∀ n, P11079605362128063659.a n = A362358 n

end A362358

/-!
# A362359: Triangle T read by rows, obtained from the array A for the solutions of the Monkey and Coconuts Problem (s sailors and one coconut to the monkey).

The programs for A362359, the canonical program `A362359.P14570541930910869993` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362359 has offset 1).

The definition of A362359 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362359.P14570541930910869993

`(row(n)-col(n)+1)*(col(n)+1)^(col(n)+2)-col(n)`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362359

/-- `(row(n)-col(n)+1)*(col(n)+1)^(col(n)+2)-col(n)` -/
def P14570541930910869993.Spec : Prop :=
  ∀ n, P14570541930910869993.a n = A362359 (n + 1)

theorem P14570541930910869993.correct : P14570541930910869993.Spec := by
  intro n
  simp only [A362359, Nat.add_sub_cancel]

end A362359

/-!
# A362360: a(n) = 81*n - 2.

The programs for A362360, the canonical program `A362360.P3423445274838925230` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362360 has offset 1).

The definition of A362360 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `81*(n+1)-2` (program `A362360.P3423445274838925230`, by `A362360.P3423445274838925230.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A362360.P3423445274838925230

`81*(n+1)-2`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362360

/-- `81*(n+1)-2` -/
def P3423445274838925230.Spec : Prop :=
  ∀ n, P3423445274838925230.a n = A362360 (n + 1)

theorem P3423445274838925230.correct : P3423445274838925230.Spec := by
  intro n
  simp only [A362360, Nat.add_sub_cancel]

end A362360

/-!
# A362361: a(n) = n*2^10 - 3.

The programs for A362361, the canonical program `A362361.P13097921055787029290` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362361 has offset 1).

The definition of A362361 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*2^10-3` (program `A362361.P13097921055787029290`, by `A362361.P13097921055787029290.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A362361.P13097921055787029290

`(n+1)*2^10-3`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362361

/-- `(n+1)*2^10-3` -/
def P13097921055787029290.Spec : Prop :=
  ∀ n, P13097921055787029290.a n = A362361 (n + 1)

theorem P13097921055787029290.correct : P13097921055787029290.Spec := by
  intro n
  simp only [A362361, Nat.add_sub_cancel]

end A362361

/-!
# A362362: Number of permutations of [n] such that each cycle contains its length as an element.

The programs for A362362, there is no canonical definition to state claims against.
-/

/-! ## A362362.P16733737820233953003

`A134431(∑[∑[n]])`
-/

namespace A362362.P16733737820233953003
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134431 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A362362.P16733737820233953003

/-! ## A362362.P9680325281857801035

`A357306(A165799(n))`
-/

namespace A362362.P9680325281857801035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357306 (A165799 n).toNat

end

end A362362.P9680325281857801035

/-!
# A362363: Arm number of the base spiral in A362249 which visits large spiral point n there.

The programs for A362363, there is no canonical definition to state claims against.
-/

/-! ## A362363.P1018893294732779075

`A136699(n+4)%A136699(A229223(3*(n+1)))`
-/

namespace A362363.P1018893294732779075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A136699 (n + 4)) (A136699 (A229223 (3 * (n + 1))).toNat)

end

end A362363.P1018893294732779075

/-! ## A362363.P17413795918567993151

`A262626(A078842(n))%A299709(n+3)`
-/

namespace A362363.P17413795918567993151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A262626 (A078842 n).toNat) (A299709 (n + 3))

end

end A362363.P17413795918567993151

/-! ## A362363.P6055709914014915129

`and(A374054(A056004(n+3)), A374054(n))`
-/

namespace A362363.P6055709914014915129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A374054 (A056004 (n + 3)).toNat) (A374054 n)

end

end A362363.P6055709914014915129

/-! ## A362363.P12182188541960609814

`A069850(A360350(n+2)-A118821(n+1))`
-/

namespace A362363.P12182188541960609814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069850 (A360350 (n + 2) - A118821 (n + 1)).toNat

end

end A362363.P12182188541960609814

/-! ## A362363.P3520621279216056147

`A091888(A121040(n+1)*A323238(n+3))`
-/

namespace A362363.P3520621279216056147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091888 (A121040 (n + 1) * A323238 (n + 3)).toNat

end

end A362363.P3520621279216056147

/-!
# A362364: a(n) is the product of the first n primes that are coprime to a(n-1); a(0) = 1.

The programs for A362364, the canonical program `A362364.P3942761112803993457` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362364 has offset 0).

The definition of A362364 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362364.P3942761112803993457

`A002110(2*n-1)/a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A362364

/-- `A002110(2*n-1)/a(n-1)` -/
def P3942761112803993457.Spec : Prop :=
  ∀ n, P3942761112803993457.a n = (A362364 n : ℚ)

end A362364

/-! ## A362364.P12530772240308463829

`A019565(A037481(n))`
-/

namespace A362364.P12530772240308463829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (A037481 n).toNat

end

end A362364.P12530772240308463829

namespace A362364

/-- `A019565(A037481(n))` -/
def P12530772240308463829.Spec : Prop :=
  ∀ n, P12530772240308463829.a n = A362364 n

end A362364

/-! ## A362364.P7498886936831954789

`A006094(A004275(n))*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A362364.P7498886936831954789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A006094 (A004275 n).toNat * a (n - 2)

end

end A362364.P7498886936831954789

namespace A362364

/-- `A006094(A004275(n))*a(n-2)` -/
def P7498886936831954789.Spec : Prop :=
  ∀ n, P7498886936831954789.a n = A362364 n

end A362364

/-! ## A362364.P10564315494789031838

`A284003(∑[floor(2^(n-1))²])`
-/

namespace A362364.P10564315494789031838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284003 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A362364.P10564315494789031838

namespace A362364

/-- `A284003(∑[floor(2^(n-1))²])` -/
def P10564315494789031838.Spec : Prop :=
  ∀ n, P10564315494789031838.a n = A362364 n

end A362364

/-!
# A362365: The sum of the coefficients of x^k in the expansion of (x + x^2 + x^3 + x^4 + x^5 + x^6)^n with k divisible by 4.

The programs for A362365, the canonical program `A362365.P14345963127246732391` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362365 has offset 1).

The definition of A362365 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362365.P8789015289578733624

`ogf((1+5x+9x^2)/(1-4x-10x^2-12x^3))`
-/

namespace A362365.P8789015289578733624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, 9] [1, -4, -10, -12] n

end

end A362365.P8789015289578733624

namespace A362365

/-- `ogf((1+5x+9x^2)/(1-4x-10x^2-12x^3))` -/
def P8789015289578733624.Spec : Prop :=
  ∀ n, P8789015289578733624.a n = A362365 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8789015289578733624.correct : P8789015289578733624.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A362365, Nat.add_sub_cancel, A362365.P8789015289578733624.a, A362365.P14345963127246732391.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A362365

/-! ## A362365.P14345963127246732391

`4*a(n-1)+10*a(n-2)+12*a(n-3)` with `a(0)=1, a(1)=9, a(2)=55`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362365

/-- `4*a(n-1)+10*a(n-2)+12*a(n-3)` -/
def P14345963127246732391.Spec : Prop :=
  ∀ n, (P14345963127246732391.a n : ℤ) = A362365 (n + 1)

theorem P14345963127246732391.correct : P14345963127246732391.Spec := by
  intro n
  simp only [A362365, Nat.add_sub_cancel]

end A362365

/-! ## A362365.P7807113135104386178

`1/4*6^(n+1)+2^((n+1)/2-1)*cos(3*π*(n+1)/4)`
-/

namespace A362365.P7807113135104386178
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 4 * (6 ^ (n + 1) : ℚ) : ℝ) + (2 : ℝ) ^ ((n + 1 : ℚ) / 2 - 1 : ℝ) * Real.cos (3 * Real.pi * (n + 1 : ℝ) / 4)

end

end A362365.P7807113135104386178

namespace A362365

/-- `1/4*6^(n+1)+2^((n+1)/2-1)*cos(3*π*(n+1)/4)` -/
def P7807113135104386178.Spec : Prop :=
  ∀ n, P7807113135104386178.a n = (A362365 (n + 1) : ℝ)

end A362365

/-! ## A362365.P17754971570987282440

`1/4*(A000400(n+1)+2*A009116(n+1))`
-/

namespace A362365.P17754971570987282440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 4 * (A000400 (n + 1) + 2 * A009116 (n + 1) : ℚ)

end

end A362365.P17754971570987282440

namespace A362365

/-- `1/4*(A000400(n+1)+2*A009116(n+1))` -/
def P17754971570987282440.Spec : Prop :=
  ∀ n, P17754971570987282440.a n = (A362365 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17754971570987282440.correct : P17754971570987282440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362365] [A362365.P17754971570987282440.a, A362365.P14345963127246732391.a] [A000400, A000400.P10889281521385558416.a, A009116, A009116.P721434042884447878.a, A146559, A146559.P10823798363315330489.a]

end A362365

/-!
# A362366: Square array A(n, k), n, k >= 0, read by antidiagonals; A(n, k) is the least base >= 2 where the sum n + k can be computed without carry.

The programs for A362366, there is no canonical definition to state claims against.
-/

/-! ## A362366.P7779793399848072826

`A007978(A007318(n)^A051903(n+4))`
-/

namespace A362366.P7779793399848072826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007978 (SequenceMachineLib.roundAway ((A007318 n : ℚ) ^ (A051903 (n + 4) : ℤ))).toNat

end

end A362366.P7779793399848072826

/-! ## A362366.P12479412823514269279

`A337686(A007318(n)*A157694(n))`
-/

namespace A362366.P12479412823514269279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337686 (A007318 n * A157694 n).toNat

end

end A362366.P12479412823514269279

/-! ## A362366.P4167658282767133812

`A007978(A055235(n)+A007318(n))`
-/

namespace A362366.P4167658282767133812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007978 (A055235 n + A007318 n).toNat

end

end A362366.P4167658282767133812

/-! ## A362366.P2923477885681697103

`A007978(A156049(n))`
-/

namespace A362366.P2923477885681697103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007978 (A156049 n).toNat

end

end A362366.P2923477885681697103

/-!
# A362367: Square array A(n, k), n, k >= 0, read by antidiagonals; A(n, k) is the least base >= 2 where the product n * k can be computed without carry.

The programs for A362367, there is no canonical definition to state claims against.
-/

/-! ## A362367.P13070321766587903561

`A276862(C(A001670(1+n), A061858(n)))`
-/

namespace A362367.P13070321766587903561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276862 (Nat.choose (A001670 (1 + n)).toNat (A061858 n).toNat)

end

end A362367.P13070321766587903561

/-! ## A362367.P1933737979897878237

`A284562(A001263(∏{p}[n+1, #]))+A284562(n+3)`
-/

namespace A362367.P1933737979897878237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284562 (A001263 (∏ p ∈ Nat.primeFactors (f1 n), p)).toNat + A284562 (n + 3)

end

end A362367.P1933737979897878237

/-! ## A362367.P14469237249753788963

`∑{e}[A324551(A081577(n)), #]`
-/

namespace A362367.P14469237249753788963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324551 (A081577 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A362367.P14469237249753788963

/-! ## A362367.P5071764754630180999

`A108775(A304676(n+1))+1`
-/

namespace A362367.P5071764754630180999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108775 (A304676 (n + 1)).toNat + 1

end

end A362367.P5071764754630180999

/-! ## A362367.P5355536240535618398

`A284562(A001263(1+n))+A284562(n+3)`
-/

namespace A362367.P5355536240535618398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284562 (A001263 (1 + n)).toNat + A284562 (n + 3)

end

end A362367.P5355536240535618398

/-! ## A362367.P9942690063821053427

`A164886(2^A061858(n))`
-/

namespace A362367.P9942690063821053427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164886 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A061858 n : ℤ))).toNat

end

end A362367.P9942690063821053427

/-! ## A362367.P5097435431801261270

`A195844(2^A061858(n))`
-/

namespace A362367.P5097435431801261270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195844 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A061858 n : ℤ))).toNat

end

end A362367.P5097435431801261270

/-! ## A362367.P8110613480836550772

`A108128((A061858(n)+1)²)`
-/

namespace A362367.P8110613480836550772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108128 ((A061858 n + 1) ^ 2).toNat

end

end A362367.P8110613480836550772

/-! ## A362367.P4079175288242541469

`A225332((1-A061858(n))²)`
-/

namespace A362367.P4079175288242541469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225332 ((1 - A061858 n) ^ 2).toNat

end

end A362367.P4079175288242541469

/-! ## A362367.P13309115171466016560

`A342707(A061858(n)²)+2`
-/

namespace A362367.P13309115171466016560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342707 (A061858 n ^ 2).toNat + 2

end

end A362367.P13309115171466016560

/-!
# A362368: Number of binary strings of length n which are losing configurations in the palindrome game.

The programs for A362368, there is no canonical definition to state claims against.
-/

/-! ## A362368.P10606241956400596151

`and(A000326(2*n), A010101(n+1))`
-/

namespace A362368.P10606241956400596151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000326 (2 * n)) (A010101 (n + 1))

end

end A362368.P10606241956400596151

/-! ## A362368.P1966148724913746055

`and(A005206(A001787(n)), A010101(n+1))`
-/

namespace A362368.P1966148724913746055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005206 (A001787 n).toNat) (A010101 (n + 1))

end

end A362368.P1966148724913746055

/-! ## A362368.P16856462447779543530

`A001030(A067063(n+2))*A035102(n+2)`
-/

namespace A362368.P16856462447779543530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001030 (A067063 (n + 2)).toNat * A035102 (n + 2)

end

end A362368.P16856462447779543530

/-! ## A362368.P6165763679157359478

`A001950(A199201(2*n+1))%A258018(n+5)`
-/

namespace A362368.P6165763679157359478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001950 (A199201 (2 * n + 1)).toNat) (A258018 (n + 5))

end

end A362368.P6165763679157359478

/-! ## A362368.P7853924845235674601

`A000027(A001769(3*n+1))%A183202(3*n)`
-/

namespace A362368.P7853924845235674601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (A001769 (3 * n + 1)).toNat) (A183202 (3 * n))

end

end A362368.P7853924845235674601

/-!
# A362369: Triangle read by rows, T(n, k) = binomial(n, k) * k! * Stirling2(n-k, k), for n >= 0 and 0 <= k <= n//2, where '//' denotes integer division.

The programs for A362369, there is no canonical definition to state claims against.
-/

/-! ## A362369.P6938911718569745737

`A034868(n)*A344392(n)`
-/

namespace A362369.P6938911718569745737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034868 n * A344392 n

end

end A362369.P6938911718569745737

/-! ## A362369.P4112891691850312919

`A368584(A091018(n))`
-/

namespace A362369.P4112891691850312919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368584 (A091018 n).toNat

end

end A362369.P4112891691850312919

/-!
# A362370: Triangle read by rows. T(n, k) = ([x^k] P(n, x)) // k! where P(n, x) = Sum_{k=1..n} P(n - k, x) * x if n >= 1 and P(0, x) = 1. The notation 's // t' means integer division and is a shortcut for 'floor(s/t)'.

The programs for A362370, the canonical program `A362370.P16475831609705008088` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362370 has offset 0).

The definition of A362370 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A097805, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A362370.P16475831609705008088

`floor(A097805(C(row(n)+1, 2)+col(n))/col(n)!)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A362370

/-- `floor(A097805(C(row(n)+1, 2)+col(n))/col(n)!)` -/
def P16475831609705008088.Spec : Prop :=
  ∀ n, P16475831609705008088.a n = A362370 n

theorem P16475831609705008088.correct : P16475831609705008088.Spec := by
  intro n
  simp only [A362370]

end A362370

/-! ## A362370.P9558519702863781358

`floor(A097805(n)/col(n)!)`
-/

namespace A362370.P9558519702863781358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A097805 n : ℚ) / (Nat.factorial (SequenceMachineLib.triCol n) : ℚ)⌋

end

end A362370.P9558519702863781358

namespace A362370

/-- `floor(A097805(n)/col(n)!)` -/
def P9558519702863781358.Spec : Prop :=
  ∀ n, P9558519702863781358.a n = A362370 n

end A362370

/-! ## A362370.P12772711100604433584

`gcd(A284757(n+1), A387880(n))`
-/

namespace A362370.P12772711100604433584
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A284757 (n + 1)) (A387880 n)

end

end A362370.P12772711100604433584

namespace A362370

/-- `gcd(A284757(n+1), A387880(n))` -/
def P12772711100604433584.Spec : Prop :=
  ∀ n, (P12772711100604433584.a n : ℤ) = A362370 n

end A362370

/-! ## A362370.P6692986612561633942

`A276153(A387880(n)^∏{p}[n+1, #])`
-/

namespace A362370.P6692986612561633942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276153 (A387880 n ^ (∏ p ∈ Nat.primeFactors (f1 n), p)).toNat

end

end A362370.P6692986612561633942

namespace A362370

/-- `A276153(A387880(n)^∏{p}[n+1, #])` -/
def P6692986612561633942.Spec : Prop :=
  ∀ n, P6692986612561633942.a n = A362370 n

end A362370

/-! ## A362370.P7480091049745187229

`A387880(n)-A079998(A260015(n+1))`
-/

namespace A362370.P7480091049745187229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387880 n - A079998 (A260015 (n + 1)).toNat

end

end A362370.P7480091049745187229

namespace A362370

/-- `A387880(n)-A079998(A260015(n+1))` -/
def P7480091049745187229.Spec : Prop :=
  ∀ n, P7480091049745187229.a n = A362370 n

end A362370

/-!
# A362372: Inventory of powers. Initialize the sequence with '1'. Then record the number of powers of 1 thus far, then do the same for powers of 2 (2, 4, 8, ...), powers of 3, etc. When the count is zero, do not record a zero; rather start the inventory again with the powers of 1.

The programs for A362372, there is no canonical definition to state claims against.
-/

/-! ## A362372.P18115430324036410258

`A077610(comp[A237606(n+1)-A056654(n+1)]+1)`
-/

namespace A362372.P18115430324036410258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237606 (n + 1) - A056654 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077610 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A362372.P18115430324036410258

/-! ## A362372.P5968300571819989924

`row(∏{e}[A018010(n+2), #])`
-/

namespace A362372.P5968300571819989924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018010 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A362372.P5968300571819989924

/-! ## A362372.P6823200368554528362

`A201199(lt[A099510(n), 3])`
-/

namespace A362372.P6823200368554528362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099510 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201199 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A362372.P6823200368554528362

/-! ## A362372.P8532437352929515889

`filter[A232535(n), A393067(#)]`
-/

namespace A362372.P8532437352929515889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232535 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393067 (f1 j).toNat = 1) n)

end

end A362372.P8532437352929515889

/-! ## A362372.P3835059952448255687

`filter[A137896(2*n), A010055(#)]`
-/

namespace A362372.P3835059952448255687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137896 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A362372.P3835059952448255687

/-!
# A362373: a(0) = 0; for n > 0, if n appears in the sequence then a(n) is the sum of the indices of all previous appearances of n. Otherwise a(n) = a(n-1) - n if nonnegative and not already in the sequence, otherwise a(n) = a(n-1) + n.

The programs for A362373, there is no canonical definition to state claims against.
-/

/-! ## A362373.P13178524199590435820

`A340612(A263273(n)%A075029(n+1))`
-/

namespace A362373.P13178524199590435820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340612 (Int.tmod (A263273 n) (A075029 (n + 1))).toNat

end

end A362373.P13178524199590435820

/-!
# A362374: Number of solutions of y^2 + y = x^3 + x where x and y are in GF(2^n).

The programs for A362374, the canonical program `A362374.P1336041189902333353` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362374 has offset 1).

The definition of A362374 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362374.P1917030885682811020

`ogf((4+4x-4x^2)/(1-2x^2-4x^3))`
-/

namespace A362374.P1917030885682811020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 4, -4] [1, 0, -2, -4] n

end

end A362374.P1917030885682811020

namespace A362374

/-- `ogf((4+4x-4x^2)/(1-2x^2-4x^3))` -/
def P1917030885682811020.Spec : Prop :=
  ∀ n, P1917030885682811020.a n = A362374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1917030885682811020.correct : P1917030885682811020.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362374] [A362374.P1917030885682811020.a, A362374.P1336041189902333353.a] [A038518, A038518.P15128670911872601038.a]

end A362374

/-! ## A362374.P1336041189902333353

`4*A038518(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A362374

/-- `4*A038518(n+1)` -/
def P1336041189902333353.Spec : Prop :=
  ∀ n, P1336041189902333353.a n = A362374 (n + 1)

theorem P1336041189902333353.correct : P1336041189902333353.Spec := by
  intro n
  simp only [A362374, Nat.add_sub_cancel]

end A362374

/-! ## A362374.P15488659436929350720

`2*(a(n-2)+2*a(n-3))` with `a(0)=4, a(1)=4, a(2)=4`
-/

namespace A362374.P15488659436929350720
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 4, 4] fun n a =>
  2 * (a (n - 2) + 2 * a (n - 3))

end

end A362374.P15488659436929350720

namespace A362374

/-- `2*(a(n-2)+2*a(n-3))` -/
def P15488659436929350720.Spec : Prop :=
  ∀ n, (P15488659436929350720.a n : ℤ) = A362374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15488659436929350720.correct : P15488659436929350720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362374] [A362374.P15488659436929350720.a, A362374.P1336041189902333353.a] [A038518, A038518.P15128670911872601038.a]

end A362374

/-! ## A362374.P2230699505284233688

`∑[4*Δ[A038518(n)]]`
-/

namespace A362374.P2230699505284233688
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038518 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A362374.P2230699505284233688

namespace A362374

/-- `∑[4*Δ[A038518(n)]]` -/
def P2230699505284233688.Spec : Prop :=
  ∀ n, P2230699505284233688.a n = A362374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2230699505284233688.correct : P2230699505284233688.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362374] [A362374.P2230699505284233688.f2, A362374.P2230699505284233688.f1, A362374.P2230699505284233688.a, A362374.P1336041189902333353.a] [A038518, A038518.P15128670911872601038.a]

end A362374

/-! ## A362374.P1223635712349715474

`4*(A275016(n+1)+1)`
-/

namespace A362374.P1223635712349715474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A275016 (n + 1) + 1)

end

end A362374.P1223635712349715474

namespace A362374

/-- `4*(A275016(n+1)+1)` -/
def P1223635712349715474.Spec : Prop :=
  ∀ n, P1223635712349715474.a n = A362374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1223635712349715474.correct : P1223635712349715474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362374] [A362374.P1223635712349715474.a, A362374.P1336041189902333353.a] [A038518, A038518.P15128670911872601038.a, A275016, A275016.P10633536163234913704.a]

end A362374

/-! ## A362374.P17432166653196619444

`2*(A090132(n)+A000079(n))`
-/

namespace A362374.P17432166653196619444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A090132 n + A000079 n)

end

end A362374.P17432166653196619444

namespace A362374

/-- `2*(A090132(n)+A000079(n))` -/
def P17432166653196619444.Spec : Prop :=
  ∀ n, P17432166653196619444.a n = A362374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17432166653196619444.correct : P17432166653196619444.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362374] [A362374.P17432166653196619444.a, A362374.P1336041189902333353.a] [A000079, A000079.P10855139691139572931.a, A038518, A038518.P15128670911872601038.a, A090132, A090132.P12173721879526071538.a]

end A362374

/-! ## A362374.P1011083056006321954

`A108520(n+2)+A000079(n+1)`
-/

namespace A362374.P1011083056006321954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108520 (n + 2) + A000079 (n + 1)

end

end A362374.P1011083056006321954

namespace A362374

/-- `A108520(n+2)+A000079(n+1)` -/
def P1011083056006321954.Spec : Prop :=
  ∀ n, P1011083056006321954.a n = A362374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1011083056006321954.correct : P1011083056006321954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362374] [A362374.P1011083056006321954.a, A362374.P1336041189902333353.a] [A000079, A000079.P10855139691139572931.a, A038518, A038518.P15128670911872601038.a, A108520, A108520.P3281839290057182931.a]

end A362374

/-! ## A362374.P2002020582892499362

`A000079(n+1)-A084102(n+2)`
-/

namespace A362374.P2002020582892499362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) - A084102 (n + 2)

end

end A362374.P2002020582892499362

namespace A362374

/-- `A000079(n+1)-A084102(n+2)` -/
def P2002020582892499362.Spec : Prop :=
  ∀ n, P2002020582892499362.a n = A362374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2002020582892499362.correct : P2002020582892499362.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362374] [A362374.P2002020582892499362.a, A362374.P1336041189902333353.a] [A000079, A000079.P10855139691139572931.a, A038518, A038518.P15128670911872601038.a, A084102, A084102.P17820667499074235676.a]

end A362374

/-! ## A362374.P15363505727453681182

`A000079(n+1)+A090132(n)+A090132(n)`
-/

namespace A362374.P15363505727453681182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) + (A090132 n + A090132 n)

end

end A362374.P15363505727453681182

namespace A362374

/-- `A000079(n+1)+A090132(n)+A090132(n)` -/
def P15363505727453681182.Spec : Prop :=
  ∀ n, P15363505727453681182.a n = A362374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15363505727453681182.correct : P15363505727453681182.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362374] [A362374.P15363505727453681182.a, A362374.P1336041189902333353.a] [A000079, A000079.P10855139691139572931.a, A038518, A038518.P15128670911872601038.a, A090132, A090132.P12173721879526071538.a]

end A362374

/-! ## A362374.P11429519831025748171

`A000079(n+1)-(A009116(n+1)+A009116(n+1))`
-/

namespace A362374.P11429519831025748171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) - (A009116 (n + 1) + A009116 (n + 1))

end

end A362374.P11429519831025748171

namespace A362374

/-- `A000079(n+1)-(A009116(n+1)+A009116(n+1))` -/
def P11429519831025748171.Spec : Prop :=
  ∀ n, P11429519831025748171.a n = A362374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11429519831025748171.correct : P11429519831025748171.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362374] [A362374.P11429519831025748171.a, A362374.P1336041189902333353.a] [A000079, A000079.P10855139691139572931.a, A009116, A009116.P721434042884447878.a, A038518, A038518.P15128670911872601038.a, A146559, A146559.P10823798363315330489.a]

end A362374

/-!
# A362375: a(n) = rad((2n-1)!/(n-1)!).

The programs for A362375, the canonical program `A362375.P8091879680683243733` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362375 has offset 1).

The definition of A362375 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A007947((2*(n+1)-1)!/n!)` (program `A362375.P8091879680683243733`, by `A362375.P8091879680683243733.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A362375.P8091879680683243733

`A007947((2*(n+1)-1)!/n!)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A362375

/-- `A007947((2*(n+1)-1)!/n!)` -/
def P8091879680683243733.Spec : Prop :=
  ∀ n, P8091879680683243733.a n = A362375 (n + 1)

theorem P8091879680683243733.correct : P8091879680683243733.Spec := by
  intro n
  simp only [A362375, Nat.add_sub_cancel]

end A362375

/-! ## A362375.P16935800250795625415

`lcm(a(n-1), ∏{p}[Δ[n²], #])` with `a(0)=1, a(1)=6`
-/

namespace A362375.P16935800250795625415
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  Nat.lcm (a (n - 1)) (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A362375.P16935800250795625415

namespace A362375

/-- `lcm(a(n-1), ∏{p}[Δ[n²], #])` -/
def P16935800250795625415.Spec : Prop :=
  ∀ n, (P16935800250795625415.a n : ℤ) = A362375 (n + 1)

end A362375

/-! ## A362375.P2078662698822801734

`A034386(Δ[n²])`
-/

namespace A362375.P2078662698822801734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034386 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A362375.P2078662698822801734

namespace A362375

/-- `A034386(Δ[n²])` -/
def P2078662698822801734.Spec : Prop :=
  ∀ n, P2078662698822801734.a n = A362375 (n + 1)

end A362375

/-! ## A362375.P18120826604856581090

`A080506(Δ[n²])`
-/

namespace A362375.P18120826604856581090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080506 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A362375.P18120826604856581090

namespace A362375

/-- `A080506(Δ[n²])` -/
def P18120826604856581090.Spec : Prop :=
  ∀ n, P18120826604856581090.a n = A362375 (n + 1)

end A362375

/-! ## A362375.P7735034025299943038

`A300951(4*n+2)`
-/

namespace A362375.P7735034025299943038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300951 (4 * n + 2)

end

end A362375.P7735034025299943038

namespace A362375

/-- `A300951(4*n+2)` -/
def P7735034025299943038.Spec : Prop :=
  ∀ n, P7735034025299943038.a n = A362375 (n + 1)

end A362375

/-! ## A362375.P4987455131351728015

`lcm(a(n-1), A002445(n))` with `a(0)=1`
-/

namespace A362375.P4987455131351728015
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm (a (n - 1) : ℤ) (A002445 n)

end

end A362375.P4987455131351728015

namespace A362375

/-- `lcm(a(n-1), A002445(n))` -/
def P4987455131351728015.Spec : Prop :=
  ∀ n, (P4987455131351728015.a n : ℤ) = A362375 (n + 1)

end A362375

/-! ## A362375.P17601596258534732786

`lcm(a(floor(n/2)), A073838(n+1))` with `a(0)=1`
-/

namespace A362375.P17601596258534732786
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm (a ⌊(n : ℚ) / 2⌋.toNat : ℤ) (A073838 (n + 1))

end

end A362375.P17601596258534732786

namespace A362375

/-- `lcm(a(floor(n/2)), A073838(n+1))` -/
def P17601596258534732786.Spec : Prop :=
  ∀ n, (P17601596258534732786.a n : ℤ) = A362375 (n + 1)

end A362375

/-! ## A362375.P10951485794490105342

`lcm(A034386(n), A163640(n))`
-/

namespace A362375.P10951485794490105342
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A034386 n) (A163640 n)

end

end A362375.P10951485794490105342

namespace A362375

/-- `lcm(A034386(n), A163640(n))` -/
def P10951485794490105342.Spec : Prop :=
  ∀ n, (P10951485794490105342.a n : ℤ) = A362375 (n + 1)

end A362375

/-! ## A362375.P469571350665618609

`A002110(A000720(2*n+1))`
-/

namespace A362375.P469571350665618609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (A000720 (2 * n + 1)).toNat

end

end A362375.P469571350665618609

namespace A362375

/-- `A002110(A000720(2*n+1))` -/
def P469571350665618609.Spec : Prop :=
  ∀ n, P469571350665618609.a n = A362375 (n + 1)

end A362375

/-! ## A362375.P3335360378826767259

`A066838(A151800(2*n+1))`
-/

namespace A362375.P3335360378826767259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066838 (A151800 (2 * n + 1)).toNat

end

end A362375.P3335360378826767259

namespace A362375

/-- `A066838(A151800(2*n+1))` -/
def P3335360378826767259.Spec : Prop :=
  ∀ n, P3335360378826767259.a n = A362375 (n + 1)

end A362375

/-! ## A362375.P7935056228943458067

`A034386(n+1)*A068111(n+1)`
-/

namespace A362375.P7935056228943458067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034386 (n + 1) * A068111 (n + 1)

end

end A362375.P7935056228943458067

namespace A362375

/-- `A034386(n+1)*A068111(n+1)` -/
def P7935056228943458067.Spec : Prop :=
  ∀ n, P7935056228943458067.a n = A362375 (n + 1)

end A362375

/-! ## A362375.P9345663178764294086

`A034386(n)*A055773(2*n+1)`
-/

namespace A362375.P9345663178764294086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034386 n * A055773 (2 * n + 1)

end

end A362375.P9345663178764294086

namespace A362375

/-- `A034386(n)*A055773(2*n+1)` -/
def P9345663178764294086.Spec : Prop :=
  ∀ n, P9345663178764294086.a n = A362375 (n + 1)

end A362375

/-! ## A362375.P3260098627607303429

`A163640(n)*A163644(2*n+1)`
-/

namespace A362375.P3260098627607303429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163640 n * A163644 (2 * n + 1)

end

end A362375.P3260098627607303429

namespace A362375

/-- `A163640(n)*A163644(2*n+1)` -/
def P3260098627607303429.Spec : Prop :=
  ∀ n, P3260098627607303429.a n = A362375 (n + 1)

end A362375

/-! ## A362375.P7526290610720762737

`A034386(n+1)*A212792(2*n+1)`
-/

namespace A362375.P7526290610720762737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034386 (n + 1) * A212792 (2 * n + 1)

end

end A362375.P7526290610720762737

namespace A362375

/-- `A034386(n+1)*A212792(2*n+1)` -/
def P7526290610720762737.Spec : Prop :=
  ∀ n, P7526290610720762737.a n = A362375 (n + 1)

end A362375

/-! ## A362375.P8916601645744932329

`A034386(2*n)*A089026(2*n+1)`
-/

namespace A362375.P8916601645744932329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034386 (2 * n) * A089026 (2 * n + 1)

end

end A362375.P8916601645744932329

namespace A362375

/-- `A034386(2*n)*A089026(2*n+1)` -/
def P8916601645744932329.Spec : Prop :=
  ∀ n, P8916601645744932329.a n = A362375 (n + 1)

end A362375

/-! ## A362375.P793994185558899327

`A034386(2*n)*A219964(2*n+1)`
-/

namespace A362375.P793994185558899327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034386 (2 * n) * A219964 (2 * n + 1)

end

end A362375.P793994185558899327

namespace A362375

/-- `A034386(2*n)*A219964(2*n+1)` -/
def P793994185558899327.Spec : Prop :=
  ∀ n, P793994185558899327.a n = A362375 (n + 1)

end A362375

/-! ## A362375.P16608693597771496398

`A000079(2*n+1)-A319880(2*n+1)`
-/

namespace A362375.P16608693597771496398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * n + 1) - A319880 (2 * n + 1)

end

end A362375.P16608693597771496398

namespace A362375

/-- `A000079(2*n+1)-A319880(2*n+1)` -/
def P16608693597771496398.Spec : Prop :=
  ∀ n, P16608693597771496398.a n = A362375 (n + 1)

end A362375

/-! ## A362375.P5666658393187446842

`A007947(2*n+1)*A066838(2*n+1)`
-/

namespace A362375.P5666658393187446842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (2 * n + 1) * A066838 (2 * n + 1)

end

end A362375.P5666658393187446842

namespace A362375

/-- `A007947(2*n+1)*A066838(2*n+1)` -/
def P5666658393187446842.Spec : Prop :=
  ∀ n, P5666658393187446842.a n = A362375 (n + 1)

end A362375

/-! ## A362375.P5593553359064386589

`A048633(2*n+1)*A056610(2*n+1)`
-/

namespace A362375.P5593553359064386589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048633 (2 * n + 1) * A056610 (2 * n + 1)

end

end A362375.P5593553359064386589

namespace A362375

/-- `A048633(2*n+1)*A056610(2*n+1)` -/
def P5593553359064386589.Spec : Prop :=
  ∀ n, P5593553359064386589.a n = A362375 (n + 1)

end A362375

/-!
# A362379: Convolution triangle of A052547(n).

The programs for A362379, the canonical program `A362379.P17456420012150660487` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362379 has offset 0).

The definition of A362379 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362379.P17456420012150660487

`T(n-1,k)+T(n-1,k-1)+2*T(n-2,k)-T(n-2,k-1)-T(row(n)-3, col(n))` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362379

/-- `T(n-1,k)+T(n-1,k-1)+2*T(n-2,k)-T(n-2,k-1)-T(row(n)-3, col(n))` -/
def P17456420012150660487.Spec : Prop :=
  ∀ n, P17456420012150660487.a n = A362379 n

theorem P17456420012150660487.correct : P17456420012150660487.Spec := by
  intro n
  simp only [A362379]

end A362379

/-! ## A362379.P13178411883998610991

`abs(Δ[A357623(A094587(n+2))])`
-/

namespace A362379.P13178411883998610991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357623 (A094587 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A362379.P13178411883998610991

namespace A362379

/-- `abs(Δ[A357623(A094587(n+2))])` -/
def P13178411883998610991.Spec : Prop :=
  ∀ n, P13178411883998610991.a n = A362379 n

end A362379

/-! ## A362379.P1618759550791976824

`A122283(A244688(n+1)+A004906(n+1))`
-/

namespace A362379.P1618759550791976824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122283 (A244688 (n + 1) + A004906 (n + 1)).toNat

end

end A362379.P1618759550791976824

namespace A362379

/-- `A122283(A244688(n+1)+A004906(n+1))` -/
def P1618759550791976824.Spec : Prop :=
  ∀ n, P1618759550791976824.a n = A362379 n

end A362379

/-!
# A362380: E.g.f. satisfies A(x) = exp(x + 3*x^2/2 * A(x)).

The programs for A362380, there is no canonical definition to state claims against.
-/

/-! ## A362380.P7446605077078425152

`A362377(2+∑[a(n-1)+1])` with `a(0)=4`
-/

namespace A362380.P7446605077078425152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362377 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A362380.P7446605077078425152

/-!
# A362381: E.g.f. satisfies A(x) = exp(x + x^3/6 * A(x)).

The programs for A362381, there is no canonical definition to state claims against.
-/

/-! ## A362381.P13032679274110624328

`A362378(∑[2+n]-1)`
-/

namespace A362381.P13032679274110624328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362378 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A362381.P13032679274110624328

/-! ## A362381.P6204013861800914719

`A059807(A089387(n))`
-/

namespace A362381.P6204013861800914719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059807 (A089387 n).toNat

end

end A362381.P6204013861800914719

/-! ## A362381.P12556674260498955389

`A227000(A056363(n))`
-/

namespace A362381.P12556674260498955389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227000 (A056363 n).toNat

end

end A362381.P12556674260498955389

/-!
# A362382: Number of nonisomorphic right involutory magmas with n elements.

The programs for A362382, there is no canonical definition to state claims against.
-/

/-! ## A362382.P9782794624733778096

`A187347(a(n-1)²)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A362382.P9782794624733778096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  A187347 (a (n - 1) ^ 2).toNat

end

end A362382.P9782794624733778096

/-!
# A362383: Number of labeled right involutory magmas with n elements.

The programs for A362383, the canonical program `A362383.P16107489141346088252` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362383 has offset 0).

The definition of A362383 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362383.P16107489141346088252

`A000085(n)^n`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A362383

/-- `A000085(n)^n` -/
def P16107489141346088252.Spec : Prop :=
  ∀ n, P16107489141346088252.a n = A362383 n

theorem P16107489141346088252.correct : P16107489141346088252.Spec := by
  intro n
  simp only [A362383]

end A362383

/-! ## A362383.P1244871285013245394

`∏[(n-1)/a(n-1)+1]^n` with `a(0)=1`
-/

namespace A362383.P1244871285013245394
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  ((n : ℤ) - 1 : ℚ) / f1 (n - 1) + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) ^ n

end

end A362383.P1244871285013245394

namespace A362383

/-- `∏[(n-1)/a(n-1)+1]^n` -/
def P1244871285013245394.Spec : Prop :=
  ∀ n, P1244871285013245394.a n = (A362383 n : ℚ)

end A362383

/-! ## A362383.P2751473524516156556

`∏[abs(1-a(n-1)-n)/a(n-1)]^n` with `a(0)=1`
-/

namespace A362383.P2751473524516156556
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  |1 - f1 (n - 1) - (n : ℚ)| / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) ^ n

end

end A362383.P2751473524516156556

namespace A362383

/-- `∏[abs(1-a(n-1)-n)/a(n-1)]^n` -/
def P2751473524516156556.Spec : Prop :=
  ∀ n, P2751473524516156556.a n = (A362383 n : ℚ)

end A362383

/-! ## A362383.P6897024612280997082

`∑{#}[floor(n/2), n!/((n-2*#)!*2^#*#!)]^n`
-/

namespace A362383.P6897024612280997082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.factorial n : ℚ) / (Nat.factorial ((n : ℤ) - (2 * k : ℤ)).toNat * 2 ^ k * Nat.factorial k : ℚ)) ^ n

end

end A362383.P6897024612280997082

namespace A362383

/-- `∑{#}[floor(n/2), n!/((n-2*#)!*2^#*#!)]^n` -/
def P6897024612280997082.Spec : Prop :=
  ∀ n, P6897024612280997082.a n = (A362383 n : ℚ)

end A362383

/-! ## A362383.P17980496923858100486

`A070895(∑[n])^n`
-/

namespace A362383.P17980496923858100486
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070895 (∑ j ∈ Finset.range (n + 1), f1 j) ^ n

end

end A362383.P17980496923858100486

namespace A362383

/-- `A070895(∑[n])^n` -/
def P17980496923858100486.Spec : Prop :=
  ∀ n, P17980496923858100486.a n = A362383 n

end A362383

/-!
# A362385: Number of nonisomorphic magmas with n elements satisfying the equation x(yz) = xy.

The programs for A362385, there is no canonical definition to state claims against.
-/

/-! ## A362385.P9236676533493308150

`A108230(1+7^n)`
-/

namespace A362385.P9236676533493308150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108230 (1 + 7 ^ n)

end

end A362385.P9236676533493308150

/-!
# A362386: Number of labeled magmas with n elements satisfying the equation x(yz) = xy.

The programs for A362386, there is no canonical definition to state claims against.
-/

/-! ## A362386.P18157761777547639910

`A034886(A096313(n)+1)`
-/

namespace A362386.P18157761777547639910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034886 (A096313 n + 1).toNat

end

end A362386.P18157761777547639910

/-!
# A362387: Number of directed multigraphs including self-loops on n vertices and n edges.

The programs for A362387, there is no canonical definition to state claims against.
-/

/-! ## A362387.P15323807745540798576

`A138107(C(n+n+1, 2)+n)`
-/

namespace A362387.P15323807745540798576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138107 (Nat.choose (n + n + 1) 2 + n)

end

end A362387.P15323807745540798576

/-! ## A362387.P2240197708029348313

`A138107(∑[4*n])`
-/

namespace A362387.P2240197708029348313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138107 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A362387.P2240197708029348313

/-!
# A362388: a(n) = a(n-1) + a(n-3) + a(n-4), where a(0) = 1, a(1) = 2, a(2) = 5, a(3) = 7.

The programs for A362388, the canonical program `A362388.P1464284249956426775` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362388 has offset 0).

The definition of A362388 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A362388.P1464284249956426775`, by `A362388.P1464284249956426775.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A362388.P1969249718587068428

`ogf((1+x+3x^2+x^3)/(1-x-x^3-x^4))`
-/

namespace A362388.P1969249718587068428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 3, 1] [1, -1, 0, -1, -1] n

end

end A362388.P1969249718587068428

namespace A362388

/-- `ogf((1+x+3x^2+x^3)/(1-x-x^3-x^4))` -/
def P1969249718587068428.Spec : Prop :=
  ∀ n, P1969249718587068428.a n = A362388 n

/-- Found by the tactic `generating_function`. -/
theorem P1969249718587068428.correct : P1969249718587068428.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A362388, Nat.add_sub_cancel, A362388.P1969249718587068428.a, A362388.P1464284249956426775.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A362388

/-! ## A362388.P1464284249956426775

`a(n-1)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=2, a(2)=5, a(3)=7`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362388

/-- `a(n-1)+a(n-3)+a(n-4)` -/
def P1464284249956426775.Spec : Prop :=
  ∀ n, (P1464284249956426775.a n : ℤ) = A362388 n

theorem P1464284249956426775.correct : P1464284249956426775.Spec := by
  intro n
  simp only [A362388]

end A362388

/-! ## A362388.P12182549628650762381

`A195971(n)+A000045(n+1)`
-/

namespace A362388.P12182549628650762381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195971 n + A000045 (n + 1)

end

end A362388.P12182549628650762381

namespace A362388

/-- `A195971(n)+A000045(n+1)` -/
def P12182549628650762381.Spec : Prop :=
  ∀ n, P12182549628650762381.a n = A362388 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12182549628650762381.correct : P12182549628650762381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362388] [A362388.P12182549628650762381.a, A362388.P1464284249956426775.a] [A000045, A000045.P11838749114346432762.a, A195971, A195971.P11591840596865183742.a]

end A362388

/-! ## A362388.P15981292112433952825

`A111573(n)+A074677(n+2)`
-/

namespace A362388.P15981292112433952825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111573 n + A074677 (n + 2)

end

end A362388.P15981292112433952825

namespace A362388

/-- `A111573(n)+A074677(n+2)` -/
def P15981292112433952825.Spec : Prop :=
  ∀ n, P15981292112433952825.a n = A362388 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15981292112433952825.correct : P15981292112433952825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362388] [A362388.P15981292112433952825.a, A362388.P1464284249956426775.a] [A074677, A074677.P3973385360439744347.a, A111573, A111573.P9574875227048522995.a]

end A362388

/-! ## A362388.P5804534749222642997

`A074662(n+2)-A074677(n)`
-/

namespace A362388.P5804534749222642997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074662 (n + 2) - A074677 n

end

end A362388.P5804534749222642997

namespace A362388

/-- `A074662(n+2)-A074677(n)` -/
def P5804534749222642997.Spec : Prop :=
  ∀ n, P5804534749222642997.a n = A362388 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5804534749222642997.correct : P5804534749222642997.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362388] [A362388.P5804534749222642997.a, A362388.P1464284249956426775.a] [A074662, A074662.P2985262252299663908.a, A074677, A074677.P3973385360439744347.a]

end A362388

/-! ## A362388.P3740323220789468432

`A295678(n+2)-A000045(n)`
-/

namespace A362388.P3740323220789468432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295678 (n + 2) - A000045 n

end

end A362388.P3740323220789468432

namespace A362388

/-- `A295678(n+2)-A000045(n)` -/
def P3740323220789468432.Spec : Prop :=
  ∀ n, P3740323220789468432.a n = A362388 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3740323220789468432.correct : P3740323220789468432.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362388] [A362388.P3740323220789468432.a, A362388.P1464284249956426775.a] [A000045, A000045.P11838749114346432762.a, A295678, A295678.P8216307058503240857.a]

end A362388

/-! ## A362388.P16181954804740107772

`A295680(n+1)+A000045(n+2)`
-/

namespace A362388.P16181954804740107772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295680 (n + 1) + A000045 (n + 2)

end

end A362388.P16181954804740107772

namespace A362388

/-- `A295680(n+1)+A000045(n+2)` -/
def P16181954804740107772.Spec : Prop :=
  ∀ n, P16181954804740107772.a n = A362388 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16181954804740107772.correct : P16181954804740107772.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362388] [A362388.P16181954804740107772.a, A362388.P1464284249956426775.a] [A000045, A000045.P11838749114346432762.a, A295680, A295680.P249188820151412069.a]

end A362388

/-! ## A362388.P15731286275913631076

`A295681(n+1)+A295681(n+2)`
-/

namespace A362388.P15731286275913631076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295681 (n + 1) + A295681 (n + 2)

end

end A362388.P15731286275913631076

namespace A362388

/-- `A295681(n+1)+A295681(n+2)` -/
def P15731286275913631076.Spec : Prop :=
  ∀ n, P15731286275913631076.a n = A362388 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15731286275913631076.correct : P15731286275913631076.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362388] [A362388.P15731286275913631076.a, A362388.P1464284249956426775.a] [A295681, A295681.P12058988207523952313.a]

end A362388

/-! ## A362388.P9265539261875669585

`A000045(n+1)+A006498(n+1)-A056594(n)`
-/

namespace A362388.P9265539261875669585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A006498 (n + 1) - A056594 n)

end

end A362388.P9265539261875669585

namespace A362388

/-- `A000045(n+1)+A006498(n+1)-A056594(n)` -/
def P9265539261875669585.Spec : Prop :=
  ∀ n, P9265539261875669585.a n = A362388 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9265539261875669585.correct : P9265539261875669585.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362388] [A362388.P9265539261875669585.a, A362388.P1464284249956426775.a] [A000045, A000045.P11838749114346432762.a, A006498, A006498.P9116683713513709684.a, A056594, A056594.P16236062631889685808.a]

end A362388

/-! ## A362388.P16375800331601464744

`A006498(n+1)+A115008(n+1)-A000045(n)`
-/

namespace A362388.P16375800331601464744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006498 (n + 1) + (A115008 (n + 1) - A000045 n)

end

end A362388.P16375800331601464744

namespace A362388

/-- `A006498(n+1)+A115008(n+1)-A000045(n)` -/
def P16375800331601464744.Spec : Prop :=
  ∀ n, P16375800331601464744.a n = A362388 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16375800331601464744.correct : P16375800331601464744.Spec := by
  sequence_tactic Tactics.window7_closers_references [A362388] [A362388.P16375800331601464744.a, A362388.P1464284249956426775.a] [A000045, A000045.P11838749114346432762.a, A006498, A006498.P9116683713513709684.a, A115008, A115008.P17428194644534167228.a]

end A362388

/-! ## A362388.P4408053280483441305

`A000045(n+1)+A053602(n)*A123231(n+2)`
-/

namespace A362388.P4408053280483441305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + A053602 n * A123231 (n + 2)

end

end A362388.P4408053280483441305

namespace A362388

/-- `A000045(n+1)+A053602(n)*A123231(n+2)` -/
def P4408053280483441305.Spec : Prop :=
  ∀ n, P4408053280483441305.a n = A362388 n

end A362388

/-! ## A362388.P6517794390079886022

`A302506(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A362388.P6517794390079886022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A302506 (n + 1) - a (n - 1)

end

end A362388.P6517794390079886022

namespace A362388

/-- `A302506(n+1)-a(n-1)` -/
def P6517794390079886022.Spec : Prop :=
  ∀ n, P6517794390079886022.a n = A362388 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6517794390079886022.correct : P6517794390079886022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362388] [A362388.P6517794390079886022.a, A362388.P1464284249956426775.a] [A302506, A302506.P6891621149059834059.a]

end A362388

/-! ## A362388.P13303647837546855840

`∪[A014742(n), A069921(n)]`
-/

namespace A362388.P13303647837546855840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014742 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069921 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A362388.P13303647837546855840

namespace A362388

/-- `∪[A014742(n), A069921(n)]` -/
def P13303647837546855840.Spec : Prop :=
  ∀ n, (P13303647837546855840.a n : ℤ) = A362388 n

end A362388

/-! ## A362388.P17530261688281311193

`A070550(n+2)-A126116(n+1)`
-/

namespace A362388.P17530261688281311193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070550 (n + 2) - A126116 (n + 1)

end

end A362388.P17530261688281311193

namespace A362388

/-- `A070550(n+2)-A126116(n+1)` -/
def P17530261688281311193.Spec : Prop :=
  ∀ n, P17530261688281311193.a n = A362388 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17530261688281311193.correct : P17530261688281311193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362388] [A362388.P17530261688281311193.a, A362388.P1464284249956426775.a] [A070550, A070550.P2965766991754456893.a, A126116, A126116.P16397020324868769401.a]

end A362388

/-! ## A362388.P5993869820330213631

`A000045(n+1)+Δ[A070550(n+1)]`
-/

namespace A362388.P5993869820330213631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070550 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (f1 (n + 1) - f1 n)

end

end A362388.P5993869820330213631

namespace A362388

/-- `A000045(n+1)+Δ[A070550(n+1)]` -/
def P5993869820330213631.Spec : Prop :=
  ∀ n, P5993869820330213631.a n = A362388 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5993869820330213631.correct : P5993869820330213631.Spec := by
  sequence_tactic Tactics.window7_closers_references [A362388] [A362388.P5993869820330213631.f1, A362388.P5993869820330213631.a, A362388.P1464284249956426775.a] [A000045, A000045.P11838749114346432762.a, A070550, A070550.P2965766991754456893.a]

end A362388

/-! ## A362388.P14237558824801516102

`A000204(n+2)-(A126116(n+1)+A126116(n))`
-/

namespace A362388.P14237558824801516102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 2) - (A126116 (n + 1) + A126116 n)

end

end A362388.P14237558824801516102

namespace A362388

/-- `A000204(n+2)-(A126116(n+1)+A126116(n))` -/
def P14237558824801516102.Spec : Prop :=
  ∀ n, P14237558824801516102.a n = A362388 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14237558824801516102.correct : P14237558824801516102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362388] [A362388.P14237558824801516102.a, A362388.P1464284249956426775.a] [A000204, A000204.P16665566879852712575.a, A126116, A126116.P16397020324868769401.a]

end A362388

/-! ## A362388.P10766251236851125714

`A080023(n+2)-(A126116(n+1)+A126116(n))`
-/

namespace A362388.P10766251236851125714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080023 (n + 2) - (A126116 (n + 1) + A126116 n)

end

end A362388.P10766251236851125714

namespace A362388

/-- `A080023(n+2)-(A126116(n+1)+A126116(n))` -/
def P10766251236851125714.Spec : Prop :=
  ∀ n, P10766251236851125714.a n = A362388 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10766251236851125714.correct : P10766251236851125714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362388] [A362388.P10766251236851125714.a, A362388.P1464284249956426775.a] [A080023, A080023.P493398896989064028.a, A126116, A126116.P16397020324868769401.a]

end A362388

/-! ## A362388.P13488213757867094712

`record[Δ[A295681(n)]]`
-/

namespace A362388.P13488213757867094712
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295681 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A362388.P13488213757867094712

namespace A362388

/-- `record[Δ[A295681(n)]]` -/
def P13488213757867094712.Spec : Prop :=
  ∀ n, P13488213757867094712.a n = A362388 n

end A362388

/-! ## A362388.P10854155287002259852

`Δ[A295681(n+4)]`
-/

namespace A362388.P10854155287002259852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295681 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A362388.P10854155287002259852

namespace A362388

/-- `Δ[A295681(n+4)]` -/
def P10854155287002259852.Spec : Prop :=
  ∀ n, P10854155287002259852.a n = A362388 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10854155287002259852.correct : P10854155287002259852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A362388] [A362388.P10854155287002259852.f1, A362388.P10854155287002259852.a, A362388.P1464284249956426775.a] [A295681, A295681.P12058988207523952313.a]

end A362388

/-!
# A362389: G.f. satisfies A(x) = exp( Sum_{k>=1} (2^k + A(x^k)) * x^k/k ).

The programs for A362389, there is no canonical definition to state claims against.
-/

/-! ## A362389.P17547471163613045277

`A363545(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A362389.P17547471163613045277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A363545 n + 2 * a (n - 1)

end

end A362389.P17547471163613045277

/-! ## A362389.P14766605368255054061

`∑[row(∑{#}[A151293(n), #])]`
-/

namespace A362389.P14766605368255054061
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151293 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (∑ k ∈ Finset.range (f2 n + 1).toNat, k)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A362389.P14766605368255054061

/-!
# A362390: E.g.f. satisfies A(x) = exp(x + x^3/3 * A(x)).

The programs for A362390, there is no canonical definition to state claims against.
-/

/-! ## A362390.P5277464289619500381

`A362378(∑[3+n])`
-/

namespace A362390.P5277464289619500381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362378 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A362390.P5277464289619500381

/-! ## A362390.P6388820676819874965

`A132278(A206301(n))`
-/

namespace A362390.P6388820676819874965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132278 (A206301 n).toNat

end

end A362390.P6388820676819874965

/-!
# A362391: E.g.f. satisfies A(x) = exp(x + x^3/2 * A(x)).

The programs for A362391, there is no canonical definition to state claims against.
-/

/-! ## A362391.P5281747840743566336

`A362378(A046691(2+n))`
-/

namespace A362391.P5281747840743566336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362378 (A046691 (2 + n)).toNat

end

end A362391.P5281747840743566336

/-!
# A362392: E.g.f. satisfies A(x) = exp(x + x^3 * A(x)).

The programs for A362392, the canonical program `A362392.P17460266797947807088` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362392 has offset 0).

The definition of A362392 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362392.P17460266797947807088

`n!*∑{#}[floor(n/3), (#+1)^(n-2*#-1)/(#!*(n-3*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362392

/-- `n!*∑{#}[floor(n/3), (#+1)^(n-2*#-1)/(#!*(n-3*#)!)]` -/
def P17460266797947807088.Spec : Prop :=
  ∀ n, P17460266797947807088.a n = (A362392 n : ℚ)

end A362392

/-! ## A362392.P2044944917618234362

`A362378(eq[6, A025581(n)])`
-/

namespace A362392.P2044944917618234362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362378 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A362392.P2044944917618234362

namespace A362392

/-- `A362378(eq[6, A025581(n)])` -/
def P2044944917618234362.Spec : Prop :=
  ∀ n, P2044944917618234362.a n = A362392 n

end A362392

/-!
# A362393: E.g.f. satisfies A(x) = exp(x + x^4 * A(x)).

The programs for A362393, the canonical program `A362393.P8343288822182042615` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A362393 has offset 0).

The definition of A362393 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A362393.P8343288822182042615

`n!*∑{#}[floor(n/4), (#+1)^(n-3*#-1)/(#!*(n-4*#)!)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A362393

/-- `n!*∑{#}[floor(n/4), (#+1)^(n-3*#-1)/(#!*(n-4*#)!)]` -/
def P8343288822182042615.Spec : Prop :=
  ∀ n, P8343288822182042615.a n = (A362393 n : ℚ)

end A362393

/-! ## A362393.P5755155786546606593

`A098180((n-3)*(n-2)*(n-1)*n*2^(n-4))`
-/

namespace A362393.P5755155786546606593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098180 (SequenceMachineLib.roundAway (((n : ℤ) - 3 : ℚ) * (((n : ℤ) - 2 : ℚ) * (((n : ℤ) - 1 : ℚ) * ((n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 4 : ℤ)))))).toNat

end

end A362393.P5755155786546606593

namespace A362393

/-- `A098180((n-3)*(n-2)*(n-1)*n*2^(n-4))` -/
def P5755155786546606593.Spec : Prop :=
  ∀ n, P5755155786546606593.a n = A362393 n

end A362393

/-! ## A362393.P13892409887909080782

`A028310((n-3)*(n-2)*(n-1)*n*2^(n-4)+1)`
-/

namespace A362393.P13892409887909080782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (SequenceMachineLib.roundAway (((n : ℤ) - 3 : ℚ) * (((n : ℤ) - 2 : ℚ) * (((n : ℤ) - 1 : ℚ) * ((n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 4 : ℤ)))) + 1)).toNat

end

end A362393.P13892409887909080782

namespace A362393

/-- `A028310((n-3)*(n-2)*(n-1)*n*2^(n-4)+1)` -/
def P13892409887909080782.Spec : Prop :=
  ∀ n, P13892409887909080782.a n = A362393 n

end A362393

/-! ## A362393.P18239873725937279432

`A094757((n-3)*(n-2)*(n-1)*n*2^(n-4)+1)`
-/

namespace A362393.P18239873725937279432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094757 (SequenceMachineLib.roundAway (((n : ℤ) - 3 : ℚ) * (((n : ℤ) - 2 : ℚ) * (((n : ℤ) - 1 : ℚ) * ((n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 4 : ℤ)))) + 1)).toNat

end

end A362393.P18239873725937279432

namespace A362393

/-- `A094757((n-3)*(n-2)*(n-1)*n*2^(n-4)+1)` -/
def P18239873725937279432.Spec : Prop :=
  ∀ n, P18239873725937279432.a n = A362393 n

end A362393

/-!
# A362395: E.g.f. satisfies A(x) = exp(x - x^2/2 * A(x)).

The programs for A362395, there is no canonical definition to state claims against.
-/

/-! ## A362395.P13209270878903373453

`A362394(∑[n+2]-1)`
-/

namespace A362395.P13209270878903373453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362394 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A362395.P13209270878903373453

/-!
# A362396: E.g.f. satisfies A(x) = exp(x - x^2 * A(x)).

The programs for A362396, there is no canonical definition to state claims against.
-/

/-! ## A362396.P18414980573202734439

`A362394(∑[3+n])`
-/

namespace A362396.P18414980573202734439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362394 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A362396.P18414980573202734439

/-!
# A362397: E.g.f. satisfies A(x) = exp(x - 3*x^2/2 * A(x)).

The programs for A362397, there is no canonical definition to state claims against.
-/

/-! ## A362397.P8862067469204807089

`A362394(∑[n+4]+2)`
-/

namespace A362397.P8862067469204807089
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362394 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A362397.P8862067469204807089

/-!
# A362398: Records in A336830.

The programs for A362398, there is no canonical definition to state claims against.
-/

/-! ## A362398.P7742020988455646147

`record[A336830(n)]`
-/

namespace A362398.P7742020988455646147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336830 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A362398.P7742020988455646147

/-! ## A362398.P6926765183675377794

`A336830(A362399(n+1))`
-/

namespace A362398.P6926765183675377794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336830 (A362399 (n + 1)).toNat

end

end A362398.P6926765183675377794

/-!
# A362399: Positions of records in A336830.

The programs for A362399, there is no canonical definition to state claims against.
-/

/-! ## A362399.P13280422184852225597

`eq[A049710(A200997(n+2)), A220413(n+1)]`
-/

namespace A362399.P13280422184852225597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049710 (A200997 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220413 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A362399.P13280422184852225597

/-! ## A362399.P12909418930134116241

`eq[A220413(A095791(2*n+3)), A220413(n+1)]`
-/

namespace A362399.P12909418930134116241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220413 (A095791 (2 * n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220413 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A362399.P12909418930134116241

