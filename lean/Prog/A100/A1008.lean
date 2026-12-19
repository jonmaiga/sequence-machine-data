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
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C045
import Seq.B000.C048
import Seq.B000.C049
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
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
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
# A100800: Let f(n) = n + sum of the digits of n. If f(n) is multiple of n then a(n)= f(n) else a(n) = f(f(f(n)))... until one gets a multiple of n; a(n) = 0 if no such number exists.

The programs for A100800, there is no canonical definition to state claims against.
-/

/-! ## A100800.P1038939790737136817

`(1+n)*A100801(n+1)`
-/

namespace A100800.P1038939790737136817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A100801 (n + 1)

end

end A100800.P1038939790737136817

/-! ## A100800.P5221669813794103561

`(n+1)*p?[A094280(n+1)+1-n]`
-/

namespace A100800.P5221669813794103561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094280 (n + 1) + (1 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A100800.P5221669813794103561

/-! ## A100800.P10364554017641653576

`(n+1)*A118377(A280351(n))`
-/

namespace A100800.P10364554017641653576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A118377 (A280351 n).toNat

end

end A100800.P10364554017641653576

/-! ## A100800.P2434817937214011974

`(n+1)*A000040(Δ[lt[A025280(n+1), 7]])`
-/

namespace A100800.P2434817937214011974
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025280 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000040 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A100800.P2434817937214011974

/-! ## A100800.P17378986388207840220

`A066255(n+1)*A167495(A367215(n)^A326526(n))`
-/

namespace A100800.P17378986388207840220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066255 (n + 1) * A167495 (SequenceMachineLib.roundAway ((A367215 n : ℚ) ^ (A326526 n : ℤ))).toNat

end

end A100800.P17378986388207840220

/-!
# A100801: a(n) = A100800(n)/n.

The programs for A100801, there is no canonical definition to state claims against.
-/

/-! ## A100801.P12508027378543909703

`A100800(n+1)/(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A100801.P12508027378543909703
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100800 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A100801.P12508027378543909703

/-! ## A100801.P9283857302834418085

`(4*A100800(n+1))%A004767(n)`
-/

namespace A100801.P9283857302834418085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (4 * A100800 (n + 1)) (A004767 n)

end

end A100801.P9283857302834418085

/-! ## A100801.P24365262759321230

`A118377(A280351(n))`
-/

namespace A100801.P24365262759321230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118377 (A280351 n).toNat

end

end A100801.P24365262759321230

/-! ## A100801.P15611719178667607314

`A097288(A111696(n+1))`
-/

namespace A100801.P15611719178667607314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097288 (A111696 (n + 1)).toNat

end

end A100801.P15611719178667607314

/-! ## A100801.P5925818499187591281

`A363274(A256404(n+1))`
-/

namespace A100801.P5925818499187591281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363274 (A256404 (n + 1)).toNat

end

end A100801.P5925818499187591281

/-!
# A100802: a(n) = least k >= 0 such that (n+k)/2 is prime.

The programs for A100802, the canonical program `A100802.P11224610808700154637` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100802 has offset 0).

The definition of A100802 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100802.P11224610808700154637

`2*A007918(round(n/2))-n`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A100802

/-- `2*A007918(round(n/2))-n` -/
def P11224610808700154637.Spec : Prop :=
  ∀ n, P11224610808700154637.a n = A100802 n

theorem P11224610808700154637.correct : P11224610808700154637.Spec := by
  intro n
  simp only [A100802]

end A100802

/-! ## A100802.P1560593297267931212

`2*A151800(A140106(1+n))-n`
-/

namespace A100802.P1560593297267931212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A151800 (A140106 (1 + n)).toNat - (n : ℤ)

end

end A100802.P1560593297267931212

namespace A100802

/-- `2*A151800(A140106(1+n))-n` -/
def P1560593297267931212.Spec : Prop :=
  ∀ n, P1560593297267931212.a n = A100802 n

end A100802

/-! ## A100802.P4167875103915942472

`A100484(∑[char[A072055(n+1)]]+1)-n`
-/

namespace A100802.P4167875103915942472
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072055 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - (n : ℤ)

end

end A100802.P4167875103915942472

namespace A100802

/-- `A100484(∑[char[A072055(n+1)]]+1)-n` -/
def P4167875103915942472.Spec : Prop :=
  ∀ n, P4167875103915942472.a n = A100802 n

end A100802

/-! ## A100802.P10322936604693855260

`A072055(∑[char[A072055(n+1)]]+1)-(n+1)`
-/

namespace A100802.P10322936604693855260
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072055 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072055 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - (n + 1 : ℤ)

end

end A100802.P10322936604693855260

namespace A100802

/-- `A072055(∑[char[A072055(n+1)]]+1)-(n+1)` -/
def P10322936604693855260.Spec : Prop :=
  ∀ n, P10322936604693855260.a n = A100802 n

end A100802

/-!
# A100803: A100802(m) where A100802(m) > A100802(m-1).

The programs for A100803, the canonical program `A100803.P18284078702291543981` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100803 has offset 1).

The definition of A100803 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100803.P18284078702291543981

`2*A001223(n+1)-1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A100803

/-- `2*A001223(n+1)-1` -/
def P18284078702291543981.Spec : Prop :=
  ∀ n, P18284078702291543981.a n = A100803 (n + 1)

theorem P18284078702291543981.correct : P18284078702291543981.Spec := by
  intro n
  simp only [A100803, Nat.add_sub_cancel]

end A100803

/-! ## A100803.P213195864157907741

`2*(A000040(n+2)-A000040(n+1))-1`
-/

namespace A100803.P213195864157907741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000040 (n + 2) - A000040 (n + 1)) - 1

end

end A100803.P213195864157907741

namespace A100803

/-- `2*(A000040(n+2)-A000040(n+1))-1` -/
def P213195864157907741.Spec : Prop :=
  ∀ n, P213195864157907741.a n = A100803 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P213195864157907741.correct : P213195864157907741.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100803] [A100803.P213195864157907741.a, A100803.P18284078702291543981.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a]

end A100803

/-! ## A100803.P9331164747375990565

`A100802(2*A000040(n+1)+1)`
-/

namespace A100803.P9331164747375990565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100802 (2 * A000040 (n + 1) + 1).toNat

end

end A100803.P9331164747375990565

namespace A100803

/-- `A100802(2*A000040(n+1)+1)` -/
def P9331164747375990565.Spec : Prop :=
  ∀ n, P9331164747375990565.a n = A100803 (n + 1)

end A100803

/-! ## A100803.P18219853407164586151

`val(A140299(n), 2)-1`
-/

namespace A100803.P18219853407164586151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A140299 n).toNat 2 : ℤ) - 1

end

end A100803.P18219853407164586151

namespace A100803

/-- `val(A140299(n), 2)-1` -/
def P18219853407164586151.Spec : Prop :=
  ∀ n, P18219853407164586151.a n = A100803 (n + 1)

end A100803

/-! ## A100803.P11201294083633253907

`1+2*A046933(n+1)`
-/

namespace A100803.P11201294083633253907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A046933 (n + 1)

end

end A100803.P11201294083633253907

namespace A100803

/-- `1+2*A046933(n+1)` -/
def P11201294083633253907.Spec : Prop :=
  ∀ n, P11201294083633253907.a n = A100803 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11201294083633253907.correct : P11201294083633253907.Spec := by
  intro n
  simp only [A100803, Nat.add_sub_cancel, A100803.P11201294083633253907.a, A100803.P18284078702291543981.a, A001223, A001223.P5034056745985311719.a, A046933, A046933.P9479947770746769512.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100803

/-! ## A100803.P2554983827449488075

`log2(A218075(n+1)²)-1`
-/

namespace A100803.P2554983827449488075
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A218075 (n + 1) ^ 2 : ℝ) - 1

end

end A100803.P2554983827449488075

namespace A100803

/-- `log2(A218075(n+1)²)-1` -/
def P2554983827449488075.Spec : Prop :=
  ∀ n, P2554983827449488075.a n = (A100803 (n + 1) : ℝ)

end A100803

/-! ## A100803.P3217277712992462087

`Δ[A001749(n+1)/2]-1`
-/

namespace A100803.P3217277712992462087
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A100803.P3217277712992462087

namespace A100803

/-- `Δ[A001749(n+1)/2]-1` -/
def P3217277712992462087.Spec : Prop :=
  ∀ n, P3217277712992462087.a n = (A100803 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3217277712992462087.correct : P3217277712992462087.Spec := by
  intro n
  simp only [A100803, Nat.add_sub_cancel, A100803.P3217277712992462087.f1, A100803.P3217277712992462087.a, A100803.P18284078702291543981.a, A001223, A001223.P5034056745985311719.a, A001749, A001749.P16106244962881767471.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100803

/-! ## A100803.P9264662264159077129

`A004273(A001223(n+1))`
-/

namespace A100803.P9264662264159077129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A001223 (n + 1)).toNat

end

end A100803.P9264662264159077129

namespace A100803

/-- `A004273(A001223(n+1))` -/
def P9264662264159077129.Spec : Prop :=
  ∀ n, P9264662264159077129.a n = A100803 (n + 1)

end A100803

/-! ## A100803.P14903344353658745526

`A001650(A076821(n+1))`
-/

namespace A100803.P14903344353658745526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001650 (A076821 (n + 1)).toNat

end

end A100803.P14903344353658745526

namespace A100803

/-- `A001650(A076821(n+1))` -/
def P14903344353658745526.Spec : Prop :=
  ∀ n, P14903344353658745526.a n = A100803 (n + 1)

end A100803

/-! ## A100803.P7742641452867434615

`A152204(A074927(n+1))`
-/

namespace A100803.P7742641452867434615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152204 (A074927 (n + 1)).toNat

end

end A100803.P7742641452867434615

namespace A100803

/-- `A152204(A074927(n+1))` -/
def P7742641452867434615.Spec : Prop :=
  ∀ n, P7742641452867434615.a n = A100803 (n + 1)

end A100803

/-! ## A100803.P16833238663944307450

`A247328(A046933(n+1)+1)`
-/

namespace A100803.P16833238663944307450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247328 (A046933 (n + 1) + 1).toNat

end

end A100803.P16833238663944307450

namespace A100803

/-- `A247328(A046933(n+1)+1)` -/
def P16833238663944307450.Spec : Prop :=
  ∀ n, P16833238663944307450.a n = A100803 (n + 1)

end A100803

/-! ## A100803.P1708578980132315196

`A005408(A001223(n+1)-1)`
-/

namespace A100803.P1708578980132315196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A001223 (n + 1) - 1).toNat

end

end A100803.P1708578980132315196

namespace A100803

/-- `A005408(A001223(n+1)-1)` -/
def P1708578980132315196.Spec : Prop :=
  ∀ n, P1708578980132315196.a n = A100803 (n + 1)

end A100803

/-! ## A100803.P3044530017844915254

`A014681(2*A001223(n+1))`
-/

namespace A100803.P3044530017844915254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (2 * A001223 (n + 1)).toNat

end

end A100803.P3044530017844915254

namespace A100803

/-- `A014681(2*A001223(n+1))` -/
def P3044530017844915254.Spec : Prop :=
  ∀ n, P3044530017844915254.a n = A100803 (n + 1)

end A100803

/-! ## A100803.P3881639333783360583

`A023443(2*A001223(n+1))`
-/

namespace A100803.P3881639333783360583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (2 * A001223 (n + 1)).toNat

end

end A100803.P3881639333783360583

namespace A100803

/-- `A023443(2*A001223(n+1))` -/
def P3881639333783360583.Spec : Prop :=
  ∀ n, P3881639333783360583.a n = A100803 (n + 1)

end A100803

/-! ## A100803.P9866003271837096646

`A103889(2*A001223(n+1))`
-/

namespace A100803.P9866003271837096646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103889 (2 * A001223 (n + 1)).toNat

end

end A100803.P9866003271837096646

namespace A100803

/-- `A103889(2*A001223(n+1))` -/
def P9866003271837096646.Spec : Prop :=
  ∀ n, P9866003271837096646.a n = A100803 (n + 1)

end A100803

/-! ## A100803.P9176249831592002275

`A046933(n+1)+A001223(n+1)`
-/

namespace A100803.P9176249831592002275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046933 (n + 1) + A001223 (n + 1)

end

end A100803.P9176249831592002275

namespace A100803

/-- `A046933(n+1)+A001223(n+1)` -/
def P9176249831592002275.Spec : Prop :=
  ∀ n, P9176249831592002275.a n = A100803 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9176249831592002275.correct : P9176249831592002275.Spec := by
  intro n
  simp only [A100803, Nat.add_sub_cancel, A100803.P9176249831592002275.a, A100803.P18284078702291543981.a, A001223, A001223.P5034056745985311719.a, A046933, A046933.P9479947770746769512.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100803

/-! ## A100803.P399500939622957099

`A006093(n+1)-A107471(n+1)`
-/

namespace A100803.P399500939622957099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) - A107471 (n + 1)

end

end A100803.P399500939622957099

namespace A100803

/-- `A006093(n+1)-A107471(n+1)` -/
def P399500939622957099.Spec : Prop :=
  ∀ n, P399500939622957099.a n = A100803 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P399500939622957099.correct : P399500939622957099.Spec := by
  intro n
  simp only [A100803, Nat.add_sub_cancel, A100803.P399500939622957099.a, A100803.P18284078702291543981.a, A001223, A001223.P5034056745985311719.a, A006093, A006093.P2906174024863549003.a, A107471, A107471.P13513587101651290245.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100803

/-! ## A100803.P13013841968642220488

`A210497(n+1)-A008864(n+1)`
-/

namespace A100803.P13013841968642220488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210497 (n + 1) - A008864 (n + 1)

end

end A100803.P13013841968642220488

namespace A100803

/-- `A210497(n+1)-A008864(n+1)` -/
def P13013841968642220488.Spec : Prop :=
  ∀ n, P13013841968642220488.a n = A100803 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13013841968642220488.correct : P13013841968642220488.Spec := by
  intro n
  simp only [A100803, Nat.add_sub_cancel, A100803.P13013841968642220488.a, A100803.P18284078702291543981.a, A001223, A001223.P5034056745985311719.a, A008864, A008864.P9177617808325052279.a, A210497, A210497.P11511747503835237208.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100803

/-! ## A100803.P13751014787562153208

`A211280(n+1)-A055670(n+1)`
-/

namespace A100803.P13751014787562153208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211280 (n + 1) - A055670 (n + 1)

end

end A100803.P13751014787562153208

namespace A100803

/-- `A211280(n+1)-A055670(n+1)` -/
def P13751014787562153208.Spec : Prop :=
  ∀ n, P13751014787562153208.a n = A100803 (n + 1)

end A100803

/-! ## A100803.P9518933435714846114

`A123128(n+1)-A147965(n+1)`
-/

namespace A100803.P9518933435714846114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123128 (n + 1) - A147965 (n + 1)

end

end A100803.P9518933435714846114

namespace A100803

/-- `A123128(n+1)-A147965(n+1)` -/
def P9518933435714846114.Spec : Prop :=
  ∀ n, P9518933435714846114.a n = A100803 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9518933435714846114.correct : P9518933435714846114.Spec := by
  intro n
  simp only [A100803, Nat.add_sub_cancel, A100803.P9518933435714846114.a, A100803.P18284078702291543981.a, A001223, A001223.P5034056745985311719.a, A123128, A123128.P14620295915267660605.a, A147965, A147965.P3324423489024112170.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A046933, A046933.P9479947770746769512.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100803

/-!
# A100805: Inverse permutation to sequence A101319 (assuming A101319 is a permutation).

The programs for A100805, there is no canonical definition to state claims against.
-/

/-! ## A100805.P12220135087677747518

`fo[A101319(n+1)-1]+1`
-/

namespace A100805.P12220135087677747518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101319 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A100805.P12220135087677747518

/-!
# A100806: a(1) = 1; for n>=2, a(n) = A001221(n)-th positive integer not yet in the sequence.

The programs for A100806, there is no canonical definition to state claims against.
-/

/-! ## A100806.P11372477215252997995

`fo[A102451(n+1)-1]+1`
-/

namespace A100806.P11372477215252997995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102451 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A100806.P11372477215252997995

/-! ## A100806.P6425715687232470180

`A102450(A102451(1+n))`
-/

namespace A100806.P6425715687232470180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102450 (A102451 (1 + n)).toNat

end

end A100806.P6425715687232470180

/-! ## A100806.P15700741234960631520

`A306369(n+1)-A011730(A002445(n))`
-/

namespace A100806.P15700741234960631520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306369 (n + 1) - A011730 (A002445 n).toNat

end

end A100806.P15700741234960631520

/-! ## A100806.P931817291843278918

`A008480(A187829(n+1))+n-A325226(A132610(n))`
-/

namespace A100806.P931817291843278918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (A187829 (n + 1)).toNat + (n : ℤ) - A325226 (A132610 n).toNat

end

end A100806.P931817291843278918

/-! ## A100806.P5599549801852441823

`xor(n+1, A011734(A052953(n)))`
-/

namespace A100806.P5599549801852441823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A011734 (A052953 n).toNat)

end

end A100806.P5599549801852441823

/-!
# A100807: Primes p such that either (or both) p-10 or p+10 are primes.

The programs for A100807, there is no canonical definition to state claims against.
-/

/-! ## A100807.P2368434398166935238

`∪[A015916(n+1), A092146(n+1)]`
-/

namespace A100807.P2368434398166935238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015916 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092146 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100807.P2368434398166935238

/-! ## A100807.P5330167812772491865

`∪[A023203(n+1), A092146(n+1)]`
-/

namespace A100807.P5330167812772491865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092146 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100807.P5330167812772491865

/-! ## A100807.P2805697716372524268

`∪[A015916(n+1), record[A140445(n+1)]]`
-/

namespace A100807.P2805697716372524268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015916 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140445 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100807.P2805697716372524268

/-! ## A100807.P3059153110143478249

`∪[A023203(n+1), record[A140445(n+1)]]`
-/

namespace A100807.P3059153110143478249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140445 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100807.P3059153110143478249

/-! ## A100807.P11504554663482098834

`∪[A023203(n+1), p?[A175225(n+1)]]`
-/

namespace A100807.P11504554663482098834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175225 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100807.P11504554663482098834

/-! ## A100807.P14030247106969473386

`∪[A140445(2*n+1), record[A140445(n+2)]]`
-/

namespace A100807.P14030247106969473386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140445 (2 * n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140445 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100807.P14030247106969473386

/-! ## A100807.P2122025059760700066

`∪[p?[A000040(n+1)+10], A023203(n+1)]`
-/

namespace A100807.P2122025059760700066
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 10

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A100807.P2122025059760700066

/-! ## A100807.P2455540929066426101

`∪[p?[A000040(n+1)-10], A092146(n+1)]`
-/

namespace A100807.P2455540929066426101
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 10

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092146 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A100807.P2455540929066426101

/-! ## A100807.P788228623607127996

`∪[A140445(2*n+1), A140445(2*(n+1))]`
-/

namespace A100807.P788228623607127996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140445 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140445 (2 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100807.P788228623607127996

/-! ## A100807.P13216539901490050703

`∪[p?[A000040(n+1)+10], A087696(n+1)-5]`
-/

namespace A100807.P13216539901490050703
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 10

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087696 (n + 1) - 5

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A100807.P13216539901490050703

/-!
# A100808: Quet transform (see A101387 for definition) of Kolakoski sequence A000002.

The programs for A100808, the canonical program `A100808.P5626742646817709604` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100808 has offset 1).

The definition of A100808 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6667 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100808.P2892149283258682348

`A000002(n+1)+Δ[char[A074263(n+1)]]`
-/

namespace A100808.P2892149283258682348
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074263 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (n + 1) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A100808.P2892149283258682348

namespace A100808

/-- `A000002(n+1)+Δ[char[A074263(n+1)]]` -/
def P2892149283258682348.Spec : Prop :=
  ∀ n, P2892149283258682348.a n = A100808 (n + 1)

end A100808

/-! ## A100808.P5704560861210068047

`A078880(n+1)-Δ[char[A156243(n+1)]]`
-/

namespace A100808.P5704560861210068047
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156243 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078880 (n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A100808.P5704560861210068047

namespace A100808

/-- `A078880(n+1)-Δ[char[A156243(n+1)]]` -/
def P5704560861210068047.Spec : Prop :=
  ∀ n, P5704560861210068047.a n = A100808 (n + 1)

end A100808

/-! ## A100808.P13024652892157827651

`Δ[char[A074263(n+1)]]+3-A049705(n+1)`
-/

namespace A100808.P13024652892157827651
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074263 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (3 - A049705 (n + 1))

end

end A100808.P13024652892157827651

namespace A100808

/-- `Δ[char[A074263(n+1)]]+3-A049705(n+1)` -/
def P13024652892157827651.Spec : Prop :=
  ∀ n, P13024652892157827651.a n = A100808 (n + 1)

end A100808

/-! ## A100808.P12998653577870637138

`Δ[A216345(n+1)+char[A074263(n+1)]]`
-/

namespace A100808.P12998653577870637138
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074263 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 1) + ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100808.P12998653577870637138

namespace A100808

/-- `Δ[A216345(n+1)+char[A074263(n+1)]]` -/
def P12998653577870637138.Spec : Prop :=
  ∀ n, P12998653577870637138.a n = A100808 (n + 1)

end A100808

/-! ## A100808.P16350185837432839344

`Δ[A054353(n+1)-char[A156243(n+1)]]`
-/

namespace A100808.P16350185837432839344
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156243 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054353 (n + 1) - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100808.P16350185837432839344

namespace A100808

/-- `Δ[A054353(n+1)-char[A156243(n+1)]]` -/
def P16350185837432839344.Spec : Prop :=
  ∀ n, P16350185837432839344.a n = A100808 (n + 1)

end A100808

/-! ## A100808.P10251400636828299151

`Δ[A054353(n+1)-char[A054353(2*n+1)]]`
-/

namespace A100808.P10251400636828299151
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054353 (2 * n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054353 (n + 1) - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100808.P10251400636828299151

namespace A100808

/-- `Δ[A054353(n+1)-char[A054353(2*n+1)]]` -/
def P10251400636828299151.Spec : Prop :=
  ∀ n, P10251400636828299151.a n = A100808 (n + 1)

end A100808

/-! ## A100808.P5626742646817709604

`Δ[eq[1, A156728(n-a(n-1)+1)]]` with `a(0)=1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A100808

/-- `Δ[eq[1, A156728(n-a(n-1)+1)]]` -/
def P5626742646817709604.Spec : Prop :=
  ∀ n, P5626742646817709604.a n = A100808 (n + 1)

theorem P5626742646817709604.correct : P5626742646817709604.Spec := by
  intro n
  simp only [A100808, Nat.add_sub_cancel]

end A100808

/-!
# A100809: Numbers that are a sum of two squares and not divisible by 13.

The programs for A100809, there is no canonical definition to state claims against.
-/

/-! ## A100809.P2649828554340268012

`record[A106614(A000404(1+n))]`
-/

namespace A100809.P2649828554340268012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106614 (A000404 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100809.P2649828554340268012

/-! ## A100809.P6052226677940501518

`record[A106614(sqrt(A135784(1+n)))]`
-/

namespace A100809.P6052226677940501518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106614 (SequenceMachineLib.roundAway (Real.sqrt (A135784 (1 + n) : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100809.P6052226677940501518

/-! ## A100809.P13254572719000762635

`lt[lcm(4, A015868(n)), A063725(n)]`
-/

namespace A100809.P13254572719000762635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 (A015868 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A100809.P13254572719000762635

/-! ## A100809.P18167683262000142232

`record[A106614(A339273(n+1)/4)]`
-/

namespace A100809.P18167683262000142232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106614 (SequenceMachineLib.roundAway ((A339273 (n + 1) : ℚ) / 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100809.P18167683262000142232

/-! ## A100809.P10404844325536862176

`∩[A000404(n+1), A113763(n+1)]`
-/

namespace A100809.P10404844325536862176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113763 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100809.P10404844325536862176

/-! ## A100809.P1434732752185893490

`eq[A000038(A063725(n)), A015868(n)]`
-/

namespace A100809.P1434732752185893490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A063725 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015868 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100809.P1434732752185893490

/-! ## A100809.P9662392661357363144

`eq[A000038(A084888(n)), A015868(n)]`
-/

namespace A100809.P9662392661357363144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A084888 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015868 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100809.P9662392661357363144

/-! ## A100809.P1927471173034935450

`eq[A000038(A342154(n)), A015868(n)]`
-/

namespace A100809.P1927471173034935450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A342154 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015868 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100809.P1927471173034935450

/-!
# A100810: a(n) = 0 if prime(n) + 2 = prime(n+1), otherwise 1.

The programs for A100810, the canonical program `A100810.P14849954687641833243` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100810 has offset 1).

The definition of A100810 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A062301, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A100810.P13404490448061278487

`1-A100821(n+1)`
-/

namespace A100810.P13404490448061278487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A100821 (n + 1)

end

end A100810.P13404490448061278487

namespace A100810

/-- `1-A100821(n+1)` -/
def P13404490448061278487.Spec : Prop :=
  ∀ n, P13404490448061278487.a n = A100810 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13404490448061278487.correct : P13404490448061278487.Spec := by
  sequence_tactic Tactics.offset_window_closers [A100810] [A100810.P13404490448061278487.a, A100810.P14849954687641833243.a] []

end A100810

/-! ## A100810.P14849954687641833243

`1-A062301(n+2)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A100810

/-- `1-A062301(n+2)` -/
def P14849954687641833243.Spec : Prop :=
  ∀ n, P14849954687641833243.a n = A100810 (n + 1)

theorem P14849954687641833243.correct : P14849954687641833243.Spec := by
  intro n
  simp only [A100810, Nat.add_sub_cancel]

end A100810

/-! ## A100810.P3950299693747230177

`char[fp[p?[2*n+1]-2*n]]`
-/

namespace A100810.P3950299693747230177
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n) : ℤ) - (2 * n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A100810.P3950299693747230177

namespace A100810

/-- `char[fp[p?[2*n+1]-2*n]]` -/
def P3950299693747230177.Spec : Prop :=
  ∀ n, (P3950299693747230177.a n : ℤ) = A100810 (n + 1)

end A100810

/-! ## A100810.P7759257011470145077

`A087458(n+1)%2`
-/

namespace A100810.P7759257011470145077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A087458 (n + 1)) 2

end

end A100810.P7759257011470145077

namespace A100810

/-- `A087458(n+1)%2` -/
def P7759257011470145077.Spec : Prop :=
  ∀ n, P7759257011470145077.a n = A100810 (n + 1)

end A100810

/-! ## A100810.P7285758382706471531

`A163981(n+1)%2`
-/

namespace A100810.P7285758382706471531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A163981 (n + 1)) 2

end

end A100810.P7285758382706471531

namespace A100810

/-- `A163981(n+1)%2` -/
def P7285758382706471531.Spec : Prop :=
  ∀ n, P7285758382706471531.a n = A100810 (n + 1)

end A100810

/-! ## A100810.P7932508491988666904

`A331901(n+2)%3`
-/

namespace A100810.P7932508491988666904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A331901 (n + 2)) 3

end

end A100810.P7932508491988666904

namespace A100810

/-- `A331901(n+2)%3` -/
def P7932508491988666904.Spec : Prop :=
  ∀ n, P7932508491988666904.a n = A100810 (n + 1)

end A100810

/-! ## A100810.P14207899380859862605

`xor(1, A100821(1+n))`
-/

namespace A100810.P14207899380859862605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A100821 (1 + n))

end

end A100810.P14207899380859862605

namespace A100810

/-- `xor(1, A100821(1+n))` -/
def P14207899380859862605.Spec : Prop :=
  ∀ n, P14207899380859862605.a n = A100810 (n + 1)

end A100810

/-! ## A100810.P3488087356970805210

`floor(atan(A074927(n+1)))`
-/

namespace A100810.P3488087356970805210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (A074927 (n + 1) : ℝ)⌋

end

end A100810.P3488087356970805210

namespace A100810

/-- `floor(atan(A074927(n+1)))` -/
def P3488087356970805210.Spec : Prop :=
  ∀ n, P3488087356970805210.a n = A100810 (n + 1)

end A100810

/-! ## A100810.P14793665396101693663

`round(acot(A071572(n+1)))`
-/

namespace A100810.P14793665396101693663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (A071572 (n + 1) : ℝ))

end

end A100810.P14793665396101693663

namespace A100810

/-- `round(acot(A071572(n+1)))` -/
def P14793665396101693663.Spec : Prop :=
  ∀ n, P14793665396101693663.a n = A100810 (n + 1)

end A100810

/-! ## A100810.P12163368285659388794

`char[fp[A089027(n+1)]]`
-/

namespace A100810.P12163368285659388794
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089027 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A100810.P12163368285659388794

namespace A100810

/-- `char[fp[A089027(n+1)]]` -/
def P12163368285659388794.Spec : Prop :=
  ∀ n, (P12163368285659388794.a n : ℤ) = A100810 (n + 1)

end A100810

/-! ## A100810.P6692767092633531820

`char[fp[A177018(n+1)]]`
-/

namespace A100810.P6692767092633531820
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177018 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A100810.P6692767092633531820

namespace A100810

/-- `char[fp[A177018(n+1)]]` -/
def P6692767092633531820.Spec : Prop :=
  ∀ n, (P6692767092633531820.a n : ℤ) = A100810 (n + 1)

end A100810

/-! ## A100810.P17779481325994458580

`char[fp[A062302(n+2)]]`
-/

namespace A100810.P17779481325994458580
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062302 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A100810.P17779481325994458580

namespace A100810

/-- `char[fp[A062302(n+2)]]` -/
def P17779481325994458580.Spec : Prop :=
  ∀ n, (P17779481325994458580.a n : ℤ) = A100810 (n + 1)

end A100810

/-! ## A100810.P16759051226065949945

`char[fp[A129768(n+2)]]`
-/

namespace A100810.P16759051226065949945
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129768 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A100810.P16759051226065949945

namespace A100810

/-- `char[fp[A129768(n+2)]]` -/
def P16759051226065949945.Spec : Prop :=
  ∀ n, (P16759051226065949945.a n : ℤ) = A100810 (n + 1)

end A100810

/-! ## A100810.P2614262092669247302

`char[fp[A173072(n+2)]]`
-/

namespace A100810.P2614262092669247302
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173072 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A100810.P2614262092669247302

namespace A100810

/-- `char[fp[A173072(n+2)]]` -/
def P2614262092669247302.Spec : Prop :=
  ∀ n, (P2614262092669247302.a n : ℤ) = A100810 (n + 1)

end A100810

/-! ## A100810.P9954079410771944068

`A082910(n+1)²%3`
-/

namespace A100810.P9954079410771944068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A082910 (n + 1) ^ 2) 3

end

end A100810.P9954079410771944068

namespace A100810

/-- `A082910(n+1)²%3` -/
def P9954079410771944068.Spec : Prop :=
  ∀ n, P9954079410771944068.a n = A100810 (n + 1)

end A100810

/-! ## A100810.P15809070991326902132

`dr(A076821(n+1))%2`
-/

namespace A100810.P15809070991326902132
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A076821 (n + 1)) % 2

end

end A100810.P15809070991326902132

namespace A100810

/-- `dr(A076821(n+1))%2` -/
def P15809070991326902132.Spec : Prop :=
  ∀ n, (P15809070991326902132.a n : ℤ) = A100810 (n + 1)

end A100810

/-! ## A100810.P5791837812595859872

`1-char[A155752(n+1)]`
-/

namespace A100810.P5791837812595859872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155752 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A100810.P5791837812595859872

namespace A100810

/-- `1-char[A155752(n+1)]` -/
def P5791837812595859872.Spec : Prop :=
  ∀ n, P5791837812595859872.a n = A100810 (n + 1)

end A100810

/-! ## A100810.P13822382734072467930

`char[A047845(n+1)-n]`
-/

namespace A100810.P13822382734072467930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047845 (n + 1) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A100810.P13822382734072467930

namespace A100810

/-- `char[A047845(n+1)-n]` -/
def P13822382734072467930.Spec : Prop :=
  ∀ n, (P13822382734072467930.a n : ℤ) = A100810 (n + 1)

end A100810

/-! ## A100810.P6645193837155903881

`char[n*A106002(n+1)]`
-/

namespace A100810.P6645193837155903881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A106002 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A100810.P6645193837155903881

namespace A100810

/-- `char[n*A106002(n+1)]` -/
def P6645193837155903881.Spec : Prop :=
  ∀ n, (P6645193837155903881.a n : ℤ) = A100810 (n + 1)

end A100810

/-! ## A100810.P373078311089655350

`C(2, A208936(n+1)+1)`
-/

namespace A100810.P373078311089655350
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A208936 (n + 1) + 1).toNat

end

end A100810.P373078311089655350

namespace A100810

/-- `C(2, A208936(n+1)+1)` -/
def P373078311089655350.Spec : Prop :=
  ∀ n, (P373078311089655350.a n : ℤ) = A100810 (n + 1)

end A100810

/-!
# A100812: {a(n)} is monotone increasing, with a(1)=1, a(2)=3 and, for n>2, a(n) is the smallest integer such that a(n) mod a(j) is never a(i) for any pair i,j with 1<=i<j<n.

The programs for A100812, there is no canonical definition to state claims against.
-/

/-! ## A100812.P16634397556464314117

`eq[n+2, A284397(3*n+1)]`
-/

namespace A100812.P16634397556464314117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284397 (3 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A100812.P16634397556464314117

/-! ## A100812.P584378745460681316

`A002267(A277992(n+1))-2`
-/

namespace A100812.P584378745460681316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002267 (A277992 (n + 1)).toNat - 2

end

end A100812.P584378745460681316

/-! ## A100812.P16526837052415708249

`A181771(record[A070163(2*(n+1))])`
-/

namespace A100812.P16526837052415708249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070163 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181771 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A100812.P16526837052415708249

/-! ## A100812.P17524294803715038795

`eq[A124151(n+1), A392413(A382356(n+1))]`
-/

namespace A100812.P17524294803715038795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124151 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392413 (A382356 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100812.P17524294803715038795

/-!
# A100813: Smallest number in base 2 which is also prime in base 2+n, or 0 if no such number exists.

The programs for A100813, there is no canonical definition to state claims against.
-/

/-! ## A100813.P13066695129134142788

`A004676(and(A036900(n+4), A318724(n)))`
-/

namespace A100813.P13066695129134142788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004676 (Int.land (A036900 (n + 4)) (A318724 n)).toNat

end

end A100813.P13066695129134142788

/-! ## A100813.P5497679715260052644

`A082492(A063737(n+1))`
-/

namespace A100813.P5497679715260052644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082492 (A063737 (n + 1)).toNat

end

end A100813.P5497679715260052644

/-!
# A100817: Product of the digits of n, each doubled.

The programs for A100817, the canonical program `A100817.P14953118249749826166` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100817 has offset 0).

The definition of A100817 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007954, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A100817.P14953118249749826166

`A007954(n)*2^A055642(n)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A100817

/-- `A007954(n)*2^A055642(n)` -/
def P14953118249749826166.Spec : Prop :=
  ∀ n, P14953118249749826166.a n = (A100817 n : ℚ)

end A100817

/-! ## A100817.P12426135359907508902

`∏{digits}[n, 2*#]`
-/

namespace A100817.P12426135359907508902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 2 * x).prod

end

end A100817.P12426135359907508902

namespace A100817

/-- `∏{digits}[n, 2*#]` -/
def P12426135359907508902.Spec : Prop :=
  ∀ n, (P12426135359907508902.a n : ℤ) = A100817 n

end A100817

/-! ## A100817.P18392864276200430172

`lcm(2, ∏{digits}[n, #+#])`
-/

namespace A100817.P18392864276200430172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x + x).prod

end

end A100817.P18392864276200430172

namespace A100817

/-- `lcm(2, ∏{digits}[n, #+#])` -/
def P18392864276200430172.Spec : Prop :=
  ∀ n, (P18392864276200430172.a n : ℤ) = A100817 n

end A100817

/-! ## A100817.P18086941683124622676

`abs(∏{digits}[n, -(#+#)])`
-/

namespace A100817.P18086941683124622676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => -(x + x : ℤ)).prod|

end

end A100817.P18086941683124622676

namespace A100817

/-- `abs(∏{digits}[n, -(#+#)])` -/
def P18086941683124622676.Spec : Prop :=
  ∀ n, P18086941683124622676.a n = A100817 n

end A100817

/-! ## A100817.P5003937572810589439

`sqrt(∏{digits}[n, (#+#)²])`
-/

namespace A100817.P5003937572810589439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => (x + x) ^ 2).prod : ℕ) : ℝ)

end

end A100817.P5003937572810589439

namespace A100817

/-- `sqrt(∏{digits}[n, (#+#)²])` -/
def P5003937572810589439.Spec : Prop :=
  ∀ n, P5003937572810589439.a n = (A100817 n : ℝ)

end A100817

/-! ## A100817.P15608485351805679591

`and(-2, ∏{digits}[n, #+#])`
-/

namespace A100817.P15608485351805679591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x + x).prod : ℕ) : ℤ)

end

end A100817.P15608485351805679591

namespace A100817

/-- `and(-2, ∏{digits}[n, #+#])` -/
def P15608485351805679591.Spec : Prop :=
  ∀ n, P15608485351805679591.a n = A100817 n

end A100817

/-! ## A100817.P15924761181173881387

`or(1, ∏{digits}[n, #+#])-1`
-/

namespace A100817.P15924761181173881387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x + x).prod : ℤ) - 1

end

end A100817.P15924761181173881387

namespace A100817

/-- `or(1, ∏{digits}[n, #+#])-1` -/
def P15924761181173881387.Spec : Prop :=
  ∀ n, P15924761181173881387.a n = A100817 n

end A100817

/-! ## A100817.P16976743375171448064

`(A344511(n)+1)*A007954(n)`
-/

namespace A100817.P16976743375171448064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A344511 n + 1) * A007954 n

end

end A100817.P16976743375171448064

namespace A100817

/-- `(A344511(n)+1)*A007954(n)` -/
def P16976743375171448064.Spec : Prop :=
  ∀ n, P16976743375171448064.a n = A100817 n

end A100817

/-!
# A100818: For a given unrestricted partition pi, let P(pi)=lambda(pi), if mu(pi)=0. If mu(pi)>0 then let P(pi)=nu(pi), where nu(pi) is the number of parts of pi greater than mu(pi), mu(pi) is the number of ones in pi and lambda(pi) is the largest part of pi.

The programs for A100818, there is no canonical definition to state claims against.
-/

/-! ## A100818.P12953976101383852043

`A000041(n+1)-a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A100818.P12953976101383852043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A000041 (n + 1) - a (n - 1)

end

end A100818.P12953976101383852043

/-! ## A100818.P756342235290021699

`A087787((n+1)%(2*n+1))`
-/

namespace A100818.P756342235290021699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087787 ((n + 1) % (2 * n + 1))

end

end A100818.P756342235290021699

/-! ## A100818.P16608129321687507258

`Δ[A000070(n)-a(n-1)]` with `a(0)=0, a(1)=1`
-/

namespace A100818.P16608129321687507258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  A000070 n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100818.P16608129321687507258

/-! ## A100818.P14959657210821445326

`record[A035363(n)]-a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A100818.P14959657210821445326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - a (n - 1)

end

end A100818.P14959657210821445326

/-! ## A100818.P17797320006509160545

`record[A035377(n)]-a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A100818.P17797320006509160545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035377 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - a (n - 1)

end

end A100818.P17797320006509160545

/-! ## A100818.P6810579151337212162

`record[A035444(n)]-a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A100818.P6810579151337212162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035444 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - a (n - 1)

end

end A100818.P6810579151337212162

/-! ## A100818.P3702654534981627234

`A002865(n+1)+a(n-2)` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A100818.P3702654534981627234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  A002865 (n + 1) + a (n - 2)

end

end A100818.P3702654534981627234

/-! ## A100818.P4082680401816791261

`A187219(n+1)+a(n-2)` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A100818.P4082680401816791261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  A187219 (n + 1) + a (n - 2)

end

end A100818.P4082680401816791261

/-! ## A100818.P18266937210752389043

`floor(A000041(2*n-(n-1))-a(n-1))` with `a(0)=1, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A100818.P18266937210752389043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A000041 ((2 * n : ℤ) - ((n : ℤ) - 1)).toNat - a (n - 1)

end

end A100818.P18266937210752389043

/-! ## A100818.P8182481942749452356

`A182712(A057427(n)+2+n)`
-/

namespace A100818.P8182481942749452356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182712 (A057427 n + 2 + (n : ℤ)).toNat

end

end A100818.P8182481942749452356

/-! ## A100818.P7501668960336083252

`max(A026794(n+1), A087787(n+1))`
-/

namespace A100818.P7501668960336083252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A026794 (n + 1)) (A087787 (n + 1))

end

end A100818.P7501668960336083252

/-! ## A100818.P17257844237672054431

`max(A087787(n+1), A138121(n+1))`
-/

namespace A100818.P17257844237672054431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A087787 (n + 1)) (A138121 (n + 1))

end

end A100818.P17257844237672054431

/-! ## A100818.P16818386885790257307

`max(A087787(n+1), A182703(n+1))`
-/

namespace A100818.P16818386885790257307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A087787 (n + 1)) (A182703 (n + 1))

end

end A100818.P16818386885790257307

/-! ## A100818.P7095907983295075468

`Δ[A024786(n+2)-A208645(2*n)]`
-/

namespace A100818.P7095907983295075468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024786 (n + 2) - A208645 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100818.P7095907983295075468

/-! ## A100818.P1738284910325066156

`A326956(2*n+1)+A087787(n+1)`
-/

namespace A100818.P1738284910325066156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326956 (2 * n + 1) + A087787 (n + 1)

end

end A100818.P1738284910325066156

/-!
# A100819: Composite numbers whose prime factors are twin primes.

The programs for A100819, there is no canonical definition to state claims against.
-/

/-! ## A100819.P4173227746136643701

`record[A072963(A005381(n+1))]`
-/

namespace A100819.P4173227746136643701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072963 (A005381 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100819.P4173227746136643701

/-! ## A100819.P2305454123062715693

`record[A072963(A009188(1+n))]`
-/

namespace A100819.P2305454123062715693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072963 (A009188 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100819.P2305454123062715693

/-! ## A100819.P17637383374179472010

`record[A072963(A071904(1+n))]`
-/

namespace A100819.P17637383374179472010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072963 (A071904 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100819.P17637383374179472010

/-! ## A100819.P13442956264812424520

`record[A072963(A014076(n+2))]`
-/

namespace A100819.P13442956264812424520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072963 (A014076 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100819.P13442956264812424520

/-! ## A100819.P17205635851391689250

`record[A072963(A068780(n+2))]`
-/

namespace A100819.P17205635851391689250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072963 (A068780 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100819.P17205635851391689250

/-! ## A100819.P5900997653584407670

`record[A072963(A255763(n+2))]`
-/

namespace A100819.P5900997653584407670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072963 (A255763 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100819.P5900997653584407670

/-! ## A100819.P13410156934878074551

`record[A072963(A002808(n+4))]`
-/

namespace A100819.P13410156934878074551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072963 (A002808 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100819.P13410156934878074551

/-! ## A100819.P11806404951925436123

`record[A072963(A018252(n+5))]`
-/

namespace A100819.P11806404951925436123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072963 (A018252 (n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100819.P11806404951925436123

/-! ## A100819.P5581277314398806846

`filter[A062505(n+1), A066247(#)]`
-/

namespace A100819.P5581277314398806846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A100819.P5581277314398806846

/-! ## A100819.P6307357830341761301

`filter[A062505(n+1), A202238(#)]`
-/

namespace A100819.P6307357830341761301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A100819.P6307357830341761301

/-!
# A100820: Number of odd numbers between prime(n) and prime(n+1).

The programs for A100820, the canonical program `A100820.P7630605589815054898` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100820 has offset 1).

The definition of A100820 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100820.P18123628130364848702

`runs[A330556(n)]-1`
-/

namespace A100820.P18123628130364848702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330556 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ) - 1

end

end A100820.P18123628130364848702

namespace A100820

/-- `runs[A330556(n)]-1` -/
def P18123628130364848702.Spec : Prop :=
  ∀ n, P18123628130364848702.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P7630605589815054898

`floor(A046933(1+n)/2)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A100820

/-- `floor(A046933(1+n)/2)` -/
def P7630605589815054898.Spec : Prop :=
  ∀ n, P7630605589815054898.a n = A100820 (n + 1)

theorem P7630605589815054898.correct : P7630605589815054898.Spec := by
  intro n
  simp only [A100820, Nat.add_sub_cancel]

end A100820

/-! ## A100820.P10645765587456049649

`floor(A100803(n+1)/4)`
-/

namespace A100820.P10645765587456049649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A100803 (n + 1) : ℚ) / 4⌋

end

end A100820.P10645765587456049649

namespace A100820

/-- `floor(A100803(n+1)/4)` -/
def P10645765587456049649.Spec : Prop :=
  ∀ n, P10645765587456049649.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P5927266287203311634

`floor((A001223(1+n)-1)/2)`
-/

namespace A100820.P5927266287203311634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001223 (1 + n) - 1 : ℚ) / 2⌋

end

end A100820.P5927266287203311634

namespace A100820

/-- `floor((A001223(1+n)-1)/2)` -/
def P5927266287203311634.Spec : Prop :=
  ∀ n, P5927266287203311634.a n = A100820 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5927266287203311634.correct : P5927266287203311634.Spec := by
  intro n
  simp only [A100820, Nat.add_sub_cancel, A100820.P5927266287203311634.a, A100820.P7630605589815054898.a, A001223, A001223.P5034056745985311719.a, A046933, A046933.P9479947770746769512.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100820

/-! ## A100820.P15015087818381483499

`ceil(A001223(n+1)/2)-1`
-/

namespace A100820.P15015087818381483499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A001223 (n + 1) : ℚ) / 2⌉ - 1

end

end A100820.P15015087818381483499

namespace A100820

/-- `ceil(A001223(n+1)/2)-1` -/
def P15015087818381483499.Spec : Prop :=
  ∀ n, P15015087818381483499.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P5631967767496032856

`A028334(ceil(sqrt(n²+4)))-1`
-/

namespace A100820.P5631967767496032856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028334 ⌈Real.sqrt (n ^ 2 + 4 : ℝ)⌉.toNat - 1

end

end A100820.P5631967767496032856

namespace A100820

/-- `A028334(ceil(sqrt(n²+4)))-1` -/
def P5631967767496032856.Spec : Prop :=
  ∀ n, P5631967767496032856.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P7536836419965927166

`A004524(A046933(n+1))`
-/

namespace A100820.P7536836419965927166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A046933 (n + 1)).toNat

end

end A100820.P7536836419965927166

namespace A100820

/-- `A004524(A046933(n+1))` -/
def P7536836419965927166.Spec : Prop :=
  ∀ n, P7536836419965927166.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P10989081269903012479

`A002265(A100803(n+1))`
-/

namespace A100820.P10989081269903012479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A100803 (n + 1)).toNat

end

end A100820.P10989081269903012479

namespace A100820

/-- `A002265(A100803(n+1))` -/
def P10989081269903012479.Spec : Prop :=
  ∀ n, P10989081269903012479.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P356560953683451981

`A070139(A076821(n+1))`
-/

namespace A100820.P356560953683451981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070139 (A076821 (n + 1)).toNat

end

end A100820.P356560953683451981

namespace A100820

/-- `A070139(A076821(n+1))` -/
def P356560953683451981.Spec : Prop :=
  ∀ n, P356560953683451981.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P8392171727189164184

`A078898(A001223(n+1))-1`
-/

namespace A100820.P8392171727189164184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A001223 (n + 1)).toNat - 1

end

end A100820.P8392171727189164184

namespace A100820

/-- `A078898(A001223(n+1))-1` -/
def P8392171727189164184.Spec : Prop :=
  ∀ n, P8392171727189164184.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P17672412290464588789

`A078444(n+1)-A000040(n+1)`
-/

namespace A100820.P17672412290464588789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078444 (n + 1) - A000040 (n + 1)

end

end A100820.P17672412290464588789

namespace A100820

/-- `A078444(n+1)-A000040(n+1)` -/
def P17672412290464588789.Spec : Prop :=
  ∀ n, P17672412290464588789.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P9543690380012938136

`A005097(n+1)-A111333(n+1)`
-/

namespace A100820.P9543690380012938136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (n + 1) - A111333 (n + 1)

end

end A100820.P9543690380012938136

namespace A100820

/-- `A005097(n+1)-A111333(n+1)` -/
def P9543690380012938136.Spec : Prop :=
  ∀ n, P9543690380012938136.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P8851152534323361522

`A067076(n+1)-A102781(n+1)`
-/

namespace A100820.P8851152534323361522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067076 (n + 1) - A102781 (n + 1)

end

end A100820.P8851152534323361522

namespace A100820

/-- `A067076(n+1)-A102781(n+1)` -/
def P8851152534323361522.Spec : Prop :=
  ∀ n, P8851152534323361522.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P616992607535663605

`A162735(n+1)-A055670(n+1)`
-/

namespace A100820.P616992607535663605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162735 (n + 1) - A055670 (n + 1)

end

end A100820.P616992607535663605

namespace A100820

/-- `A162735(n+1)-A055670(n+1)` -/
def P616992607535663605.Spec : Prop :=
  ∀ n, P616992607535663605.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P15625028760765817856

`A098090(n+1)-A124678(n+1)`
-/

namespace A100820.P15625028760765817856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098090 (n + 1) - A124678 (n + 1)

end

end A100820.P15625028760765817856

namespace A100820

/-- `A098090(n+1)-A124678(n+1)` -/
def P15625028760765817856.Spec : Prop :=
  ∀ n, P15625028760765817856.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P11942597363917162963

`A165972(n+1)-A162735(n+1)`
-/

namespace A100820.P11942597363917162963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165972 (n + 1) - A162735 (n + 1)

end

end A100820.P11942597363917162963

namespace A100820

/-- `A165972(n+1)-A162735(n+1)` -/
def P11942597363917162963.Spec : Prop :=
  ∀ n, P11942597363917162963.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P18352900413283108465

`A062047(n+1)/A162735(n+1)`
-/

namespace A100820.P18352900413283108465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062047 (n + 1) : ℚ) / (A162735 (n + 1) : ℚ)

end

end A100820.P18352900413283108465

namespace A100820

/-- `A062047(n+1)/A162735(n+1)` -/
def P18352900413283108465.Spec : Prop :=
  ∀ n, P18352900413283108465.a n = (A100820 (n + 1) : ℚ)

end A100820

/-! ## A100820.P3471702113933292996

`A062047(n+1)%A078444(n+1)`
-/

namespace A100820.P3471702113933292996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062047 (n + 1)) (A078444 (n + 1))

end

end A100820.P3471702113933292996

namespace A100820

/-- `A062047(n+1)%A078444(n+1)` -/
def P3471702113933292996.Spec : Prop :=
  ∀ n, P3471702113933292996.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P203472782613440906

`A283623(n+1)%A111333(n+1)`
-/

namespace A100820.P203472782613440906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A283623 (n + 1)) (A111333 (n + 1))

end

end A100820.P203472782613440906

namespace A100820

/-- `A283623(n+1)%A111333(n+1)` -/
def P203472782613440906.Spec : Prop :=
  ∀ n, P203472782613440906.a n = A100820 (n + 1)

end A100820

/-! ## A100820.P16940584726872907906

`(A001223(n+1)-A040000(n))/A040000(n)`
-/

namespace A100820.P16940584726872907906
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001223 (n + 1) - A040000 n : ℚ) / (A040000 n : ℚ)

end

end A100820.P16940584726872907906

namespace A100820

/-- `(A001223(n+1)-A040000(n))/A040000(n)` -/
def P16940584726872907906.Spec : Prop :=
  ∀ n, P16940584726872907906.a n = (A100820 (n + 1) : ℚ)

end A100820

/-!
# A100821: a(n) = 1 if prime(n) + 2 = prime(n+1), otherwise 0.

The programs for A100821, the canonical program `A100821.P8316936517107752978` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100821 has offset 1).

The definition of A100821 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A062301, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A100821.P8316936517107752978

`A062301(n+2)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A100821

/-- `A062301(n+2)` -/
def P8316936517107752978.Spec : Prop :=
  ∀ n, P8316936517107752978.a n = A100821 (n + 1)

theorem P8316936517107752978.correct : P8316936517107752978.Spec := by
  intro n
  simp only [A100821, Nat.add_sub_cancel]

end A100821

/-! ## A100821.P115697533211136597

`1-A100810(n+1)`
-/

namespace A100821.P115697533211136597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A100810 (n + 1)

end

end A100821.P115697533211136597

namespace A100821

/-- `1-A100810(n+1)` -/
def P115697533211136597.Spec : Prop :=
  ∀ n, P115697533211136597.a n = A100821 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P115697533211136597.correct : P115697533211136597.Spec := by
  intro n
  simp only [A100821, Nat.add_sub_cancel, A100821.P115697533211136597.a, A100821.P8316936517107752978.a, A062301, A062301.P7583159109600131455.a, A100810, A100810.P14849954687641833243.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A075526, A075526.P13453056913313804413.a, A008578, A008578.P3639467937083264764.a, A158611, A158611.P9275629407611603775.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A100821

/-! ## A100821.P17488619013058379388

`val(p?[a(n-1)+2]+2, p?[2*n+1])` with `a(0)=2, a(1)=3`
-/

namespace A100821.P17488619013058379388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 3] fun n f1 =>
  f1 (n - 1) + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 2) (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

end

end A100821.P17488619013058379388

namespace A100821

/-- `val(p?[a(n-1)+2]+2, p?[2*n+1])` -/
def P17488619013058379388.Spec : Prop :=
  ∀ n, (P17488619013058379388.a n : ℤ) = A100821 (n + 1)

end A100821

/-! ## A100821.P4884587532317183805

`val(p?[round(8*n/7)]+9, (p?[2*n+1]+7)/2)`
-/

namespace A100821.P4884587532317183805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 9).toNat (SequenceMachineLib.roundAway ((f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) + 7 : ℚ) / 2)).toNat

end

end A100821.P4884587532317183805

namespace A100821

/-- `val(p?[round(8*n/7)]+9, (p?[2*n+1]+7)/2)` -/
def P4884587532317183805.Spec : Prop :=
  ∀ n, (P4884587532317183805.a n : ℤ) = A100821 (n + 1)

end A100821

/-! ## A100821.P14011792854948843870

`floor((p?[2*n+1]-(p?[round(8*n/7)]+1))^(1-n))`
-/

namespace A100821.P14011792854948843870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) + 1) : ℚ) ^ (1 - (n : ℤ) : ℤ)⌋

end

end A100821.P14011792854948843870

namespace A100821

/-- `floor((p?[2*n+1]-(p?[round(8*n/7)]+1))^(1-n))` -/
def P14011792854948843870.Spec : Prop :=
  ∀ n, P14011792854948843870.a n = A100821 (n + 1)

end A100821

/-! ## A100821.P7672742329468782060

`round((p?[2*n+1]-(p?[round(8*n/7)]+1))^(1-n))`
-/

namespace A100821.P7672742329468782060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) + 1) : ℚ) ^ (1 - (n : ℤ) : ℤ))

end

end A100821.P7672742329468782060

namespace A100821

/-- `round((p?[2*n+1]-(p?[round(8*n/7)]+1))^(1-n))` -/
def P7672742329468782060.Spec : Prop :=
  ∀ n, P7672742329468782060.a n = A100821 (n + 1)

end A100821

/-! ## A100821.P5783521018648958672

`(1-floor((p?[2*n+1]-3)/(p?[round(8*n/7)]+1)))%(n+1)`
-/

namespace A100821.P5783521018648958672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (1 - ⌊((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 3 : ℚ) / (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) + 1 : ℚ)⌋) (n + 1 : ℤ)

end

end A100821.P5783521018648958672

namespace A100821

/-- `(1-floor((p?[2*n+1]-3)/(p?[round(8*n/7)]+1)))%(n+1)` -/
def P5783521018648958672.Spec : Prop :=
  ∀ n, P5783521018648958672.a n = A100821 (n + 1)

end A100821

/-! ## A100821.P13698718315565481724

`char[A155752(n+1)]`
-/

namespace A100821.P13698718315565481724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A100821.P13698718315565481724

namespace A100821

/-- `char[A155752(n+1)]` -/
def P13698718315565481724.Spec : Prop :=
  ∀ n, (P13698718315565481724.a n : ℤ) = A100821 (n + 1)

end A100821

/-! ## A100821.P931251691863865889

`val(A087458(n+1), 2)`
-/

namespace A100821.P931251691863865889
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A087458 (n + 1)).toNat 2

end

end A100821.P931251691863865889

namespace A100821

/-- `val(A087458(n+1), 2)` -/
def P931251691863865889.Spec : Prop :=
  ∀ n, (P931251691863865889.a n : ℤ) = A100821 (n + 1)

end A100821

/-! ## A100821.P6078387155837366747

`val(A163981(n+1), 2)`
-/

namespace A100821.P6078387155837366747
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A163981 (n + 1)).toNat 2

end

end A100821.P6078387155837366747

namespace A100821

/-- `val(A163981(n+1), 2)` -/
def P6078387155837366747.Spec : Prop :=
  ∀ n, (P6078387155837366747.a n : ℤ) = A100821 (n + 1)

end A100821

/-! ## A100821.P7489312683924417857

`val(A082910(n+1), 3)`
-/

namespace A100821.P7489312683924417857
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A082910 (n + 1)).toNat 3

end

end A100821.P7489312683924417857

namespace A100821

/-- `val(A082910(n+1), 3)` -/
def P7489312683924417857.Spec : Prop :=
  ∀ n, (P7489312683924417857.a n : ℤ) = A100821 (n + 1)

end A100821

/-! ## A100821.P4356565547848429399

`C(2, A049234(n+1))`
-/

namespace A100821.P4356565547848429399
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A049234 (n + 1)).toNat

end

end A100821.P4356565547848429399

namespace A100821

/-- `C(2, A049234(n+1))` -/
def P4356565547848429399.Spec : Prop :=
  ∀ n, (P4356565547848429399.a n : ℤ) = A100821 (n + 1)

end A100821

/-! ## A100821.P4345970155602453396

`C(n, A345366(n+1))`
-/

namespace A100821.P4345970155602453396
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (A345366 (n + 1)).toNat

end

end A100821.P4345970155602453396

namespace A100821

/-- `C(n, A345366(n+1))` -/
def P4345970155602453396.Spec : Prop :=
  ∀ n, (P4345970155602453396.a n : ℤ) = A100821 (n + 1)

end A100821

/-! ## A100821.P14942731357330886928

`char[∑[A242767(n+2)]]`
-/

namespace A100821.P14942731357330886928
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242767 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A100821.P14942731357330886928

namespace A100821

/-- `char[∑[A242767(n+2)]]` -/
def P14942731357330886928.Spec : Prop :=
  ∀ n, (P14942731357330886928.a n : ℤ) = A100821 (n + 1)

end A100821

/-! ## A100821.P12861450839903645866

`Δ[fp[A029707(n+1)]]`
-/

namespace A100821.P12861450839903645866
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029707 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A100821.P12861450839903645866

namespace A100821

/-- `Δ[fp[A029707(n+1)]]` -/
def P12861450839903645866.Spec : Prop :=
  ∀ n, P12861450839903645866.a n = A100821 (n + 1)

end A100821

/-! ## A100821.P17065494352957619466

`floor(1/A074927(n+1))`
-/

namespace A100821.P17065494352957619466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A074927 (n + 1) : ℚ)⌋

end

end A100821.P17065494352957619466

namespace A100821

/-- `floor(1/A074927(n+1))` -/
def P17065494352957619466.Spec : Prop :=
  ∀ n, P17065494352957619466.a n = A100821 (n + 1)

end A100821

/-! ## A100821.P4517403848455273397

`val(A147966(n+1), n+2)`
-/

namespace A100821.P4517403848455273397
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A147966 (n + 1)).toNat (n + 2)

end

end A100821.P4517403848455273397

namespace A100821

/-- `val(A147966(n+1), n+2)` -/
def P4517403848455273397.Spec : Prop :=
  ∀ n, (P4517403848455273397.a n : ℤ) = A100821 (n + 1)

end A100821

/-! ## A100821.P14317825035186589636

`val(A123128(n+1), n+3)`
-/

namespace A100821.P14317825035186589636
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A123128 (n + 1)).toNat (n + 3)

end

end A100821.P14317825035186589636

namespace A100821

/-- `val(A123128(n+1), n+3)` -/
def P14317825035186589636.Spec : Prop :=
  ∀ n, (P14317825035186589636.a n : ℤ) = A100821 (n + 1)

end A100821

/-! ## A100821.P13065898526583838308

`A010051(A001223(n+1))`
-/

namespace A100821.P13065898526583838308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A001223 (n + 1)).toNat

end

end A100821.P13065898526583838308

namespace A100821

/-- `A010051(A001223(n+1))` -/
def P13065898526583838308.Spec : Prop :=
  ∀ n, P13065898526583838308.a n = A100821 (n + 1)

end A100821

/-! ## A100821.P17905182591138595151

`A007949(A082910(n+1))`
-/

namespace A100821.P17905182591138595151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (A082910 (n + 1)).toNat

end

end A100821.P17905182591138595151

namespace A100821

/-- `A007949(A082910(n+1))` -/
def P17905182591138595151.Spec : Prop :=
  ∀ n, P17905182591138595151.a n = A100821 (n + 1)

end A100821

/-!
# A100822: Triangle read by rows: T(n,k) is the number of deco polyominoes of height n with k cells in the first column. (A deco polyomino is a directed column-convex polyomino in which the height, measured along the diagonal, is attained only in the last column).

The programs for A100822, there is no canonical definition to state claims against.
-/

/-! ## A100822.P8163747832621646873

`A054115(1+n)`
-/

namespace A100822.P8163747832621646873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054115 (1 + n)

end

end A100822.P8163747832621646873

/-! ## A100822.P7032371873553468041

`abs(Δ[-∑[A054115(n)]])`
-/

namespace A100822.P7032371873553468041
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054115 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A100822.P7032371873553468041

/-!
# A100823: G.f.: Product_{k>0} (1+x^k)/((1-x^k)*(1+x^(3k))*(1+x^(5k))).

The programs for A100823, there is no canonical definition to state claims against.
-/

/-! ## A100823.P11921445619841549133

`A102346(n)-A178489(A184955(n))`
-/

namespace A100823.P11921445619841549133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102346 n - A178489 (A184955 n).toNat

end

end A100823.P11921445619841549133

/-! ## A100823.P15516235836771637458

`A102346(n)-A025466(A069646(n))`
-/

namespace A100823.P15516235836771637458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102346 n - A025466 (A069646 n).toNat

end

end A100823.P15516235836771637458

/-! ## A100823.P9998945681909414200

`A102346(n)-A185284(A020742(n))`
-/

namespace A100823.P9998945681909414200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102346 n - A185284 (A020742 n).toNat

end

end A100823.P9998945681909414200

/-! ## A100823.P4835470339305757793

`A102346(n)-A185284(A022819(n))`
-/

namespace A100823.P4835470339305757793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102346 n - A185284 (A022819 n).toNat

end

end A100823.P4835470339305757793

/-! ## A100823.P1565006402310700005

`A102346(n)+A030201(A211924(n+1))`
-/

namespace A100823.P1565006402310700005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102346 n + A030201 (A211924 (n + 1)).toNat

end

end A100823.P1565006402310700005

/-!
# A100824: Number of partitions of n with at most one odd part.

The programs for A100824, there is no canonical definition to state claims against.
-/

/-! ## A100824.P8070623776789096493

`Δ[A014153(A004526(n))-A035363(n)]`
-/

namespace A100824.P8070623776789096493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014153 (A004526 n).toNat - A035363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100824.P8070623776789096493

/-! ## A100824.P5464535229017093991

`A035363(n)+∑[A035363(n)]*A000035(n)`
-/

namespace A100824.P5464535229017093991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n + (∑ j ∈ Finset.range (n + 1), f1 j) * A000035 n

end

end A100824.P5464535229017093991

/-! ## A100824.P14111172291090053007

`A035363(n)+A025065(n)%A025065(n+1)`
-/

namespace A100824.P14111172291090053007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n + Int.tmod (A025065 n) (A025065 (n + 1))

end

end A100824.P14111172291090053007

/-! ## A100824.P9339567189497290605

`A054225(A110611(n+1)-A049778(n+1))`
-/

namespace A100824.P9339567189497290605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054225 (A110611 (n + 1) - A049778 (n + 1)).toNat

end

end A100824.P9339567189497290605

/-! ## A100824.P6636267711359374433

`A201376(A114220(n+1))`
-/

namespace A100824.P6636267711359374433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201376 (A114220 (n + 1)).toNat

end

end A100824.P6636267711359374433

/-! ## A100824.P2331016791379425032

`A054225(lt[A007318(n+1), 2])`
-/

namespace A100824.P2331016791379425032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054225 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A100824.P2331016791379425032

/-! ## A100824.P11850810838541561256

`A292508(A165157(n+1))`
-/

namespace A100824.P11850810838541561256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292508 (A165157 (n + 1)).toNat

end

end A100824.P11850810838541561256

/-! ## A100824.P8642061176051767491

`A346426(C(∑[n%2], 2)+n)`
-/

namespace A100824.P8642061176051767491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346426 (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 + n)

end

end A100824.P8642061176051767491

/-! ## A100824.P3060428039946448096

`A103919(∑[n]+n%2)`
-/

namespace A100824.P3060428039946448096
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103919 (∑ j ∈ Finset.range (n + 1), f1 j + n % 2)

end

end A100824.P3060428039946448096

/-! ## A100824.P4595126502757090140

`A349149(xor(1, n+1))`
-/

namespace A100824.P4595126502757090140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349149 (Nat.xor 1 (n + 1))

end

end A100824.P4595126502757090140

/-!
# A100826: a(1) = 1; a(n+1) = gcd(n,a(n))-th smallest positive integer not already in the sequence.

The programs for A100826, there is no canonical definition to state claims against.
-/

/-! ## A100826.P15441588361460286979

`fo[A100834(n+1)-1]+1`
-/

namespace A100826.P15441588361460286979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100834 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A100826.P15441588361460286979

/-!
# A100827: Highly cototient numbers: records for a(n) in A063741.

The programs for A100827, there is no canonical definition to state claims against.
-/

/-! ## A100827.P18300390456094847467

`abs(1-A063741(A101373(n+1)))+1`
-/

namespace A100827.P18300390456094847467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A063741 (A101373 (n + 1)).toNat| + 1

end

end A100827.P18300390456094847467

/-! ## A100827.P12561007714094311080

`A063741(A101373(n%a(n-1)+1))` with `a(0)=2`
-/

namespace A100827.P12561007714094311080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A063741 (A101373 (Int.tmod (n : ℤ) (a (n - 1)) + 1).toNat).toNat

end

end A100827.P12561007714094311080

/-! ## A100827.P17151235665835719621

`A063741(A101373(1+n))+A000038(n)`
-/

namespace A100827.P17151235665835719621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063741 (A101373 (1 + n)).toNat + A000038 n

end

end A100827.P17151235665835719621

/-! ## A100827.P5322952571317881684

`A063741(A101373(n+1))+1-A158388(n)`
-/

namespace A100827.P5322952571317881684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063741 (A101373 (n + 1)).toNat + (1 - A158388 n)

end

end A100827.P5322952571317881684

/-! ## A100827.P7757823605559969922

`A063741(A101373(n+1))+2*A000007(n)`
-/

namespace A100827.P7757823605559969922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063741 (A101373 (n + 1)).toNat + 2 * A000007 n

end

end A100827.P7757823605559969922

/-! ## A100827.P7206357141202960549

`A063741(A101373(n+1))+2*A151878(n)`
-/

namespace A100827.P7206357141202960549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063741 (A101373 (n + 1)).toNat + 2 * A151878 n

end

end A100827.P7206357141202960549

/-! ## A100827.P17328201310293956836

`A063741(A101373(n+1))+4-A040002(n)`
-/

namespace A100827.P17328201310293956836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063741 (A101373 (n + 1)).toNat + (4 - A040002 n)

end

end A100827.P17328201310293956836

/-! ## A100827.P17506318046775516605

`A063741(A101373(n+1))+A000122(n²+1)`
-/

namespace A100827.P17506318046775516605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063741 (A101373 (n + 1)).toNat + A000122 (n ^ 2 + 1)

end

end A100827.P17506318046775516605

/-! ## A100827.P1151023904225121825

`A063741(A101373(n+1))+A048298(n²+2)`
-/

namespace A100827.P1151023904225121825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063741 (A101373 (n + 1)).toNat + A048298 (n ^ 2 + 2)

end

end A100827.P1151023904225121825

/-! ## A100827.P4876081598984872582

`A063741(A101373(n+1))+A007494(A151878(n))`
-/

namespace A100827.P4876081598984872582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063741 (A101373 (n + 1)).toNat + A007494 (A151878 n).toNat

end

end A100827.P4876081598984872582

/-!
# A100828: Expansion of (1+2*x-2*x^3-3*x^2)/((x-1)*(x+1)*(x^2+2*x-1)).

The programs for A100828, the canonical program `A100828.P408839149086892561` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100828 has offset 0).

The definition of A100828 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x-3x^2-2x^3)/(1-2x-2x^2+2x^3+x^4))` (program `A100828.P408839149086892561`, by `A100828.P408839149086892561.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100828.P408839149086892561

`ogf((1+2x-3x^2-2x^3)/(1-2x-2x^2+2x^3+x^4))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100828

/-- `ogf((1+2x-3x^2-2x^3)/(1-2x-2x^2+2x^3+x^4))` -/
def P408839149086892561.Spec : Prop :=
  ∀ n, P408839149086892561.a n = A100828 n

theorem P408839149086892561.correct : P408839149086892561.Spec := by
  intro n
  simp only [A100828]

end A100828

/-! ## A100828.P14645154693349906794

`2*a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=7, a(3)=18`
-/

namespace A100828.P14645154693349906794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 7, 18] fun n a =>
  2 * a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4)

end

end A100828.P14645154693349906794

namespace A100828

/-- `2*a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)` -/
def P14645154693349906794.Spec : Prop :=
  ∀ n, P14645154693349906794.a n = A100828 n

/-- Found by the tactic `generating_function`. -/
theorem P14645154693349906794.correct : P14645154693349906794.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100828, Nat.add_sub_cancel, A100828.P14645154693349906794.a, A100828.P408839149086892561.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100828

/-! ## A100828.P9701175739640862559

`a(n-2)+2*(a(n-1)-a(n-2)%2)` with `a(0)=1, a(1)=4`
-/

namespace A100828.P9701175739640862559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 2) + 2 * (a (n - 1) - Int.tmod (a (n - 2)) 2)

end

end A100828.P9701175739640862559

namespace A100828

/-- `a(n-2)+2*(a(n-1)-a(n-2)%2)` -/
def P9701175739640862559.Spec : Prop :=
  ∀ n, P9701175739640862559.a n = A100828 n

end A100828

/-! ## A100828.P11540478653876430981

`A078057(n)+n%2`
-/

namespace A100828.P11540478653876430981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078057 n + ((n % 2 : ℕ) : ℤ)

end

end A100828.P11540478653876430981

namespace A100828

/-- `A078057(n)+n%2` -/
def P11540478653876430981.Spec : Prop :=
  ∀ n, P11540478653876430981.a n = A100828 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11540478653876430981.correct : P11540478653876430981.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100828] [A100828.P11540478653876430981.a, A100828.P408839149086892561.a] [A078057, A078057.P11711622473166393026.a]

end A100828

/-! ## A100828.P7210834787832750202

`A001333(n+1)+and(1, n)`
-/

namespace A100828.P7210834787832750202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 1) + (Nat.land 1 n : ℤ)

end

end A100828.P7210834787832750202

namespace A100828

/-- `A001333(n+1)+and(1, n)` -/
def P7210834787832750202.Spec : Prop :=
  ∀ n, P7210834787832750202.a n = A100828 n

end A100828

/-! ## A100828.P13233682244489484674

`Δ[floor(n/2)]+∑[A052542(n)]`
-/

namespace A100828.P13233682244489484674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052542 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A100828.P13233682244489484674

namespace A100828

/-- `Δ[floor(n/2)]+∑[A052542(n)]` -/
def P13233682244489484674.Spec : Prop :=
  ∀ n, P13233682244489484674.a n = A100828 n

end A100828

/-! ## A100828.P10188340391517370658

`A082766(2*(n+1))+and(1, n)`
-/

namespace A100828.P10188340391517370658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082766 (2 * (n + 1)) + (Nat.land 1 n : ℤ)

end

end A100828.P10188340391517370658

namespace A100828

/-- `A082766(2*(n+1))+and(1, n)` -/
def P10188340391517370658.Spec : Prop :=
  ∀ n, P10188340391517370658.a n = A100828 n

end A100828

/-! ## A100828.P6579737759860962994

`A155046(2*n+1)+and(1, n)`
-/

namespace A100828.P6579737759860962994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155046 (2 * n + 1) + (Nat.land 1 n : ℤ)

end

end A100828.P6579737759860962994

namespace A100828

/-- `A155046(2*n+1)+and(1, n)` -/
def P6579737759860962994.Spec : Prop :=
  ∀ n, P6579737759860962994.a n = A100828 n

end A100828

/-! ## A100828.P9029088470272183668

`A078057(n)+A000035(n)`
-/

namespace A100828.P9029088470272183668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078057 n + A000035 n

end

end A100828.P9029088470272183668

namespace A100828

/-- `A078057(n)+A000035(n)` -/
def P9029088470272183668.Spec : Prop :=
  ∀ n, P9029088470272183668.a n = A100828 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9029088470272183668.correct : P9029088470272183668.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100828] [A100828.P9029088470272183668.a, A100828.P408839149086892561.a] [A000035, A000035.P2023072528413494694.a, A078057, A078057.P11711622473166393026.a]

end A100828

/-! ## A100828.P16719384870720275857

`A113224(n)+A010673(n)`
-/

namespace A100828.P16719384870720275857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113224 n + A010673 n

end

end A100828.P16719384870720275857

namespace A100828

/-- `A113224(n)+A010673(n)` -/
def P16719384870720275857.Spec : Prop :=
  ∀ n, P16719384870720275857.a n = A100828 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16719384870720275857.correct : P16719384870720275857.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A100828] [A100828.P16719384870720275857.a, A100828.P408839149086892561.a] [A010673, A010673.P315411129155871031.a, A113224, A113224.P17804576340316238589.a, A000035, A000035.P2023072528413494694.a, A001333, A001333.P7655660048620087713.a]

end A100828

/-! ## A100828.P7928805593802673940

`A109522(n)+A106515(n)`
-/

namespace A100828.P7928805593802673940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109522 n + A106515 n

end

end A100828.P7928805593802673940

namespace A100828

/-- `A109522(n)+A106515(n)` -/
def P7928805593802673940.Spec : Prop :=
  ∀ n, P7928805593802673940.a n = A100828 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7928805593802673940.correct : P7928805593802673940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100828] [A100828.P7928805593802673940.a, A100828.P408839149086892561.a] [A106515, A106515.P4816817730149337077.a, A109522, A109522.P11227030013933118010.a]

end A100828

/-! ## A100828.P13292368971638173720

`A113282(n)-A101455(n)`
-/

namespace A100828.P13292368971638173720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113282 n - A101455 n

end

end A100828.P13292368971638173720

namespace A100828

/-- `A113282(n)-A101455(n)` -/
def P13292368971638173720.Spec : Prop :=
  ∀ n, P13292368971638173720.a n = A100828 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13292368971638173720.correct : P13292368971638173720.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100828, Nat.add_sub_cancel, A100828.P13292368971638173720.a, A100828.P408839149086892561.a, A101455, A101455.P5149011412417872844.a, A113282, A113282.P5188912554997719872.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 2, -3, -2] [1, -2, -2, 2, 1] [1, 0, 0, 0, -1] [1, -2, -2, 2, 0, 2, 2, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 3, -5, -5, 3, 1, 1, 1] [1, -2, -2, 2, 0, 2, 2, -2, -1] [1] [1, -2, -2, 2, 0, 2, 2, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 0, -1] [1, 0, 0, 0, -1] [1, -2, -2, 2, 1] [1, -2, -2, 2, 0, 2, 2, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100828

/-! ## A100828.P12627131763848557920

`A182780(n)-A059841(n)`
-/

namespace A100828.P12627131763848557920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182780 n - A059841 n

end

end A100828.P12627131763848557920

namespace A100828

/-- `A182780(n)-A059841(n)` -/
def P12627131763848557920.Spec : Prop :=
  ∀ n, P12627131763848557920.a n = A100828 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12627131763848557920.correct : P12627131763848557920.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100828] [A100828.P12627131763848557920.a, A100828.P408839149086892561.a] [A059841, A059841.P7264174615531153985.a, A182780, A182780.P10178326781014421717.a]

end A100828

/-! ## A100828.P15542523731448213800

`xor(A109718(n), A113282(n))`
-/

namespace A100828.P15542523731448213800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A109718 n) (A113282 n)

end

end A100828.P15542523731448213800

namespace A100828

/-- `xor(A109718(n), A113282(n))` -/
def P15542523731448213800.Spec : Prop :=
  ∀ n, P15542523731448213800.a n = A100828 n

end A100828

/-! ## A100828.P17284565768782715892

`A078057(n)+Δ[A004526(n)]`
-/

namespace A100828.P17284565768782715892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078057 n + (f1 (n + 1) - f1 n)

end

end A100828.P17284565768782715892

namespace A100828

/-- `A078057(n)+Δ[A004526(n)]` -/
def P17284565768782715892.Spec : Prop :=
  ∀ n, P17284565768782715892.a n = A100828 n

end A100828

/-! ## A100828.P17230361787760471368

`A078057(n)+Δ[A008619(n)]`
-/

namespace A100828.P17230361787760471368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078057 n + (f1 (n + 1) - f1 n)

end

end A100828.P17230361787760471368

namespace A100828

/-- `A078057(n)+Δ[A008619(n)]` -/
def P17230361787760471368.Spec : Prop :=
  ∀ n, P17230361787760471368.a n = A100828 n

end A100828

/-! ## A100828.P2707499406960763759

`A001333(n+1)+A000035(n)`
-/

namespace A100828.P2707499406960763759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 1) + A000035 n

end

end A100828.P2707499406960763759

namespace A100828

/-- `A001333(n+1)+A000035(n)` -/
def P2707499406960763759.Spec : Prop :=
  ∀ n, P2707499406960763759.a n = A100828 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2707499406960763759.correct : P2707499406960763759.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100828] [A100828.P2707499406960763759.a, A100828.P408839149086892561.a] [A000035, A000035.P2023072528413494694.a, A001333, A001333.P7655660048620087713.a]

end A100828

/-! ## A100828.P6570368333592787597

`A097075(n+1)+A024537(n)`
-/

namespace A100828.P6570368333592787597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097075 (n + 1) + A024537 n

end

end A100828.P6570368333592787597

namespace A100828

/-- `A097075(n+1)+A024537(n)` -/
def P6570368333592787597.Spec : Prop :=
  ∀ n, P6570368333592787597.a n = A100828 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6570368333592787597.correct : P6570368333592787597.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100828] [A100828.P6570368333592787597.a, A100828.P408839149086892561.a] [A024537, A024537.P13996438915032775300.a, A097075, A097075.P6915232925121740084.a]

end A100828

/-! ## A100828.P3711029388447174621

`A078057(n)+A059841(n+1)`
-/

namespace A100828.P3711029388447174621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078057 n + A059841 (n + 1)

end

end A100828.P3711029388447174621

namespace A100828

/-- `A078057(n)+A059841(n+1)` -/
def P3711029388447174621.Spec : Prop :=
  ∀ n, P3711029388447174621.a n = A100828 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3711029388447174621.correct : P3711029388447174621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100828] [A100828.P3711029388447174621.a, A100828.P408839149086892561.a] [A059841, A059841.P7264174615531153985.a, A078057, A078057.P11711622473166393026.a]

end A100828

/-! ## A100828.P12605515061517222784

`A000034(n)+A078057(n)-1`
-/

namespace A100828.P12605515061517222784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n + (A078057 n - 1)

end

end A100828.P12605515061517222784

namespace A100828

/-- `A000034(n)+A078057(n)-1` -/
def P12605515061517222784.Spec : Prop :=
  ∀ n, P12605515061517222784.a n = A100828 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P12605515061517222784.correct : P12605515061517222784.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A100828] [A100828.P12605515061517222784.a, A100828.P408839149086892561.a] [A000034, A000034.P10773112074177680709.a, A078057, A078057.P11711622473166393026.a]

end A100828

/-!
# A100829: Numbers that are a sum of two nonzero squares and not divisible by 17.

The programs for A100829, the canonical program `A100829.P18026693143017884367` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100829 has offset 1).

The definition of A100829 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9279 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100829.P18026693143017884367

`A000404(eq[1, gcd(17, A000404(n+1))]+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A100829

/-- `A000404(eq[1, gcd(17, A000404(n+1))]+1)` -/
def P18026693143017884367.Spec : Prop :=
  ∀ n, P18026693143017884367.a n = A100829 (n + 1)

theorem P18026693143017884367.correct : P18026693143017884367.Spec := by
  intro n
  simp only [A100829, Nat.add_sub_cancel]

end A100829

/-! ## A100829.P13644623702737719178

`∩[A000404(1+n), A160543(n+1)]`
-/

namespace A100829.P13644623702737719178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160543 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100829.P13644623702737719178

namespace A100829

/-- `∩[A000404(1+n), A160543(n+1)]` -/
def P13644623702737719178.Spec : Prop :=
  ∀ n, (P13644623702737719178.a n : ℤ) = A100829 (n + 1)

end A100829

/-! ## A100829.P1417795658640186978

`record[A106618(A000404(n+1))]`
-/

namespace A100829.P1417795658640186978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106618 (A000404 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100829.P1417795658640186978

namespace A100829

/-- `record[A106618(A000404(n+1))]` -/
def P1417795658640186978.Spec : Prop :=
  ∀ n, P1417795658640186978.a n = A100829 (n + 1)

end A100829

/-! ## A100829.P7902930386799959192

`record[A106618(sqrt(A135784(n+1)))]`
-/

namespace A100829.P7902930386799959192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106618 (SequenceMachineLib.roundAway (Real.sqrt (A135784 (n + 1) : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100829.P7902930386799959192

namespace A100829

/-- `record[A106618(sqrt(A135784(n+1)))]` -/
def P7902930386799959192.Spec : Prop :=
  ∀ n, P7902930386799959192.a n = A100829 (n + 1)

end A100829

/-!
# A100830: Smallest number with same digital root as n but distinct from n and all earlier occurrences.

The programs for A100830, the canonical program `A100830.P13106035716542985707` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100830 has offset 1).

The definition of A100830 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100830.P13106035716542985707

`n+1+9*(-1)^floor(n/9)`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100830

/-- `n+1+9*(-1)^floor(n/9)` -/
def P13106035716542985707.Spec : Prop :=
  ∀ n, P13106035716542985707.a n = (A100830 (n + 1) : ℚ)

end A100830

/-! ## A100830.P3161075152733158903

`ogf((10-9x-8x^9+9x^10)/(1-2x+x^2+x^9-2x^10+x^11))`
-/

namespace A100830.P3161075152733158903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, -9, 0, 0, 0, 0, 0, 0, 0, -8, 9] [1, -2, 1, 0, 0, 0, 0, 0, 0, 1, -2, 1] n

end

end A100830.P3161075152733158903

namespace A100830

/-- `ogf((10-9x-8x^9+9x^10)/(1-2x+x^2+x^9-2x^10+x^11))` -/
def P3161075152733158903.Spec : Prop :=
  ∀ n, P3161075152733158903.a n = A100830 (n + 1)

end A100830

/-!
# A100832: Amenable numbers: n such that there exists a multiset of integers (s(1), ..., s(n)) whose size, sum and product are all n.

The programs for A100832, the canonical program `A100832.P1023844840115298350` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100832 has offset 1).

The definition of A100832 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100832.P15714590257245128510

`ogf((1+4x+2x^2-3x^3)/(1-x-x^2+x^3))`
-/

namespace A100832.P15714590257245128510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 2, -3] [1, -1, -1, 1] n

end

end A100832.P15714590257245128510

namespace A100832

/-- `ogf((1+4x+2x^2-3x^3)/(1-x-x^2+x^3))` -/
def P15714590257245128510.Spec : Prop :=
  ∀ n, P15714590257245128510.a n = A100832 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15714590257245128510.correct : P15714590257245128510.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100832, Nat.add_sub_cancel, A100832.P15714590257245128510.a, A100832.P1023844840115298350.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A100832

/-! ## A100832.P1023844840115298350

`a(n-1)+a(n-2)-a(n-3)` with `a(0)=1, a(1)=5, a(2)=8, a(3)=9`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100832

/-- `a(n-1)+a(n-2)-a(n-3)` -/
def P1023844840115298350.Spec : Prop :=
  ∀ n, P1023844840115298350.a n = A100832 (n + 1)

theorem P1023844840115298350.correct : P1023844840115298350.Spec := by
  intro n
  simp only [A100832, Nat.add_sub_cancel]

end A100832

/-! ## A100832.P11028641994724477620

`record[C(4, and(3, n))+n]`
-/

namespace A100832.P11028641994724477620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 4 (Nat.land 3 n) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100832.P11028641994724477620

namespace A100832

/-- `record[C(4, and(3, n))+n]` -/
def P11028641994724477620.Spec : Prop :=
  ∀ n, (P11028641994724477620.a n : ℤ) = A100832 (n + 1)

end A100832

/-! ## A100832.P1149934507509707152

`comp[(2*n)%or(6, n)]`
-/

namespace A100832.P1149934507509707152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n % Nat.lor 6 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A100832.P1149934507509707152

namespace A100832

/-- `comp[(2*n)%or(6, n)]` -/
def P1149934507509707152.Spec : Prop :=
  ∀ n, (P1149934507509707152.a n : ℤ) = A100832 (n + 1)

end A100832

/-! ## A100832.P2465330680802274142

`4+a(n-2)` with `a(0)=1, a(1)=5, a(2)=8`
-/

namespace A100832.P2465330680802274142
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 8] fun n a =>
  4 + a (n - 2)

end

end A100832.P2465330680802274142

namespace A100832

/-- `4+a(n-2)` -/
def P2465330680802274142.Spec : Prop :=
  ∀ n, (P2465330680802274142.a n : ℤ) = A100832 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2465330680802274142.correct : P2465330680802274142.Spec := by
  sequence_tactic Tactics.keepers_merged [A100832] [A100832.P2465330680802274142.a, A100832.P1023844840115298350.a] []

end A100832

/-! ## A100832.P15928014431967378787

`comp[abs(or(2, n)-5)]+1`
-/

namespace A100832.P15928014431967378787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.lor 2 n : ℤ) - 5|

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A100832.P15928014431967378787

namespace A100832

/-- `comp[abs(or(2, n)-5)]+1` -/
def P15928014431967378787.Spec : Prop :=
  ∀ n, (P15928014431967378787.a n : ℤ) = A100832 (n + 1)

end A100832

/-! ## A100832.P4721089763644678729

`∑[4-a(n-1)]` with `a(0)=1, a(1)=4, a(2)=3`
-/

namespace A100832.P4721089763644678729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 3] fun n f1 =>
  4 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100832.P4721089763644678729

namespace A100832

/-- `∑[4-a(n-1)]` -/
def P4721089763644678729.Spec : Prop :=
  ∀ n, P4721089763644678729.a n = A100832 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4721089763644678729.correct : P4721089763644678729.Spec := by
  sequence_tactic Tactics.keepers_merged [A100832] [A100832.P4721089763644678729.f1, A100832.P4721089763644678729.a, A100832.P1023844840115298350.a] []

end A100832

/-! ## A100832.P8546439678409103636

`∑[gcd(3, a(gcd(2, n)))]` with `a(0)=1, a(1)=4, a(2)=3`
-/

namespace A100832.P8546439678409103636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 3] fun n f1 =>
  Nat.gcd 3 (f1 (Nat.gcd 2 n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100832.P8546439678409103636

namespace A100832

/-- `∑[gcd(3, a(gcd(2, n)))]` -/
def P8546439678409103636.Spec : Prop :=
  ∀ n, (P8546439678409103636.a n : ℤ) = A100832 (n + 1)

end A100832

/-! ## A100832.P10539628507002594501

`∑[∑[ogf((1+4x+2x^2-3x^3)/(1+x))]]`
-/

namespace A100832.P10539628507002594501
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 2, -3] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100832.P10539628507002594501

namespace A100832

/-- `∑[∑[ogf((1+4x+2x^2-3x^3)/(1+x))]]` -/
def P10539628507002594501.Spec : Prop :=
  ∀ n, P10539628507002594501.a n = A100832 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10539628507002594501.correct : P10539628507002594501.Spec := by
  sequence_tactic Tactics.keepers_merged [A100832] [A100832.P10539628507002594501.f2, A100832.P10539628507002594501.f1, A100832.P10539628507002594501.a, A100832.P1023844840115298350.a] []

end A100832

/-! ## A100832.P8830701107548711010

`2-xor(1, -a(n-1))` with `a(0)=1, a(1)=5`
-/

namespace A100832.P8830701107548711010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  2 - Int.xor 1 (-a (n - 1))

end

end A100832.P8830701107548711010

namespace A100832

/-- `2-xor(1, -a(n-1))` -/
def P8830701107548711010.Spec : Prop :=
  ∀ n, P8830701107548711010.a n = A100832 (n + 1)

end A100832

/-! ## A100832.P5329462073817114926

`3-or(2, -a(n-1))` with `a(0)=1, a(1)=5`
-/

namespace A100832.P5329462073817114926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  3 - Int.lor 2 (-a (n - 1))

end

end A100832.P5329462073817114926

namespace A100832

/-- `3-or(2, -a(n-1))` -/
def P5329462073817114926.Spec : Prop :=
  ∀ n, P5329462073817114926.a n = A100832 (n + 1)

end A100832

/-! ## A100832.P10811749184033499789

`∑{d}[n, C(2, #)]+2*n+1`
-/

namespace A100832.P10811749184033499789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Nat.choose 2 d + (2 * n + 1)

end

end A100832.P10811749184033499789

namespace A100832

/-- `∑{d}[n, C(2, #)]+2*n+1` -/
def P10811749184033499789.Spec : Prop :=
  ∀ n, (P10811749184033499789.a n : ℤ) = A100832 (n + 1)

end A100832

/-! ## A100832.P8462161532549293450

`runs[ceil(2*n/7)]+2*n`
-/

namespace A100832.P8462161532549293450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 * ((n : ℚ) / 7)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + 2 * n

end

end A100832.P8462161532549293450

namespace A100832

/-- `runs[ceil(2*n/7)]+2*n` -/
def P8462161532549293450.Spec : Prop :=
  ∀ n, (P8462161532549293450.a n : ℤ) = A100832 (n + 1)

end A100832

/-! ## A100832.P14018858227399056889

`6-xor(1, 4-a(n-1))` with `a(0)=1, a(1)=5`
-/

namespace A100832.P14018858227399056889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  6 - Int.xor 1 (4 - a (n - 1))

end

end A100832.P14018858227399056889

namespace A100832

/-- `6-xor(1, 4-a(n-1))` -/
def P14018858227399056889.Spec : Prop :=
  ∀ n, P14018858227399056889.a n = A100832 (n + 1)

end A100832

/-! ## A100832.P14495376932323865571

`4*n-(a(n-1)-5)` with `a(0)=1, a(1)=5`
-/

namespace A100832.P14495376932323865571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  (4 * n : ℤ) - (a (n - 1) - 5)

end

end A100832.P14495376932323865571

namespace A100832

/-- `4*n-(a(n-1)-5)` -/
def P14495376932323865571.Spec : Prop :=
  ∀ n, P14495376932323865571.a n = A100832 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14495376932323865571.correct : P14495376932323865571.Spec := by
  sequence_tactic Tactics.keepers_merged [A100832] [A100832.P14495376932323865571.a, A100832.P1023844840115298350.a] []

end A100832

/-! ## A100832.P18320053483546472243

`∑{d}[n, floor(2/#)]+2*n+1`
-/

namespace A100832.P18320053483546472243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌊2 / (d : ℚ)⌋ + (2 * n + 1 : ℤ)

end

end A100832.P18320053483546472243

namespace A100832

/-- `∑{d}[n, floor(2/#)]+2*n+1` -/
def P18320053483546472243.Spec : Prop :=
  ∀ n, P18320053483546472243.a n = A100832 (n + 1)

end A100832

/-! ## A100832.P1963916802654142028

`fp[(n-1)^and(1, n)]+n+1`
-/

namespace A100832.P1963916802654142028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ Nat.land 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + (n + 1)

end

end A100832.P1963916802654142028

namespace A100832

/-- `fp[(n-1)^and(1, n)]+n+1` -/
def P1963916802654142028.Spec : Prop :=
  ∀ n, (P1963916802654142028.a n : ℤ) = A100832 (n + 1)

end A100832

/-! ## A100832.P6678656513304016749

`fp[n-xor(n, n-1)]+n+1`
-/

namespace A100832.P6678656513304016749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.xor (n : ℤ) ((n : ℤ) - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + (n + 1)

end

end A100832.P6678656513304016749

namespace A100832

/-- `fp[n-xor(n, n-1)]+n+1` -/
def P6678656513304016749.Spec : Prop :=
  ∀ n, (P6678656513304016749.a n : ℤ) = A100832 (n + 1)

end A100832

/-! ## A100832.P6753859405462749753

`lt[n-2, (n-3)^and(3, 3-n)]`
-/

namespace A100832.P6753859405462749753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 3 : ℚ) ^ (Int.land 3 (3 - (n : ℤ)) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A100832.P6753859405462749753

namespace A100832

/-- `lt[n-2, (n-3)^and(3, 3-n)]` -/
def P6753859405462749753.Spec : Prop :=
  ∀ n, (P6753859405462749753.a n : ℤ) = A100832 (n + 1)

end A100832

/-!
# A100833: Smallest positive palindrome-free and squarefree sequence.

The programs for A100833, the canonical program `A100833.P7455259891722925989` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100833 has offset 1).

The definition of A100833 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100833.P7455259891722925989

`val(∑[(n%3)!], 2)+1`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100833

/-- `val(∑[(n%3)!], 2)+1` -/
def P7455259891722925989.Spec : Prop :=
  ∀ n, (P7455259891722925989.a n : ℤ) = A100833 (n + 1)

theorem P7455259891722925989.correct : P7455259891722925989.Spec := by
  intro n
  simp only [A100833, Nat.add_sub_cancel]

end A100833

/-! ## A100833.P6871534072298518546

`val(∑[gcd(3, n+1)+1], 2)`
-/

namespace A100833.P6871534072298518546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 3 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A100833.P6871534072298518546

namespace A100833

/-- `val(∑[gcd(3, n+1)+1], 2)` -/
def P6871534072298518546.Spec : Prop :=
  ∀ n, (P6871534072298518546.a n : ℤ) = A100833 (n + 1)

end A100833

/-! ## A100833.P6872330354696797127

`val(record[and(n+2, n-1)], 2)`
-/

namespace A100833.P6872330354696797127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 2 : ℤ) ((n : ℤ) - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat 2

end

end A100833.P6872330354696797127

namespace A100833

/-- `val(record[and(n+2, n-1)], 2)` -/
def P6872330354696797127.Spec : Prop :=
  ∀ n, (P6872330354696797127.a n : ℤ) = A100833 (n + 1)

end A100833

/-! ## A100833.P430151551749568240

`val(∑[floor(a(n-3))], 2)` with `a(0)=2, a(1)=2, a(2)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A100833.P430151551749568240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 4] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A100833.P430151551749568240

namespace A100833

/-- `val(∑[floor(a(n-3))], 2)` -/
def P430151551749568240.Spec : Prop :=
  ∀ n, (P430151551749568240.a n : ℤ) = A100833 (n + 1)

end A100833

/-! ## A100833.P8852951239729664304

`val(round(4*n/3)+1, 2)+1`
-/

namespace A100833.P8852951239729664304
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway (4 * ((n : ℚ) / 3)) + 1).toNat 2 + 1

end

end A100833.P8852951239729664304

namespace A100833

/-- `val(round(4*n/3)+1, 2)+1` -/
def P8852951239729664304.Spec : Prop :=
  ∀ n, (P8852951239729664304.a n : ℤ) = A100833 (n + 1)

end A100833

/-! ## A100833.P6773871857595984755

`val(∑[∑[ogf((2+2x+4x^2)/(1+x+x^2))]], 2)`
-/

namespace A100833.P6773871857595984755
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2, 4] [1, 1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j).toNat 2

end

end A100833.P6773871857595984755

namespace A100833

/-- `val(∑[∑[ogf((2+2x+4x^2)/(1+x+x^2))]], 2)` -/
def P6773871857595984755.Spec : Prop :=
  ∀ n, (P6773871857595984755.a n : ℤ) = A100833 (n + 1)

end A100833

/-! ## A100833.P6001342876235162951

`val(Δ[floor(∑[(2*n)²]/(n+1))], 2)`
-/

namespace A100833.P6001342876235162951
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / (n + 1 : ℚ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A100833.P6001342876235162951

namespace A100833

/-- `val(Δ[floor(∑[(2*n)²]/(n+1))], 2)` -/
def P6001342876235162951.Spec : Prop :=
  ∀ n, (P6001342876235162951.a n : ℤ) = A100833 (n + 1)

end A100833

/-! ## A100833.P17970475064128264847

`A001511(A006369(n)+1)`
-/

namespace A100833.P17970475064128264847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A006369 n + 1).toNat

end

end A100833.P17970475064128264847

namespace A100833

/-- `A001511(A006369(n)+1)` -/
def P17970475064128264847.Spec : Prop :=
  ∀ n, P17970475064128264847.a n = A100833 (n + 1)

end A100833

/-! ## A100833.P17396769855351106285

`A001511(round(4*n/3)+1)`
-/

namespace A100833.P17396769855351106285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (SequenceMachineLib.roundAway (4 * ((n : ℚ) / 3)) + 1).toNat

end

end A100833.P17396769855351106285

namespace A100833

/-- `A001511(round(4*n/3)+1)` -/
def P17396769855351106285.Spec : Prop :=
  ∀ n, P17396769855351106285.a n = A100833 (n + 1)

end A100833

/-! ## A100833.P16561458037186649094

`A007814(comp[4*n+2]+1)+1`
-/

namespace A100833.P16561458037186649094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1) + 1

end

end A100833.P16561458037186649094

namespace A100833

/-- `A007814(comp[4*n+2]+1)+1` -/
def P16561458037186649094.Spec : Prop :=
  ∀ n, P16561458037186649094.a n = A100833 (n + 1)

end A100833

/-! ## A100833.P2738470414124137687

`A089309(A047529(n+1))`
-/

namespace A100833.P2738470414124137687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 (A047529 (n + 1)).toNat

end

end A100833.P2738470414124137687

namespace A100833

/-- `A089309(A047529(n+1))` -/
def P2738470414124137687.Spec : Prop :=
  ∀ n, P2738470414124137687.a n = A100833 (n + 1)

end A100833

/-! ## A100833.P9726151105065020968

`A059129(A047234(n+1))`
-/

namespace A100833.P9726151105065020968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059129 (A047234 (n + 1)).toNat

end

end A100833.P9726151105065020968

namespace A100833

/-- `A059129(A047234(n+1))` -/
def P9726151105065020968.Spec : Prop :=
  ∀ n, P9726151105065020968.a n = A100833 (n + 1)

end A100833

/-! ## A100833.P16993070400092711416

`A059129(2*n)*A131534(n)`
-/

namespace A100833.P16993070400092711416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059129 (2 * n) * A131534 n

end

end A100833.P16993070400092711416

namespace A100833

/-- `A059129(2*n)*A131534(n)` -/
def P16993070400092711416.Spec : Prop :=
  ∀ n, P16993070400092711416.a n = A100833 (n + 1)

end A100833

/-! ## A100833.P16417255898062858559

`A059129(2*n)+A007814(A226122(n))`
-/

namespace A100833.P16417255898062858559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059129 (2 * n) + A007814 (A226122 n).toNat

end

end A100833.P16417255898062858559

namespace A100833

/-- `A059129(2*n)+A007814(A226122(n))` -/
def P16417255898062858559.Spec : Prop :=
  ∀ n, P16417255898062858559.a n = A100833 (n + 1)

end A100833

/-! ## A100833.P9146909097993912373

`A050603(A047395(n+1))`
-/

namespace A100833.P9146909097993912373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050603 (A047395 (n + 1)).toNat

end

end A100833.P9146909097993912373

namespace A100833

/-- `A050603(A047395(n+1))` -/
def P9146909097993912373.Spec : Prop :=
  ∀ n, P9146909097993912373.a n = A100833 (n + 1)

end A100833

/-! ## A100833.P13789010908637572298

`A050604(A047399(n+1))`
-/

namespace A100833.P13789010908637572298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050604 (A047399 (n + 1)).toNat

end

end A100833.P13789010908637572298

namespace A100833

/-- `A050604(A047399(n+1))` -/
def P13789010908637572298.Spec : Prop :=
  ∀ n, P13789010908637572298.a n = A100833 (n + 1)

end A100833

/-! ## A100833.P7054066573932628417

`A136480(A047531(n+1))`
-/

namespace A100833.P7054066573932628417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136480 (A047531 (n + 1)).toNat

end

end A100833.P7054066573932628417

namespace A100833

/-- `A136480(A047531(n+1))` -/
def P7054066573932628417.Spec : Prop :=
  ∀ n, P7054066573932628417.a n = A100833 (n + 1)

end A100833

/-! ## A100833.P5900495179060058015

`A228371(A047539(n+1))`
-/

namespace A100833.P5900495179060058015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228371 (A047539 (n + 1)).toNat

end

end A100833.P5900495179060058015

namespace A100833

/-- `A228371(A047539(n+1))` -/
def P5900495179060058015.Spec : Prop :=
  ∀ n, P5900495179060058015.a n = A100833 (n + 1)

end A100833

/-! ## A100833.P12131343117780049737

`A275019(A047413(n+1))`
-/

namespace A100833.P12131343117780049737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275019 (A047413 (n + 1)).toNat

end

end A100833.P12131343117780049737

namespace A100833

/-- `A275019(A047413(n+1))` -/
def P12131343117780049737.Spec : Prop :=
  ∀ n, P12131343117780049737.a n = A100833 (n + 1)

end A100833

/-! ## A100833.P8077933597568794550

`A067029(A047464(n+2))`
-/

namespace A100833.P8077933597568794550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (A047464 (n + 2)).toNat

end

end A100833.P8077933597568794550

namespace A100833

/-- `A067029(A047464(n+2))` -/
def P8077933597568794550.Spec : Prop :=
  ∀ n, P8077933597568794550.a n = A100833 (n + 1)

end A100833

/-!
# A100834: Index of first occurrence of n in A100826.

The programs for A100834, there is no canonical definition to state claims against.
-/

/-! ## A100834.P6199411850300582729

`fo[A100826(n+1)-1]+1`
-/

namespace A100834.P6199411850300582729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100826 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A100834.P6199411850300582729

/-!
# A100835: Number of partitions of n with at most 2 odd parts.

The programs for A100835, there is no canonical definition to state claims against.
-/

/-! ## A100835.P15709952887644775719

`A317141(A068911(n))`
-/

namespace A100835.P15709952887644775719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317141 (A068911 n).toNat

end

end A100835.P15709952887644775719

/-!
# A100836: a(n) is the smallest value k > 1 such that k^2 - 1 is divisible by n^2.

The programs for A100836, there is no canonical definition to state claims against.
-/

/-! ## A100836.P13950621722476755584

`ceil(sqrt(A067872(n+1))*(n+1))`
-/

namespace A100836.P13950621722476755584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A067872 (n + 1) : ℝ) * (n + 1 : ℝ)⌉

end

end A100836.P13950621722476755584

/-! ## A100836.P1823622268511306392

`A215653((1+n)²)`
-/

namespace A100836.P1823622268511306392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215653 ((1 + n) ^ 2)

end

end A100836.P1823622268511306392

/-! ## A100836.P2455744704341232962

`sqrt(A061369((1+n)²))`
-/

namespace A100836.P2455744704341232962
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A061369 ((1 + n) ^ 2) : ℝ)

end

end A100836.P2455744704341232962

/-! ## A100836.P9269437029652213219

`root(A061369((n+1)²), 2)`
-/

namespace A100836.P9269437029652213219
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A061369 ((n + 1) ^ 2) : ℝ) ^ (1 / (2 : ℝ))

end

end A100836.P9269437029652213219

/-! ## A100836.P11623922921718365969

`floor(A070667((n+1)²)+acot(n))`
-/

namespace A100836.P11623922921718365969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A070667 ((n + 1) ^ 2) : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

end

end A100836.P11623922921718365969

/-! ## A100836.P5258264125891518347

`A070667((abs(1-n)+2)*(n+1))`
-/

namespace A100836.P5258264125891518347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070667 ((|1 - (n : ℤ)| + 2) * (n + 1 : ℤ)).toNat

end

end A100836.P5258264125891518347

/-! ## A100836.P6743423956308489394

`ceil(sqrt((n+1)²*A076942((n+1)²)))`
-/

namespace A100836.P6743423956308489394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (((n + 1) ^ 2 : ℤ) * A076942 ((n + 1) ^ 2) : ℝ)⌉

end

end A100836.P6743423956308489394

/-! ## A100836.P16590082410082773828

`A254667(A070667((n+1)²))`
-/

namespace A100836.P16590082410082773828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254667 (A070667 ((n + 1) ^ 2)).toNat

end

end A100836.P16590082410082773828

/-! ## A100836.P12526363525011214031

`A070667((n+1)²)+A000007(n)`
-/

namespace A100836.P12526363525011214031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070667 ((n + 1) ^ 2) + A000007 n

end

end A100836.P12526363525011214031

/-! ## A100836.P4847464351999398431

`A070667((n+1)²)+A008574(n)%2`
-/

namespace A100836.P4847464351999398431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070667 ((n + 1) ^ 2) + Int.tmod (A008574 n) 2

end

end A100836.P4847464351999398431

/-! ## A100836.P6390489592796043579

`A070667((n+1)²)+A008683((n+1)²)`
-/

namespace A100836.P6390489592796043579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070667 ((n + 1) ^ 2) + A008683 ((n + 1) ^ 2)

end

end A100836.P6390489592796043579

/-! ## A100836.P15047661245696441566

`A070667((n+1)²)+2-A036453(n+1)`
-/

namespace A100836.P15047661245696441566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070667 ((n + 1) ^ 2) + (2 - A036453 (n + 1))

end

end A100836.P15047661245696441566

/-! ## A100836.P14124492737107142888

`A014963(4*n+2)*A070667((n+1)²)`
-/

namespace A100836.P14124492737107142888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (4 * n + 2) * A070667 ((n + 1) ^ 2)

end

end A100836.P14124492737107142888

/-! ## A100836.P11020544646666739636

`gcd(2, A000040(n+1))*A070667((n+1)²)`
-/

namespace A100836.P11020544646666739636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A000040 (n + 1)) : ℤ) * A070667 ((n + 1) ^ 2)

end

end A100836.P11020544646666739636

/-! ## A100836.P5387819650703101890

`lcm(A014963(A017317(n)), A070667((n+1)²))`
-/

namespace A100836.P5387819650703101890
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A014963 (A017317 n).toNat) (A070667 ((n + 1) ^ 2))

end

end A100836.P5387819650703101890

/-! ## A100836.P4979280870865728502

`A070667((n+1)²)+A065033(A005843(n))-n`
-/

namespace A100836.P4979280870865728502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070667 ((n + 1) ^ 2) + (A065033 (A005843 n).toNat - (n : ℤ))

end

end A100836.P4979280870865728502

/-! ## A100836.P10772370514681020901

`A001511(record[A000010(n+1)+1])*A070667((n+1)²)`
-/

namespace A100836.P10772370514681020901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat * A070667 ((n + 1) ^ 2)

end

end A100836.P10772370514681020901

/-!
# A100837: Numbers k such that k^k + 4 is prime.

The programs for A100837, there is no canonical definition to state claims against.
-/

/-! ## A100837.P7168858651685041617

`A098742(n)+n*A064300(n)`
-/

namespace A100837.P7168858651685041617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098742 n + (n : ℤ) * A064300 n

end

end A100837.P7168858651685041617

/-!
# A100843: a(n) = F(P(n)) where P(n) is the unrestricted partition number of n and F(n) is the Fibonacci number.

The programs for A100843, there is no canonical definition to state claims against.
-/

/-! ## A100843.P16388659146257583725

`A000045(A000041(n+1))`
-/

namespace A100843.P16388659146257583725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A000041 (n + 1)).toNat

end

end A100843.P16388659146257583725

/-! ## A100843.P12539637034875778239

`A000045(Δ[A000070(n)])`
-/

namespace A100843.P12539637034875778239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (f1 (n + 1) - f1 n).toNat

end

end A100843.P12539637034875778239

/-! ## A100843.P229715598086353840

`A059974(A058697(n+1))`
-/

namespace A100843.P229715598086353840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059974 (A058697 (n + 1)).toNat

end

end A100843.P229715598086353840

/-! ## A100843.P5425985387330167741

`A053602(A139582(n+1))`
-/

namespace A100843.P5425985387330167741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (A139582 (n + 1)).toNat

end

end A100843.P5425985387330167741

/-! ## A100843.P1963311253489476696

`A212804(A052810(n+1))`
-/

namespace A100843.P1963311253489476696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (A052810 (n + 1)).toNat

end

end A100843.P1963311253489476696

/-!
# A100845: a(n) = L(P(n)), where P = A000041 (partition numbers) and L = A000032 (Lucas numbers).

The programs for A100845, there is no canonical definition to state claims against.
-/

/-! ## A100845.P16194694269505543952

`A000032(A000041(n))`
-/

namespace A100845.P16194694269505543952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (A000041 n).toNat

end

end A100845.P16194694269505543952

/-! ## A100845.P11177122012693214257

`A115339(A139582(n))`
-/

namespace A100845.P11177122012693214257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115339 (A139582 n).toNat

end

end A100845.P11177122012693214257

/-! ## A100845.P8706255448615469231

`A000204(A000041(2*n-n))`
-/

namespace A100845.P8706255448615469231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (A000041 (2 * n - n)).toNat

end

end A100845.P8706255448615469231

/-! ## A100845.P18295001613767410666

`A280689(A299474(n))`
-/

namespace A100845.P18295001613767410666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280689 (A299474 n).toNat

end

end A100845.P18295001613767410666

/-! ## A100845.P2408384599065960178

`A059779(A086737(n))`
-/

namespace A100845.P2408384599065960178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059779 (A086737 n).toNat

end

end A100845.P2408384599065960178

/-!
# A100846: Concatenate (1,n,n,1).

The programs for A100846, the canonical program `A100846.P7539906209974408570` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100846 has offset 0).

The definition of A100846 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100846.P7539906209974408570

`1+10^(2*A055642(n)+1)+n*(10+10^(1+A055642(n)))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A100846

/-- `1+10^(2*A055642(n)+1)+n*(10+10^(1+A055642(n)))` -/
def P7539906209974408570.Spec : Prop :=
  ∀ n, P7539906209974408570.a n = (A100846 n : ℚ)

end A100846

/-! ## A100846.P6498916527310286342

`A100896(n)+A100897(n)-A102484(n+1)`
-/

namespace A100846.P6498916527310286342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100896 n + (A100897 n - A102484 (n + 1))

end

end A100846.P6498916527310286342

namespace A100846

/-- `A100896(n)+A100897(n)-A102484(n+1)` -/
def P6498916527310286342.Spec : Prop :=
  ∀ n, P6498916527310286342.a n = A100846 n

end A100846

/-!
# A100847: Number of partitions of 2n in which each odd part has even multiplicity and each even part has odd multiplicity.

The programs for A100847, there is no canonical definition to state claims against.
-/

/-! ## A100847.P2819613507199799691

`A345162(3*n+1)+A133872(A014138(n))`
-/

namespace A100847.P2819613507199799691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345162 (3 * n + 1) + A133872 (A014138 n).toNat

end

end A100847.P2819613507199799691

/-! ## A100847.P3291619706746645532

`A085141(A130129(n)+1)-Δ[A140514(n)]`
-/

namespace A100847.P3291619706746645532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140514 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085141 (A130129 n + 1).toNat - (f1 (n + 1) - f1 n)

end

end A100847.P3291619706746645532

/-! ## A100847.P6869301855433267783

`A345162(3*n+1)+A008683(A307411(n))`
-/

namespace A100847.P6869301855433267783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345162 (3 * n + 1) + A008683 (A307411 n).toNat

end

end A100847.P6869301855433267783

/-!
# A100848: Numbers k such that k^k + k + 3 is prime.

The programs for A100848, there is no canonical definition to state claims against.
-/

/-! ## A100848.P18288144377327309194

`A120257(A007112(n+1))+∑[or(1, n+1)]-1`
-/

namespace A100848.P18288144377327309194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120257 (A007112 (n + 1)).toNat + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1)

end

end A100848.P18288144377327309194

/-!
# A100850: Numbers k such that k^k + k + 7 is prime.

The programs for A100850, there is no canonical definition to state claims against.
-/

/-! ## A100850.P13084950892345641680

`A244446(a(n-1))` with `a(0)=2, a(1)=3, a(2)=5`
-/

namespace A100850.P13084950892345641680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 5] fun n a =>
  A244446 (a (n - 1)).toNat

end

end A100850.P13084950892345641680

/-!
# A100851: Triangle read by rows: T(n,k) = 2^n * 3^k, 0 <= k <= n, n >= 0.

The programs for A100851, the canonical program `A100851.P12766085327156047818` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100851 has offset 0).

The definition of A100851 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^row(n)*3^col(n)` (program `A100851.P12766085327156047818`, by `A100851.P12766085327156047818.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100851.P12766085327156047818

`2^row(n)*3^col(n)`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100851

/-- `2^row(n)*3^col(n)` -/
def P12766085327156047818.Spec : Prop :=
  ∀ n, (P12766085327156047818.a n : ℤ) = A100851 n

theorem P12766085327156047818.correct : P12766085327156047818.Spec := by
  intro n
  simp only [A100851]

end A100851

/-! ## A100851.P13202144669604036916

`2*gcd(3*T(n-1,k-1), T(n-1,k))` with `a(0)=1`
-/

namespace A100851.P13202144669604036916
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * Nat.gcd (3 * SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUp a n)

end

end A100851.P13202144669604036916

namespace A100851

/-- `2*gcd(3*T(n-1,k-1), T(n-1,k))` -/
def P13202144669604036916.Spec : Prop :=
  ∀ n, (P13202144669604036916.a n : ℤ) = A100851 n

end A100851

/-! ## A100851.P3371526313648590979

`lcm(2^row(n), 3^col(n))`
-/

namespace A100851.P3371526313648590979
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 ^ SequenceMachineLib.triRow n) (3 ^ SequenceMachineLib.triCol n)

end

end A100851.P3371526313648590979

namespace A100851

/-- `lcm(2^row(n), 3^col(n))` -/
def P3371526313648590979.Spec : Prop :=
  ∀ n, (P3371526313648590979.a n : ℤ) = A100851 n

end A100851

/-! ## A100851.P17036276051013173883

`6^col(n)*A130321(n)`
-/

namespace A100851.P17036276051013173883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 ^ SequenceMachineLib.triCol n : ℤ) * A130321 n

end

end A100851.P17036276051013173883

namespace A100851

/-- `6^col(n)*A130321(n)` -/
def P17036276051013173883.Spec : Prop :=
  ∀ n, P17036276051013173883.a n = A100851 n

end A100851

/-! ## A100851.P4570055185741215825

`2^row(n)*A000244(col(n))`
-/

namespace A100851.P4570055185741215825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triRow n : ℤ) * A000244 (SequenceMachineLib.triCol n)

end

end A100851.P4570055185741215825

namespace A100851

/-- `2^row(n)*A000244(col(n))` -/
def P4570055185741215825.Spec : Prop :=
  ∀ n, P4570055185741215825.a n = A100851 n

/-- Found by the tactic `unfold_references`. -/
theorem P4570055185741215825.correct : P4570055185741215825.Spec := by
  intro n
  simp only [A100851, Nat.add_sub_cancel, A100851.P4570055185741215825.a, A100851.P12766085327156047818.a, A000244, A000244.P17162167222172810417.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100851

/-! ## A100851.P15506496060246403302

`3^col(n)*A000079(row(n))`
-/

namespace A100851.P15506496060246403302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ SequenceMachineLib.triCol n : ℤ) * A000079 (SequenceMachineLib.triRow n)

end

end A100851.P15506496060246403302

namespace A100851

/-- `3^col(n)*A000079(row(n))` -/
def P15506496060246403302.Spec : Prop :=
  ∀ n, P15506496060246403302.a n = A100851 n

/-- Found by the tactic `unfold_references`. -/
theorem P15506496060246403302.correct : P15506496060246403302.Spec := by
  intro n
  simp only [A100851, Nat.add_sub_cancel, A100851.P15506496060246403302.a, A100851.P12766085327156047818.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100851

/-! ## A100851.P9342598840352089978

`A036561(n)*A059268(n)`
-/

namespace A100851.P9342598840352089978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 n * A059268 n

end

end A100851.P9342598840352089978

namespace A100851

/-- `A036561(n)*A059268(n)` -/
def P9342598840352089978.Spec : Prop :=
  ∀ n, P9342598840352089978.a n = A100851 n

end A100851

/-! ## A100851.P15793137185376901495

`lcm(A036561(n), A137688(n))`
-/

namespace A100851.P15793137185376901495
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A036561 n) (A137688 n)

end

end A100851.P15793137185376901495

namespace A100851

/-- `lcm(A036561(n), A137688(n))` -/
def P15793137185376901495.Spec : Prop :=
  ∀ n, (P15793137185376901495.a n : ℤ) = A100851 n

end A100851

/-! ## A100851.P5080743382124489820

`A000079(A002262(n))*A036561(n)`
-/

namespace A100851.P5080743382124489820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002262 n).toNat * A036561 n

end

end A100851.P5080743382124489820

namespace A100851

/-- `A000079(A002262(n))*A036561(n)` -/
def P5080743382124489820.Spec : Prop :=
  ∀ n, P5080743382124489820.a n = A100851 n

end A100851

/-! ## A100851.P4263133719165872250

`A036561(n)*A036561(A112367(n))`
-/

namespace A100851.P4263133719165872250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 n * A036561 (A112367 n).toNat

end

end A100851.P4263133719165872250

namespace A100851

/-- `A036561(n)*A036561(A112367(n))` -/
def P4263133719165872250.Spec : Prop :=
  ∀ n, P4263133719165872250.a n = A100851 n

end A100851

/-! ## A100851.P1038206867047881854

`A011782(A002260(n+1))*A036561(n)`
-/

namespace A100851.P1038206867047881854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A002260 (n + 1)).toNat * A036561 n

end

end A100851.P1038206867047881854

namespace A100851

/-- `A011782(A002260(n+1))*A036561(n)` -/
def P1038206867047881854.Spec : Prop :=
  ∀ n, P1038206867047881854.a n = A100851 n

end A100851

/-! ## A100851.P16765284822047346938

`A013620(n)/A007318(n)*A059268(n)`
-/

namespace A100851.P16765284822047346938
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013620 n : ℚ) / (A007318 n : ℚ) * (A059268 n : ℚ)

end

end A100851.P16765284822047346938

namespace A100851

/-- `A013620(n)/A007318(n)*A059268(n)` -/
def P16765284822047346938.Spec : Prop :=
  ∀ n, P16765284822047346938.a n = (A100851 n : ℚ)

end A100851

/-! ## A100851.P957114638885801570

`A013613(n)/A007318(n)²*A038207(n)`
-/

namespace A100851.P957114638885801570
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013613 n : ℚ) / (A007318 n ^ 2 : ℚ) * (A038207 n : ℚ)

end

end A100851.P957114638885801570

namespace A100851

/-- `A013613(n)/A007318(n)²*A038207(n)` -/
def P957114638885801570.Spec : Prop :=
  ∀ n, P957114638885801570.a n = (A100851 n : ℚ)

end A100851

/-! ## A100851.P11590122882351384575

`A038212(n)/A007318(n)`
-/

namespace A100851.P11590122882351384575
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038212 n : ℚ) / (A007318 n : ℚ)

end

end A100851.P11590122882351384575

namespace A100851

/-- `A038212(n)/A007318(n)` -/
def P11590122882351384575.Spec : Prop :=
  ∀ n, P11590122882351384575.a n = (A100851 n : ℚ)

end A100851

/-! ## A100851.P334640975179650270

`A036561(A245300(n))`
-/

namespace A100851.P334640975179650270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 (A245300 n).toNat

end

end A100851.P334640975179650270

namespace A100851

/-- `A036561(A245300(n))` -/
def P334640975179650270.Spec : Prop :=
  ∀ n, P334640975179650270.a n = A100851 n

end A100851

/-! ## A100851.P2517137829293025082

`A038236(n)/A038207(n)`
-/

namespace A100851.P2517137829293025082
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038236 n : ℚ) / (A038207 n : ℚ)

end

end A100851.P2517137829293025082

namespace A100851

/-- `A038236(n)/A038207(n)` -/
def P2517137829293025082.Spec : Prop :=
  ∀ n, P2517137829293025082.a n = (A100851 n : ℚ)

end A100851

/-! ## A100851.P17253131875643559850

`A038260(n)/A027465(n)`
-/

namespace A100851.P17253131875643559850
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038260 n : ℚ) / (A027465 n : ℚ)

end

end A100851.P17253131875643559850

namespace A100851

/-- `A038260(n)/A027465(n)` -/
def P17253131875643559850.Spec : Prop :=
  ∀ n, P17253131875643559850.a n = (A100851 n : ℚ)

end A100851

/-! ## A100851.P6755988200954658354

`A038218(n)/A013609(n)`
-/

namespace A100851.P6755988200954658354
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038218 n : ℚ) / (A013609 n : ℚ)

end

end A100851.P6755988200954658354

namespace A100851

/-- `A038218(n)/A013609(n)` -/
def P6755988200954658354.Spec : Prop :=
  ∀ n, P6755988200954658354.a n = (A100851 n : ℚ)

end A100851

/-! ## A100851.P7766701459036604903

`A038284(n)/A038231(n)`
-/

namespace A100851.P7766701459036604903
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038284 n : ℚ) / (A038231 n : ℚ)

end

end A100851.P7766701459036604903

namespace A100851

/-- `A038284(n)/A038231(n)` -/
def P7766701459036604903.Spec : Prop :=
  ∀ n, P7766701459036604903.a n = (A100851 n : ℚ)

end A100851

/-! ## A100851.P4985982122259381631

`A038242(n)/A038208(n)`
-/

namespace A100851.P4985982122259381631
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038242 n : ℚ) / (A038208 n : ℚ)

end

end A100851.P4985982122259381631

namespace A100851

/-- `A038242(n)/A038208(n)` -/
def P4985982122259381631.Spec : Prop :=
  ∀ n, P4985982122259381631.a n = (A100851 n : ℚ)

end A100851

/-!
# A100852: Triangle read by rows: T(n,k) = 2^k * 3^n, 0 <= k <= n.

The programs for A100852, the canonical program `A100852.P3847079221905109031` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100852 has offset 0).

The definition of A100852 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^col(n)*3^row(n)` (program `A100852.P3847079221905109031`, by `A100852.P3847079221905109031.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100852.P3847079221905109031

`2^col(n)*3^row(n)`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100852

/-- `2^col(n)*3^row(n)` -/
def P3847079221905109031.Spec : Prop :=
  ∀ n, (P3847079221905109031.a n : ℤ) = A100852 n

theorem P3847079221905109031.correct : P3847079221905109031.Spec := by
  intro n
  simp only [A100852]

end A100852

/-! ## A100852.P15949259491144518663

`3*gcd(2*T(n-1,k-1), T(n-1,k))` with `a(0)=1`
-/

namespace A100852.P15949259491144518663
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * Nat.gcd (2 * SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUp a n)

end

end A100852.P15949259491144518663

namespace A100852

/-- `3*gcd(2*T(n-1,k-1), T(n-1,k))` -/
def P15949259491144518663.Spec : Prop :=
  ∀ n, (P15949259491144518663.a n : ℤ) = A100852 n

end A100852

/-! ## A100852.P12151486546628275335

`or(2*T(n-1,k-1), T(n-1,k))*3` with `a(0)=1`
-/

namespace A100852.P12151486546628275335
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (2 * SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUp a n) * 3

end

end A100852.P12151486546628275335

namespace A100852

/-- `or(2*T(n-1,k-1), T(n-1,k))*3` -/
def P12151486546628275335.Spec : Prop :=
  ∀ n, (P12151486546628275335.a n : ℤ) = A100852 n

end A100852

/-! ## A100852.P16287623273300551948

`lcm(2^col(n), 3^row(n))`
-/

namespace A100852.P16287623273300551948
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 ^ SequenceMachineLib.triCol n) (3 ^ SequenceMachineLib.triRow n)

end

end A100852.P16287623273300551948

namespace A100852

/-- `lcm(2^col(n), 3^row(n))` -/
def P16287623273300551948.Spec : Prop :=
  ∀ n, (P16287623273300551948.a n : ℤ) = A100852 n

end A100852

/-! ## A100852.P2412191608938612741

`T(n-1,k)+T(n-1,k+1)+2*T(col(n), row(n)-1)` with `a(0)=1`
-/

namespace A100852.P2412191608938612741
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpRight a n + 2 * SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triRow n : ℤ) - 1)

end

end A100852.P2412191608938612741

namespace A100852

/-- `T(n-1,k)+T(n-1,k+1)+2*T(col(n), row(n)-1)` -/
def P2412191608938612741.Spec : Prop :=
  ∀ n, (P2412191608938612741.a n : ℤ) = A100852 n

end A100852

/-! ## A100852.P8056669643088317268

`3^row(n)*A059268(n)`
-/

namespace A100852.P8056669643088317268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ SequenceMachineLib.triRow n : ℤ) * A059268 n

end

end A100852.P8056669643088317268

namespace A100852

/-- `3^row(n)*A059268(n)` -/
def P8056669643088317268.Spec : Prop :=
  ∀ n, P8056669643088317268.a n = A100852 n

end A100852

/-! ## A100852.P9011637061747149176

`2^col(n)*A000244(row(n))`
-/

namespace A100852.P9011637061747149176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triCol n : ℤ) * A000244 (SequenceMachineLib.triRow n)

end

end A100852.P9011637061747149176

namespace A100852

/-- `2^col(n)*A000244(row(n))` -/
def P9011637061747149176.Spec : Prop :=
  ∀ n, P9011637061747149176.a n = A100852 n

/-- Found by the tactic `unfold_references`. -/
theorem P9011637061747149176.correct : P9011637061747149176.Spec := by
  intro n
  simp only [A100852, Nat.add_sub_cancel, A100852.P9011637061747149176.a, A100852.P3847079221905109031.a, A000244, A000244.P17162167222172810417.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100852

/-! ## A100852.P5582764388534758657

`A059268(n)*A098355(n)`
-/

namespace A100852.P5582764388534758657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A098355 n

end

end A100852.P5582764388534758657

namespace A100852

/-- `A059268(n)*A098355(n)` -/
def P5582764388534758657.Spec : Prop :=
  ∀ n, P5582764388534758657.a n = A100852 n

end A100852

/-! ## A100852.P14558401769157294026

`A000244(val(A175840(n), 2))*A175840(n)`
-/

namespace A100852.P14558401769157294026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (SequenceMachineLib.valuation (A175840 n).toNat 2) * A175840 n

end

end A100852.P14558401769157294026

namespace A100852

/-- `A000244(val(A175840(n), 2))*A175840(n)` -/
def P14558401769157294026.Spec : Prop :=
  ∀ n, P14558401769157294026.a n = A100852 n

end A100852

/-! ## A100852.P12534441006723442707

`A038221(n)/A007318(n)*A059268(n)`
-/

namespace A100852.P12534441006723442707
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038221 n : ℚ) / (A007318 n : ℚ) * (A059268 n : ℚ)

end

end A100852.P12534441006723442707

namespace A100852

/-- `A038221(n)/A007318(n)*A059268(n)` -/
def P12534441006723442707.Spec : Prop :=
  ∀ n, P12534441006723442707.a n = (A100852 n : ℚ)

end A100852

/-! ## A100852.P6835878852241945869

`A013609(n)/A007318(n)²*A038221(n)`
-/

namespace A100852.P6835878852241945869
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013609 n : ℚ) / (A007318 n ^ 2 : ℚ) * (A038221 n : ℚ)

end

end A100852.P6835878852241945869

namespace A100852

/-- `A013609(n)/A007318(n)²*A038221(n)` -/
def P6835878852241945869.Spec : Prop :=
  ∀ n, P6835878852241945869.a n = (A100852 n : ℚ)

end A100852

/-! ## A100852.P8194593182709198277

`A038224(n)/A007318(n)`
-/

namespace A100852.P8194593182709198277
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038224 n : ℚ) / (A007318 n : ℚ)

end

end A100852.P8194593182709198277

namespace A100852

/-- `A038224(n)/A007318(n)` -/
def P8194593182709198277.Spec : Prop :=
  ∀ n, P8194593182709198277.a n = (A100852 n : ℚ)

end A100852

/-! ## A100852.P948364235236660112

`lcm(A013609(n), A038221(n))/A007318(n)`
-/

namespace A100852.P948364235236660112
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A013609 n) (A038221 n) : ℚ) / (A007318 n : ℚ)

end

end A100852.P948364235236660112

namespace A100852

/-- `lcm(A013609(n), A038221(n))/A007318(n)` -/
def P948364235236660112.Spec : Prop :=
  ∀ n, P948364235236660112.a n = (A100852 n : ℚ)

end A100852

/-! ## A100852.P7826691268534868148

`A013613(n)/A038207(n)*A038255(n)/A007318(n)`
-/

namespace A100852.P7826691268534868148
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013613 n : ℚ) / (A038207 n : ℚ) * (A038255 n : ℚ) / (A007318 n : ℚ)

end

end A100852.P7826691268534868148

namespace A100852

/-- `A013613(n)/A038207(n)*A038255(n)/A007318(n)` -/
def P7826691268534868148.Spec : Prop :=
  ∀ n, P7826691268534868148.a n = (A100852 n : ℚ)

end A100852

/-! ## A100852.P10363203872094612986

`A038260(n)/A038207(n)`
-/

namespace A100852.P10363203872094612986
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038260 n : ℚ) / (A038207 n : ℚ)

end

end A100852.P10363203872094612986

namespace A100852

/-- `A038260(n)/A038207(n)` -/
def P10363203872094612986.Spec : Prop :=
  ∀ n, P10363203872094612986.a n = (A100852 n : ℚ)

end A100852

/-! ## A100852.P17121837780971874326

`A038230(n)/A013609(n)`
-/

namespace A100852.P17121837780971874326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038230 n : ℚ) / (A013609 n : ℚ)

end

end A100852.P17121837780971874326

namespace A100852

/-- `A038230(n)/A013609(n)` -/
def P17121837780971874326.Spec : Prop :=
  ∀ n, P17121837780971874326.a n = (A100852 n : ℚ)

end A100852

/-! ## A100852.P14640664246441429533

`A038296(n)/A027465(n)`
-/

namespace A100852.P14640664246441429533
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038296 n : ℚ) / (A027465 n : ℚ)

end

end A100852.P14640664246441429533

namespace A100852

/-- `A038296(n)/A027465(n)` -/
def P14640664246441429533.Spec : Prop :=
  ∀ n, P14640664246441429533.a n = (A100852 n : ℚ)

end A100852

/-! ## A100852.P9369319792833850619

`A038266(n)/A038208(n)`
-/

namespace A100852.P9369319792833850619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038266 n : ℚ) / (A038208 n : ℚ)

end

end A100852.P9369319792833850619

namespace A100852

/-- `A038266(n)/A038208(n)` -/
def P9369319792833850619.Spec : Prop :=
  ∀ n, P9369319792833850619.a n = (A100852 n : ℚ)

end A100852

/-! ## A100852.P8096693439587187949

`A038332(n)/A038231(n)`
-/

namespace A100852.P8096693439587187949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038332 n : ℚ) / (A038231 n : ℚ)

end

end A100852.P8096693439587187949

namespace A100852

/-- `A038332(n)/A038231(n)` -/
def P8096693439587187949.Spec : Prop :=
  ∀ n, P8096693439587187949.a n = (A100852 n : ℚ)

end A100852

/-! ## A100852.P11596757611427881989

`A038302(n)/A038220(n)`
-/

namespace A100852.P11596757611427881989
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038302 n : ℚ) / (A038220 n : ℚ)

end

end A100852.P11596757611427881989

namespace A100852

/-- `A038302(n)/A038220(n)` -/
def P11596757611427881989.Spec : Prop :=
  ∀ n, P11596757611427881989.a n = (A100852 n : ℚ)

end A100852

/-!
# A100853: Number of partitions of n in which every part occurs 1, 4, or 5 times. Also number of partitions of n in which every part is congruent to {1, 3, 4, 5, 7} mod 8.

The programs for A100853, there is no canonical definition to state claims against.
-/

/-! ## A100853.P1442807972162385700

`ceil(A120922(n)/record[A000139(n)])`
-/

namespace A100853.P1442807972162385700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000139 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A120922 n : ℚ) / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)⌉

end

end A100853.P1442807972162385700

/-! ## A100853.P6436936895387615146

`A003056(A002985(n+1)+A002620(n))`
-/

namespace A100853.P6436936895387615146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A002985 (n + 1) + A002620 n).toNat

end

end A100853.P6436936895387615146

/-! ## A100853.P2176010016544141373

`A100617(A058696(n)-A122768(n))`
-/

namespace A100853.P2176010016544141373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100617 (A058696 n - A122768 n).toNat

end

end A100853.P2176010016544141373

/-! ## A100853.P12603033909464391533

`A259361(A322304(n)+3)`
-/

namespace A100853.P12603033909464391533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A322304 n + 3).toNat

end

end A100853.P12603033909464391533

/-! ## A100853.P5392456620197414719

`A036234(∏{e}[2^(n+1), A242699(#)]-n)`
-/

namespace A100853.P5392456620197414719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (∏ p ∈ Nat.primeFactors (f1 n), A242699 (Nat.factorization (f1 n) p + 64) - (n : ℤ)).toNat

end

end A100853.P5392456620197414719

/-!
# A100854: Least number of positive cubes that sum to n^2.

The programs for A100854, there is no canonical definition to state claims against.
-/

/-! ## A100854.P9432990595171879685

`A002376((n+1)²)`
-/

namespace A100854.P9432990595171879685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002376 ((n + 1) ^ 2)

end

end A100854.P9432990595171879685

/-!
# A100855: a(n) = n*(n^3-n^2+n+1)/2.

The programs for A100855, the canonical program `A100855.P13074682991775852589` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100855 has offset 0).

The definition of A100855 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n^3-n²+n+1)/2` (program `A100855.P16018307548543562010`, by `A100855.P16018307548543562010.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100855.P16018307548543562010

`n*(n^3-n²+n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A100855.P16018307548543562010
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((n ^ 3 : ℤ) - (n ^ 2 : ℤ) + (n : ℤ) + 1) : ℚ) / 2

end

end A100855.P16018307548543562010

namespace A100855

/-- `n*(n^3-n²+n+1)/2` -/
def P16018307548543562010.Spec : Prop :=
  ∀ n, P16018307548543562010.a n = (A100855 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16018307548543562010.correct : P16018307548543562010.Spec := by
  intro n
  simp only [A100855, Nat.add_sub_cancel, A100855.P16018307548543562010.a, A100855.P13074682991775852589.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A100855

/-! ## A100855.P10944426170738801464

`∑[n]+C(n, 2)*n²`
-/

namespace A100855.P10944426170738801464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose n 2 * n ^ 2

end

end A100855.P10944426170738801464

namespace A100855

/-- `∑[n]+C(n, 2)*n²` -/
def P10944426170738801464.Spec : Prop :=
  ∀ n, (P10944426170738801464.a n : ℤ) = A100855 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10944426170738801464.correct : P10944426170738801464.Spec := by
  sequence_tactic Tactics.keepers_merged [A100855] [A100855.P10944426170738801464.f1, A100855.P10944426170738801464.a, A100855.P13074682991775852589.a] []

end A100855

/-! ## A100855.P3675107500149630826

`(1+n²)*C(n, 2)+n`
-/

namespace A100855.P3675107500149630826
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n ^ 2) * Nat.choose n 2 + n

end

end A100855.P3675107500149630826

namespace A100855

/-- `(1+n²)*C(n, 2)+n` -/
def P3675107500149630826.Spec : Prop :=
  ∀ n, (P3675107500149630826.a n : ℤ) = A100855 n

/-- Found by the tactic `unfold_ring`. -/
theorem P3675107500149630826.correct : P3675107500149630826.Spec := by
  intro n
  simp only [A100855, Nat.add_sub_cancel, A100855.P3675107500149630826.a, A100855.P13074682991775852589.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A100855

/-! ## A100855.P13074682991775852589

`C(n, 2)*(n*n+1)+n`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100855

/-- `C(n, 2)*(n*n+1)+n` -/
def P13074682991775852589.Spec : Prop :=
  ∀ n, (P13074682991775852589.a n : ℤ) = A100855 n

theorem P13074682991775852589.correct : P13074682991775852589.Spec := by
  intro n
  simp only [A100855]

end A100855

/-! ## A100855.P4566217132835866389

`n²-(1-n²)*C(n, 2)`
-/

namespace A100855.P4566217132835866389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - (1 - (n ^ 2 : ℤ)) * (Nat.choose n 2 : ℤ)

end

end A100855.P4566217132835866389

namespace A100855

/-- `n²-(1-n²)*C(n, 2)` -/
def P4566217132835866389.Spec : Prop :=
  ∀ n, P4566217132835866389.a n = A100855 n

/-- Found by the tactic `unfold_references`. -/
theorem P4566217132835866389.correct : P4566217132835866389.Spec := by
  intro n
  simp only [A100855, Nat.add_sub_cancel, A100855.P4566217132835866389.a, A100855.P13074682991775852589.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A100855

/-! ## A100855.P15250230611807490650

`A071252(n)+n`
-/

namespace A100855.P15250230611807490650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071252 n + (n : ℤ)

end

end A100855.P15250230611807490650

namespace A100855

/-- `A071252(n)+n` -/
def P15250230611807490650.Spec : Prop :=
  ∀ n, P15250230611807490650.a n = A100855 n

/-- Found by the tactic `unfold_references`. -/
theorem P15250230611807490650.correct : P15250230611807490650.Spec := by
  intro n
  simp only [A100855, Nat.add_sub_cancel, A100855.P15250230611807490650.a, A100855.P13074682991775852589.a, A071252, A071252.P13937739183146272210.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A100855

/-! ## A100855.P9569393046716071340

`A071237(n)-n^3`
-/

namespace A100855.P9569393046716071340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071237 n - (n ^ 3 : ℤ)

end

end A100855.P9569393046716071340

namespace A100855

/-- `A071237(n)-n^3` -/
def P9569393046716071340.Spec : Prop :=
  ∀ n, P9569393046716071340.a n = A100855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9569393046716071340.correct : P9569393046716071340.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100855] [A100855.P9569393046716071340.a, A100855.P13074682991775852589.a] [A071237, A071237.P17628112169901081038.a]

end A100855

/-! ## A100855.P2997764960341474729

`A391092(n)+∑[n²]`
-/

namespace A100855.P2997764960341474729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391092 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A100855.P2997764960341474729

namespace A100855

/-- `A391092(n)+∑[n²]` -/
def P2997764960341474729.Spec : Prop :=
  ∀ n, P2997764960341474729.a n = A100855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2997764960341474729.correct : P2997764960341474729.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100855] [A100855.P2997764960341474729.f1, A100855.P2997764960341474729.a, A100855.P13074682991775852589.a] [A391092, A391092.P5526526414319194207.a]

end A100855

/-! ## A100855.P18388333689073278420

`floor(A060884(n)/2+n)`
-/

namespace A100855.P18388333689073278420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A060884 n : ℚ) / 2 + (n : ℚ)⌋

end

end A100855.P18388333689073278420

namespace A100855

/-- `floor(A060884(n)/2+n)` -/
def P18388333689073278420.Spec : Prop :=
  ∀ n, P18388333689073278420.a n = A100855 n

end A100855

/-! ## A100855.P3981482340549319611

`A171129(n)+n²+n`
-/

namespace A100855.P3981482340549319611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171129 n + (n ^ 2 + n : ℤ)

end

end A100855.P3981482340549319611

namespace A100855

/-- `A171129(n)+n²+n` -/
def P3981482340549319611.Spec : Prop :=
  ∀ n, P3981482340549319611.a n = A100855 n

/-- Found by the tactic `unfold_references`. -/
theorem P3981482340549319611.correct : P3981482340549319611.Spec := by
  intro n
  simp only [A100855, Nat.add_sub_cancel, A100855.P3981482340549319611.a, A100855.P13074682991775852589.a, A171129, A171129.P14070305642013295723.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A100855

/-! ## A100855.P12854090450307044583

`A071246(n)+A006484(n)`
-/

namespace A100855.P12854090450307044583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071246 n + A006484 n

end

end A100855.P12854090450307044583

namespace A100855

/-- `A071246(n)+A006484(n)` -/
def P12854090450307044583.Spec : Prop :=
  ∀ n, P12854090450307044583.a n = A100855 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12854090450307044583.correct : P12854090450307044583.Spec := by
  sequence_tactic Tactics.window7_closers_references [A100855] [A100855.P12854090450307044583.a, A100855.P13074682991775852589.a] [A006484, A006484.P1599834729797112259.a, A071246, A071246.P14923744814157274754.a]

end A100855

/-! ## A100855.P16182864730876253723

`A161680(n)+A101375(n)`
-/

namespace A100855.P16182864730876253723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 n + A101375 n

end

end A100855.P16182864730876253723

namespace A100855

/-- `A161680(n)+A101375(n)` -/
def P16182864730876253723.Spec : Prop :=
  ∀ n, P16182864730876253723.a n = A100855 n

end A100855

/-! ## A100855.P10098076583827943274

`A349919(n)+A060354(n)`
-/

namespace A100855.P10098076583827943274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349919 n + A060354 n

end

end A100855.P10098076583827943274

namespace A100855

/-- `A349919(n)+A060354(n)` -/
def P10098076583827943274.Spec : Prop :=
  ∀ n, P10098076583827943274.a n = A100855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10098076583827943274.correct : P10098076583827943274.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100855] [A100855.P10098076583827943274.a, A100855.P13074682991775852589.a] [A060354, A060354.P5541652509067826457.a, A349919, A349919.P10104168673941358758.a]

end A100855

/-! ## A100855.P7933867411847134906

`A163102(n)-A004188(n)`
-/

namespace A100855.P7933867411847134906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163102 n - A004188 n

end

end A100855.P7933867411847134906

namespace A100855

/-- `A163102(n)-A004188(n)` -/
def P7933867411847134906.Spec : Prop :=
  ∀ n, P7933867411847134906.a n = A100855 n

end A100855

/-! ## A100855.P3308574933589241170

`A037270(n)-A135503(n)`
-/

namespace A100855.P3308574933589241170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037270 n - A135503 n

end

end A100855.P3308574933589241170

namespace A100855

/-- `A037270(n)-A135503(n)` -/
def P3308574933589241170.Spec : Prop :=
  ∀ n, P3308574933589241170.a n = A100855 n

end A100855

/-! ## A100855.P12240675290731271299

`A167963(n)-A085743(n)`
-/

namespace A100855.P12240675290731271299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167963 n - A085743 n

end

end A100855.P12240675290731271299

namespace A100855

/-- `A167963(n)-A085743(n)` -/
def P12240675290731271299.Spec : Prop :=
  ∀ n, P12240675290731271299.a n = A100855 n

end A100855

/-! ## A100855.P18237636965496438841

`A168192(n)-A085742(n)`
-/

namespace A100855.P18237636965496438841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168192 n - A085742 n

end

end A100855.P18237636965496438841

namespace A100855

/-- `A168192(n)-A085742(n)` -/
def P18237636965496438841.Spec : Prop :=
  ∀ n, P18237636965496438841.a n = A100855 n

end A100855

/-! ## A100855.P4362609403984325206

`A085537(n)-A171129(n)`
-/

namespace A100855.P4362609403984325206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085537 n - A171129 n

end

end A100855.P4362609403984325206

namespace A100855

/-- `A085537(n)-A171129(n)` -/
def P4362609403984325206.Spec : Prop :=
  ∀ n, P4362609403984325206.a n = A100855 n

/-- Found by the tactic `unfold_references`. -/
theorem P4362609403984325206.correct : P4362609403984325206.Spec := by
  intro n
  simp only [A100855, Nat.add_sub_cancel, A100855.P4362609403984325206.a, A100855.P13074682991775852589.a, A085537, A085537.P16655703013365461026.a, A171129, A171129.P14070305642013295723.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A100855

/-! ## A100855.P9311479283211477537

`A309372(n)-A071252(n)`
-/

namespace A100855.P9311479283211477537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309372 n - A071252 n

end

end A100855.P9311479283211477537

namespace A100855

/-- `A309372(n)-A071252(n)` -/
def P9311479283211477537.Spec : Prop :=
  ∀ n, P9311479283211477537.a n = A100855 n

/-- Found by the tactic `unfold_references`. -/
theorem P9311479283211477537.correct : P9311479283211477537.Spec := by
  intro n
  simp only [A100855, Nat.add_sub_cancel, A100855.P9311479283211477537.a, A100855.P13074682991775852589.a, A071252, A071252.P13937739183146272210.a, A309372, A309372.P14598993035271615198.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A100855

/-! ## A100855.P16432188293318918436

`A239592(n)-A143689(n)`
-/

namespace A100855.P16432188293318918436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239592 n - A143689 n

end

end A100855.P16432188293318918436

namespace A100855

/-- `A239592(n)-A143689(n)` -/
def P16432188293318918436.Spec : Prop :=
  ∀ n, P16432188293318918436.a n = A100855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16432188293318918436.correct : P16432188293318918436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100855] [A100855.P16432188293318918436.a, A100855.P13074682991775852589.a] [A143689, A143689.P2779484328448269126.a, A239592, A239592.P14371537621209148186.a]

end A100855

/-!
# A100856: a(n) = (prime(n) - 1)! + prime(n).

The programs for A100856, the canonical program `A100856.P12179607147672489084` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100856 has offset 1).

The definition of A100856 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A000040(n+1)-1)!+A000040(n+1)` (program `A100856.P12179607147672489084`, by `A100856.P12179607147672489084.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100856.P12179607147672489084

`(A000040(n+1)-1)!+A000040(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A100856

/-- `(A000040(n+1)-1)!+A000040(n+1)` -/
def P12179607147672489084.Spec : Prop :=
  ∀ n, P12179607147672489084.a n = A100856 (n + 1)

theorem P12179607147672489084.correct : P12179607147672489084.Spec := by
  intro n
  simp only [A100856, Nat.add_sub_cancel]

end A100856

/-! ## A100856.P4989389023360850333

`p?[comp[n²]]+record[A000010(n+1)!]`
-/

namespace A100856.P4989389023360850333
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A000010 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

end

end A100856.P4989389023360850333

namespace A100856

/-- `p?[comp[n²]]+record[A000010(n+1)!]` -/
def P4989389023360850333.Spec : Prop :=
  ∀ n, (P4989389023360850333.a n : ℤ) = A100856 (n + 1)

end A100856

/-! ## A100856.P11160561079681136213

`record[(A006530(n+2)-1)!+n+2]`
-/

namespace A100856.P11160561079681136213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A006530 (n + 2) - 1).toNat + (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100856.P11160561079681136213

namespace A100856

/-- `record[(A006530(n+2)-1)!+n+2]` -/
def P11160561079681136213.Spec : Prop :=
  ∀ n, (P11160561079681136213.a n : ℤ) = A100856 (n + 1)

end A100856

/-! ## A100856.P7418618193736451453

`record[(A020639(n+2)-1)!+n+2]`
-/

namespace A100856.P7418618193736451453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A020639 (n + 2) - 1).toNat + (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100856.P7418618193736451453

namespace A100856

/-- `record[(A020639(n+2)-1)!+n+2]` -/
def P7418618193736451453.Spec : Prop :=
  ∀ n, (P7418618193736451453.a n : ℤ) = A100856 (n + 1)

end A100856

/-! ## A100856.P17338553364553563614

`record[∏{p}[n, (#-1)!]]+sqrt(A001248(n+1))`
-/

namespace A100856.P17338553364553563614
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial ((p : ℤ) - 1).toNat

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℝ) + Real.sqrt (A001248 (n + 1) : ℝ)

end

end A100856.P17338553364553563614

namespace A100856

/-- `record[∏{p}[n, (#-1)!]]+sqrt(A001248(n+1))` -/
def P17338553364553563614.Spec : Prop :=
  ∀ n, P17338553364553563614.a n = (A100856 (n + 1) : ℝ)

end A100856

/-!
# A100858: Primes of the form (p - 1)! + p, p prime.

The programs for A100858, there is no canonical definition to state claims against.
-/

/-! ## A100858.P13013823936608600518

`A073309(2+n)`
-/

namespace A100858.P13013823936608600518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073309 (2 + n)

end

end A100858.P13013823936608600518

/-!
# A100859: Beginning with 3, increasing primes such that no two adjacent terms are congruent mod 4.

The programs for A100859, there is no canonical definition to state claims against.
-/

/-! ## A100859.P4538310071976864745

`2*A215523(1+n)+1`
-/

namespace A100859.P4538310071976864745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A215523 (1 + n) + 1

end

end A100859.P4538310071976864745

/-! ## A100859.P10051458630001679024

`or(1, 2*A215523(-xor(n, -1)))`
-/

namespace A100859.P10051458630001679024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (2 * A215523 (-Int.xor (n : ℤ) (-1)).toNat)

end

end A100859.P10051458630001679024

/-! ## A100859.P12614688922278276287

`p?[n+3-and(2, A175851(n+1))]`
-/

namespace A100859.P12614688922278276287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - Int.land 2 (A175851 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A100859.P12614688922278276287

/-! ## A100859.P333712759547415560

`p?[2*n-n%2-A051698(n)]`
-/

namespace A100859.P333712759547415560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n % 2 : ℕ) : ℤ) - A051698 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A100859.P333712759547415560

/-! ## A100859.P12435209710421119328

`p?[abs((n-1)%A000203(a(n-2))-n)]` with `a(0)=4, a(1)=1`
-/

namespace A100859.P12435209710421119328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f1 =>
  |Int.tmod ((n : ℤ) - 1) (A000203 (f1 (n - 2)).toNat) - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A100859.P12435209710421119328

/-! ## A100859.P11565447333870428574

`2*eq[2, C(2, a(n-1))*A000005(2*n+1)]+1` with `a(0)=0`
-/

namespace A100859.P11565447333870428574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  (Nat.choose 2 (f2 (n - 1)).toNat : ℤ) * A000005 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A100859.P11565447333870428574

/-! ## A100859.P14790318986061415530

`A003961(A098058(n+1))`
-/

namespace A100859.P14790318986061415530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A098058 (n + 1)).toNat

end

end A100859.P14790318986061415530

/-! ## A100859.P17610259543020147619

`A037287(A215523(n+1))`
-/

namespace A100859.P17610259543020147619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037287 (A215523 (n + 1)).toNat

end

end A100859.P17610259543020147619

/-! ## A100859.P5637654463276646479

`A060308(A215523(n+1)+1)`
-/

namespace A100859.P5637654463276646479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060308 (A215523 (n + 1) + 1).toNat

end

end A100859.P5637654463276646479

/-! ## A100859.P13328574446442308615

`A000040(∑[A091237(n+1)]+1)`
-/

namespace A100859.P13328574446442308615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091237 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A100859.P13328574446442308615

/-!
# A100860: Lesser of two consecutive primes of forms 4k+3 and 4k+1 respectively.

The programs for A100860, there is no canonical definition to state claims against.
-/

/-! ## A100860.P3302459248357898463

`A098058(2*(1+n))`
-/

namespace A100860.P3302459248357898463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098058 (2 * (1 + n))

end

end A100860.P3302459248357898463

/-! ## A100860.P4071537997601264741

`record[A098058(xor(1, n)+1)]`
-/

namespace A100860.P4071537997601264741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098058 (Nat.xor 1 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100860.P4071537997601264741

/-! ## A100860.P8308782229920455165

`p?[(n+1)*A246272(n+1)]`
-/

namespace A100860.P8308782229920455165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A246272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A100860.P8308782229920455165

/-! ## A100860.P6482376927946437617

`p?[A098058(n+1)^(n%2)]`
-/

namespace A100860.P6482376927946437617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098058 (n + 1) ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A100860.P6482376927946437617

/-! ## A100860.P7286644487654941537

`or(1, A098058(record[2-xor(1, -n)]))`
-/

namespace A100860.P7286644487654941537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - Int.xor 1 (-(n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A098058 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat)

end

end A100860.P7286644487654941537

/-! ## A100860.P2912083616595699597

`record[A098058(A133265(n))]`
-/

namespace A100860.P2912083616595699597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098058 (A133265 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100860.P2912083616595699597

/-! ## A100860.P1904671444244649352

`A064989(A100877(n+1))`
-/

namespace A100860.P1904671444244649352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A100877 (n + 1)).toNat

end

end A100860.P1904671444244649352

/-! ## A100860.P4744031681743188093

`record[A098058(2*A133310(n))]`
-/

namespace A100860.P4744031681743188093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098058 (2 * A133310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100860.P4744031681743188093

/-! ## A100860.P2936323235726567435

`A060308(A215523(2*(n+1)))`
-/

namespace A100860.P2936323235726567435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060308 (A215523 (2 * (n + 1))).toNat

end

end A100860.P2936323235726567435

/-! ## A100860.P4432157789520756955

`filter[A098058(n+1), A038189(#)]`
-/

namespace A100860.P4432157789520756955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098058 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A038189 (f1 j).toNat = 1) n)

end

end A100860.P4432157789520756955

/-!
# A100861: Triangle of Bessel numbers read by rows: T(n,k) is the number of k-matchings of the complete graph K(n).

The programs for A100861, the canonical program `A100861.P8415527314952672000` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100861 has offset 0).

The definition of A100861 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2803 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100861.P739346325142440431

`A144299(lt[0, A144299(n)])`
-/

namespace A100861.P739346325142440431
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144299 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144299 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A100861.P739346325142440431

namespace A100861

/-- `A144299(lt[0, A144299(n)])` -/
def P739346325142440431.Spec : Prop :=
  ∀ n, P739346325142440431.a n = A100861 n

end A100861

/-! ## A100861.P13006818709331041380

`A359760(lt[0, A359760(n)])`
-/

namespace A100861.P13006818709331041380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359760 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359760 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A100861.P13006818709331041380

namespace A100861

/-- `A359760(lt[0, A359760(n)])` -/
def P13006818709331041380.Spec : Prop :=
  ∀ n, P13006818709331041380.a n = A100861 n

end A100861

/-! ## A100861.P8415527314952672000

`A059344(n)/2^A055087(n)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A100861

/-- `A059344(n)/2^A055087(n)` -/
def P8415527314952672000.Spec : Prop :=
  ∀ n, P8415527314952672000.a n = (A100861 n : ℚ)

end A100861

/-! ## A100861.P9316815778908153389

`gcd(A059344(n), A114320(n))`
-/

namespace A100861.P9316815778908153389
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A059344 n) (A114320 n)

end

end A100861.P9316815778908153389

namespace A100861

/-- `gcd(A059344(n), A114320(n))` -/
def P9316815778908153389.Spec : Prop :=
  ∀ n, (P9316815778908153389.a n : ℤ) = A100861 n

end A100861

/-! ## A100861.P16407859947250504474

`A001498(A091018(n))`
-/

namespace A100861.P16407859947250504474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001498 (A091018 n).toNat

end

end A100861.P16407859947250504474

namespace A100861

/-- `A001498(A091018(n))` -/
def P16407859947250504474.Spec : Prop :=
  ∀ n, P16407859947250504474.a n = A100861 n

end A100861

/-!
# A100862: Triangle read by rows: T(n,k) is the number of k-matchings of the corona K'(n) of the complete graph K(n) and the complete graph K(1); in other words, K'(n) is the graph constructed from K(n) by adding for each vertex v a new vertex v' and the edge vv'.

The programs for A100862, the canonical program `A100862.P11951977462022274114` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100862 has offset 0).

The definition of A100862 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100862.P11951977462022274114

`T(n-1,k)+(row(n)-1)*T(n-2,k-1)+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100862

/-- `T(n-1,k)+(row(n)-1)*T(n-2,k-1)+T(n-1,k-1)` -/
def P11951977462022274114.Spec : Prop :=
  ∀ n, P11951977462022274114.a n = A100862 n

theorem P11951977462022274114.correct : P11951977462022274114.Spec := by
  intro n
  simp only [A100862]

end A100862

/-! ## A100862.P3312894926289275543

`or(A007814(A154227(n)), A088925(n))`
-/

namespace A100862.P3312894926289275543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A007814 (A154227 n).toNat) (A088925 n)

end

end A100862.P3312894926289275543

namespace A100862

/-- `or(A007814(A154227(n)), A088925(n))` -/
def P3312894926289275543.Spec : Prop :=
  ∀ n, P3312894926289275543.a n = A100862 n

end A100862

/-! ## A100862.P16764621675732160379

`or(A088925(n), A165878(A007318(n)))`
-/

namespace A100862.P16764621675732160379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A088925 n) (A165878 (A007318 n).toNat)

end

end A100862.P16764621675732160379

namespace A100862

/-- `or(A088925(n), A165878(A007318(n)))` -/
def P16764621675732160379.Spec : Prop :=
  ∀ n, P16764621675732160379.a n = A100862 n

end A100862

/-! ## A100862.P5764694719358633854

`or(A107105(n), A165878(A007318(n)))`
-/

namespace A100862.P5764694719358633854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A107105 n) (A165878 (A007318 n).toNat)

end

end A100862.P5764694719358633854

namespace A100862

/-- `or(A107105(n), A165878(A007318(n)))` -/
def P5764694719358633854.Spec : Prop :=
  ∀ n, P5764694719358633854.a n = A100862 n

end A100862

/-!
# A100864: Continued fraction expansion of the square of the constant (A100338) which has the continued fraction equal to A006519 (highest power of 2 dividing n).

The programs for A100864, there is no canonical definition to state claims against.
-/

/-! ## A100864.P2919697124319949274

`A100865(A337377(n)^2^val(n+1, 2))`
-/

namespace A100864.P2919697124319949274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100865 (A337377 n ^ 2 ^ SequenceMachineLib.valuation (n + 1) 2).toNat

end

end A100864.P2919697124319949274

/-!
# A100865: Records in the continued fraction expansion A100864.

The programs for A100865, there is no canonical definition to state claims against.
-/

/-! ## A100865.P5988500146885197045

`record[A100864(1+n)]`
-/

namespace A100865.P5988500146885197045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100864 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100865.P5988500146885197045

/-! ## A100865.P2555465508851853362

`A100864(A100866(n+1))`
-/

namespace A100865.P2555465508851853362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100864 (A100866 (n + 1)).toNat

end

end A100865.P2555465508851853362

/-!
# A100866: Positions of records in the continued fraction expansion A100864.

The programs for A100866, there is no canonical definition to state claims against.
-/

/-! ## A100866.P11983325809873318785

`record[A114278(∑[A048804(n)])]`
-/

namespace A100866.P11983325809873318785
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048804 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114278 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100866.P11983325809873318785

/-! ## A100866.P11085264022181330360

`record[gcd(A325266(n+1), A325312(n+1))]`
-/

namespace A100866.P11085264022181330360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A325266 (n + 1)) (A325312 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100866.P11085264022181330360

/-! ## A100866.P7187852699589748339

`or(A003004(A018164(n)), A097564(n))`
-/

namespace A100866.P7187852699589748339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003004 (A018164 n).toNat) (A097564 n)

end

end A100866.P7187852699589748339

/-! ## A100866.P11323504721477445312

`A232443(A076185(2*(n+2))+A005109(n+4)-A165595(n))`
-/

namespace A100866.P11323504721477445312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232443 (A076185 (2 * (n + 2)) + (A005109 (n + 4) - A165595 n)).toNat

end

end A100866.P11323504721477445312

/-!
# A100867: Smallest positive integer k such that A000037(n) is not a quadratic residue modulo k.

The programs for A100867, there is no canonical definition to state claims against.
-/

/-! ## A100867.P15678461690340820307

`A139401(A000037(n+1))`
-/

namespace A100867.P15678461690340820307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139401 (A000037 (n + 1)).toNat

end

end A100867.P15678461690340820307

/-! ## A100867.P15072006198306823032

`A139401(comp[n²])`
-/

namespace A100867.P15072006198306823032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139401 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A100867.P15072006198306823032

/-! ## A100867.P6452794154984713811

`filter[A139401(n+1), A097325(#)]`
-/

namespace A100867.P6452794154984713811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A097325 (f1 j).toNat = 1) n)

end

end A100867.P6452794154984713811

/-! ## A100867.P16028715627726654612

`filter[A139401(n+1), A145568(#)]`
-/

namespace A100867.P16028715627726654612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A145568 (f1 j).toNat = 1) n)

end

end A100867.P16028715627726654612

/-! ## A100867.P4514259806045608889

`filter[A139401(n+1), A168046(#)]`
-/

namespace A100867.P4514259806045608889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168046 (f1 j).toNat = 1) n)

end

end A100867.P4514259806045608889

/-! ## A100867.P15489070720107891440

`filter[A139401(n+1), A168184(#)]`
-/

namespace A100867.P15489070720107891440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168184 (f1 j).toNat = 1) n)

end

end A100867.P15489070720107891440

/-! ## A100867.P9713168385912936701

`filter[A139401(n+1), A168185(#)]`
-/

namespace A100867.P9713168385912936701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168185 (f1 j).toNat = 1) n)

end

end A100867.P9713168385912936701

/-! ## A100867.P12452026028919891464

`filter[A139401(n+1), A182067(#)]`
-/

namespace A100867.P12452026028919891464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A182067 (f1 j).toNat = 1) n)

end

end A100867.P12452026028919891464

/-! ## A100867.P14507601112318402291

`filter[A139401(n+1), A188642(#)]`
-/

namespace A100867.P14507601112318402291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188642 (f1 j).toNat = 1) n)

end

end A100867.P14507601112318402291

/-! ## A100867.P4055200902222286682

`filter[A139401(n+1), A368905(#)]`
-/

namespace A100867.P4055200902222286682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368905 (f1 j).toNat = 1) n)

end

end A100867.P4055200902222286682

/-!
# A100868: a(n) = Sum_{k>0} k^(2n-1)/phi^(2k) where phi = (1+sqrt(5))/2 = A001622.

The programs for A100868, there is no canonical definition to state claims against.
-/

/-! ## A100868.P12305233597235324897

`A050946(2*(n+1)-1)`
-/

namespace A100868.P12305233597235324897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050946 (2 * (n + 1) - 1)

end

end A100868.P12305233597235324897

/-! ## A100868.P13941803764476481887

`A307361(Δ[n²])`
-/

namespace A100868.P13941803764476481887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307361 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A100868.P13941803764476481887

/-! ## A100868.P7270073760696914026

`A050946(record[xor(1, n)])`
-/

namespace A100868.P7270073760696914026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050946 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A100868.P7270073760696914026

/-! ## A100868.P14242330521744175269

`record[A050946(n+1)/(-1)^n]`
-/

namespace A100868.P14242330521744175269
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A050946 (n + 1) : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100868.P14242330521744175269

/-!
# A100869: Triangle read by rows: T(n,k) = minimal sum of denominators needed to write k/n (for 1 <= k <= n with gcd(k,n) = 1) as a sum of unit fractions, where k/n is in lowest terms.

The programs for A100869, there is no canonical definition to state claims against.
-/

/-! ## A100869.P2796693010427816477

`A111809(2+n)`
-/

namespace A100869.P2796693010427816477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111809 (2 + n)

end

end A100869.P2796693010427816477

/-!
# A100872: a(n) = (1/sqrt(5)) * Sum_{k>0} k^(2n)/phi^(2k) where phi = (1+sqrt(5))/2 = A001622.

The programs for A100872, there is no canonical definition to state claims against.
-/

/-! ## A100872.P2791011842032762758

`A050946(2*(n+1))`
-/

namespace A100872.P2791011842032762758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050946 (2 * (n + 1))

end

end A100872.P2791011842032762758

/-! ## A100872.P4578732847951573586

`A210672(n+1)/2`
-/

namespace A100872.P4578732847951573586
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210672 (n + 1) : ℚ) / 2

end

end A100872.P4578732847951573586

/-! ## A100872.P4166766184655938113

`Δ[∑[A210672(n)]/2]`
-/

namespace A100872.P4166766184655938113
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210672 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100872.P4166766184655938113

/-! ## A100872.P14021198451374941905

`record[A050946(A124625(n))]`
-/

namespace A100872.P14021198451374941905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050946 (A124625 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100872.P14021198451374941905

/-!
# A100873: Pseudotwinprimes p+2 for primes p such that p+2 divides p^(p+2)+2 and p+2 is composite.

The programs for A100873, there is no canonical definition to state claims against.
-/

/-! ## A100873.P3443123935683855553

`p?[A192297(n+1)]+2`
-/

namespace A100873.P3443123935683855553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192297 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 2

end

end A100873.P3443123935683855553

/-! ## A100873.P17105521571704235242

`p?[A001567(n+1)-2]+2`
-/

namespace A100873.P17105521571704235242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 2

end

end A100873.P17105521571704235242

/-! ## A100873.P9296818787087619114

`∩[A001567(n+1), A028815(n)+1]`
-/

namespace A100873.P9296818787087619114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100873.P9296818787087619114

/-! ## A100873.P2001112541951419123

`∩[A000040(n+1)+2, A001567(n+1)]`
-/

namespace A100873.P2001112541951419123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100873.P2001112541951419123

/-! ## A100873.P12948784984594864668

`∩[A001567(n+1), A307750(n+1)+2]`
-/

namespace A100873.P12948784984594864668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307750 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100873.P12948784984594864668

/-!
# A100874: Number of terms of A100873 less than 10^n.

The programs for A100874, there is no canonical definition to state claims against.
-/

/-! ## A100874.P15694192257092119207

`xor(A153241(A096483(n+1)), A245679(n))`
-/

namespace A100874.P15694192257092119207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A153241 (A096483 (n + 1)).toNat) (A245679 n)

end

end A100874.P15694192257092119207

/-! ## A100874.P14316093063107583350

`A104463(A228820(n))+A062728(A254041(n+1))`
-/

namespace A100874.P14316093063107583350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104463 (A228820 n).toNat + A062728 (A254041 (n + 1)).toNat

end

end A100874.P14316093063107583350

/-!
# A100875: Pseudoquadprimes: p+4 for primes p where p+4 divides p^(p+4) + 4 and p+4 is composite.

The programs for A100875, there is no canonical definition to state claims against.
-/

/-! ## A100875.P16680292388262859717

`p?[A020136(n+1)-4]+4`
-/

namespace A100875.P16680292388262859717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020136 (n + 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 4

end

end A100875.P16680292388262859717

/-! ## A100875.P8358563625610745084

`∩[A020136(n+1), A164383(n+1)]`
-/

namespace A100875.P8358563625610745084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164383 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100875.P8358563625610745084

/-! ## A100875.P2910989186845149140

`A007535(p?[A020136(n+1)-4])`
-/

namespace A100875.P2910989186845149140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020136 (n + 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007535 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A100875.P2910989186845149140

/-! ## A100875.P15418933147109413012

`A090085(p?[A020136(n+1)-4])`
-/

namespace A100875.P15418933147109413012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020136 (n + 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090085 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A100875.P15418933147109413012

/-! ## A100875.P10592385842003215098

`A239293(p?[A020136(n+1)-4])`
-/

namespace A100875.P10592385842003215098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020136 (n + 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239293 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A100875.P10592385842003215098

/-!
# A100876: Least number of squares that sum to prime(n).

The programs for A100876, the canonical program `A100876.P16570100526589804960` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100876 has offset 1).

The definition of A100876 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100876.P12293106875700580363

`A002828(A000040(n+1))`
-/

namespace A100876.P12293106875700580363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 (A000040 (n + 1)).toNat

end

end A100876.P12293106875700580363

namespace A100876

/-- `A002828(A000040(n+1))` -/
def P12293106875700580363.Spec : Prop :=
  ∀ n, P12293106875700580363.a n = A100876 (n + 1)

end A100876

/-! ## A100876.P18436254941489360095

`A002828(p?[comp[n²]])`
-/

namespace A100876.P18436254941489360095
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A100876.P18436254941489360095

namespace A100876

/-- `A002828(p?[comp[n²]])` -/
def P18436254941489360095.Spec : Prop :=
  ∀ n, P18436254941489360095.a n = A100876 (n + 1)

end A100876

/-! ## A100876.P11436563210910342323

`4-C(2, A088192(n+1))`
-/

namespace A100876.P11436563210910342323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - (Nat.choose 2 (A088192 (n + 1)).toNat : ℤ)

end

end A100876.P11436563210910342323

namespace A100876

/-- `4-C(2, A088192(n+1))` -/
def P11436563210910342323.Spec : Prop :=
  ∀ n, P11436563210910342323.a n = A100876 (n + 1)

end A100876

/-! ## A100876.P11575697602917239008

`A151925(Δ[A007504(n)])`
-/

namespace A100876.P11575697602917239008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151925 (f1 (n + 1) - f1 n).toNat

end

end A100876.P11575697602917239008

namespace A100876

/-- `A151925(Δ[A007504(n)])` -/
def P11575697602917239008.Spec : Prop :=
  ∀ n, P11575697602917239008.a n = A100876 (n + 1)

end A100876

/-! ## A100876.P16570100526589804960

`A081611(A227471(n+1))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A100876

/-- `A081611(A227471(n+1))` -/
def P16570100526589804960.Spec : Prop :=
  ∀ n, P16570100526589804960.a n = A100876 (n + 1)

theorem P16570100526589804960.correct : P16570100526589804960.Spec := by
  intro n
  simp only [A100876, Nat.add_sub_cancel]

end A100876

/-! ## A100876.P7107753752172137343

`A300404(A023512(n+1))`
-/

namespace A100876.P7107753752172137343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300404 (A023512 (n + 1)).toNat

end

end A100876.P7107753752172137343

namespace A100876

/-- `A300404(A023512(n+1))` -/
def P7107753752172137343.Spec : Prop :=
  ∀ n, P7107753752172137343.a n = A100876 (n + 1)

end A100876

/-! ## A100876.P7582066275260284475

`A161189(A229787(n+1))`
-/

namespace A100876.P7582066275260284475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161189 (A229787 (n + 1)).toNat

end

end A100876.P7582066275260284475

namespace A100876

/-- `A161189(A229787(n+1))` -/
def P7582066275260284475.Spec : Prop :=
  ∀ n, P7582066275260284475.a n = A100876 (n + 1)

end A100876

/-! ## A100876.P15626135384289531663

`A227781(A247159(n+1))`
-/

namespace A100876.P15626135384289531663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227781 (A247159 (n + 1)).toNat

end

end A100876.P15626135384289531663

namespace A100876

/-- `A227781(A247159(n+1))` -/
def P15626135384289531663.Spec : Prop :=
  ∀ n, P15626135384289531663.a n = A100876 (n + 1)

end A100876

/-! ## A100876.P2234150370159398220

`A014499(A239695(A053830(A239695(n+1))))`
-/

namespace A100876.P2234150370159398220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014499 (A239695 (A053830 (A239695 (n + 1)).toNat).toNat).toNat

end

end A100876.P2234150370159398220

namespace A100876

/-- `A014499(A239695(A053830(A239695(n+1))))` -/
def P2234150370159398220.Spec : Prop :=
  ∀ n, P2234150370159398220.a n = A100876 (n + 1)

end A100876

/-!
# A100877: Greater of two consecutive primes of form 4k+3 and 4k+1 respectively.

The programs for A100877, there is no canonical definition to state claims against.
-/

/-! ## A100877.P3909104573401463205

`1+2*A215523(2*(n+1))`
-/

namespace A100877.P3909104573401463205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A215523 (2 * (n + 1))

end

end A100877.P3909104573401463205

/-! ## A100877.P1566306322852079398

`A003961(A100860(1+n))`
-/

namespace A100877.P1566306322852079398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A100860 (1 + n)).toNat

end

end A100877.P1566306322852079398

/-! ## A100877.P11023491539372958529

`A007918(A072568(Δ[n²]))`
-/

namespace A100877.P11023491539372958529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 (A072568 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat

end

end A100877.P11023491539372958529

/-! ## A100877.P5251710759692719606

`A151800(A100860(n+1)+1)`
-/

namespace A100877.P5251710759692719606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A100860 (n + 1) + 1).toNat

end

end A100877.P5251710759692719606

/-! ## A100877.P17133495198754134199

`A037464(A215523(2*(n+1)))`
-/

namespace A100877.P17133495198754134199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037464 (A215523 (2 * (n + 1))).toNat

end

end A100877.P17133495198754134199

/-! ## A100877.P2779280441814095242

`filter[A249735(2*(n+1)), A079260(#)]`
-/

namespace A100877.P2779280441814095242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249735 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079260 (f1 j).toNat = 1) n)

end

end A100877.P2779280441814095242

/-!
# A100879: a(n) = n^sigma(n).

The programs for A100879, the canonical program `A100879.P18333379165810020226` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100879 has offset 1).

The definition of A100879 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A100879.anchor (n : ℕ) : (A100879 (n + 1) : ℚ) = (n + 1 : ℚ) ^ (A000203 (n + 1) : ℤ)` in `Proof.A100.A100879`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100879.P18333379165810020226

`(n+1)^A000203(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A100879

/-- `(n+1)^A000203(n+1)` -/
def P18333379165810020226.Spec : Prop :=
  ∀ n, P18333379165810020226.a n = (A100879 (n + 1) : ℚ)

end A100879

/-! ## A100879.P11854569552070028365

`(1+n)^∑{d}[1+n, #]`
-/

namespace A100879.P11854569552070028365
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) ^ (∑ d ∈ Nat.divisors (f1 n), d)

end

end A100879.P11854569552070028365

namespace A100879

/-- `(1+n)^∑{d}[1+n, #]` -/
def P11854569552070028365.Spec : Prop :=
  ∀ n, (P11854569552070028365.a n : ℤ) = A100879 (n + 1)

end A100879

/-! ## A100879.P2192559423655093729

`∏{d}[1+n, (1+n)^#]`
-/

namespace A100879.P2192559423655093729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), (1 + n) ^ d

end

end A100879.P2192559423655093729

namespace A100879

/-- `∏{d}[1+n, (1+n)^#]` -/
def P2192559423655093729.Spec : Prop :=
  ∀ n, (P2192559423655093729.a n : ℤ) = A100879 (n + 1)

end A100879

/-! ## A100879.P16782669805508633549

`root(n+1, 1/∑{d}[n+1, #])`
-/

namespace A100879.P16782669805508633549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ (1 / (1 / ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) : ℝ))

end

end A100879.P16782669805508633549

namespace A100879

/-- `root(n+1, 1/∑{d}[n+1, #])` -/
def P16782669805508633549.Spec : Prop :=
  ∀ n, P16782669805508633549.a n = (A100879 (n + 1) : ℝ)

end A100879

/-! ## A100879.P2524842761436314657

`∏{d}[n+1, root(n+1, 2/#)]²`
-/

namespace A100879.P2524842761436314657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (∏ d ∈ Nat.divisors (f1 n), (n + 1 : ℝ) ^ (1 / (2 / (d : ℚ) : ℝ))) ^ 2

end

end A100879.P2524842761436314657

namespace A100879

/-- `∏{d}[n+1, root(n+1, 2/#)]²` -/
def P2524842761436314657.Spec : Prop :=
  ∀ n, P2524842761436314657.a n = (A100879 (n + 1) : ℝ)

end A100879

/-!
# A100880: First differences of A100787.

The programs for A100880, there is no canonical definition to state claims against.
-/

/-! ## A100880.P7806137841568428290

`Δ[A100787(1+n)]`
-/

namespace A100880.P7806137841568428290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100787 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100880.P7806137841568428290

/-! ## A100880.P11818687706482464669

`A100787(2+n)-A100787(n+1)`
-/

namespace A100880.P11818687706482464669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100787 (2 + n) - A100787 (n + 1)

end

end A100880.P11818687706482464669

/-!
# A100882: Number of partitions of n in which the sequence of frequencies of the summands is nonincreasing.

The programs for A100882, there is no canonical definition to state claims against.
-/

/-! ## A100882.P9632194271195705849

`A332339(n)+A100910(A283212(n))`
-/

namespace A100882.P9632194271195705849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332339 n + A100910 (A283212 n).toNat

end

end A100882.P9632194271195705849

/-! ## A100882.P9600683152101169868

`A332339(n)+A100910(A061256(n))`
-/

namespace A100882.P9600683152101169868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332339 n + A100910 (A061256 n).toNat

end

end A100882.P9600683152101169868

/-! ## A100882.P6204071810563401219

`A332339(n)+A100910(A120393(n+1))`
-/

namespace A100882.P6204071810563401219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332339 n + A100910 (A120393 (n + 1)).toNat

end

end A100882.P6204071810563401219

/-!
# A100883: Number of partitions of n in which the sequence of frequencies of the summands is nondecreasing.

The programs for A100883, there is no canonical definition to state claims against.
-/

/-! ## A100883.P13420687903633087702

`A357875(A317256(n))`
-/

namespace A100883.P13420687903633087702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357875 (A317256 n).toNat

end

end A100883.P13420687903633087702

/-! ## A100883.P4364598355738938048

`A317256(n)+A144597(A007825(n))`
-/

namespace A100883.P4364598355738938048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317256 n + A144597 (A007825 n).toNat

end

end A100883.P4364598355738938048

/-! ## A100883.P4560278367108961383

`A325135(A294675(2*(n+1)))+A317256(n)`
-/

namespace A100883.P4560278367108961383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325135 (A294675 (2 * (n + 1))).toNat + A317256 n

end

end A100883.P4560278367108961383

/-! ## A100883.P13785305938416357975

`A096532(A357459(n+1))`
-/

namespace A100883.P13785305938416357975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096532 (A357459 (n + 1)).toNat

end

end A100883.P13785305938416357975

/-!
# A100886: Expansion of x*(1+3*x+2*x^2)/((1+x+x^2)*(1-x-x^2)).

The programs for A100886, the canonical program `A100886.P5467426869250509720` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100886 has offset 0).

The definition of A100886 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x+3x^2+2x^3)/(1-x^2-2x^3-x^4))` (program `A100886.P5467426869250509720`, by `A100886.P5467426869250509720.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100886.P5467426869250509720

`ogf((x+3x^2+2x^3)/(1-x^2-2x^3-x^4))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100886

/-- `ogf((x+3x^2+2x^3)/(1-x^2-2x^3-x^4))` -/
def P5467426869250509720.Spec : Prop :=
  ∀ n, P5467426869250509720.a n = A100886 n

theorem P5467426869250509720.correct : P5467426869250509720.Spec := by
  intro n
  simp only [A100886]

end A100886

/-! ## A100886.P7730280681639203741

`a(n-2)+2*a(n-3)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=3`
-/

namespace A100886.P7730280681639203741
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 3] fun n a =>
  a (n - 2) + 2 * a (n - 3) + a (n - 4)

end

end A100886.P7730280681639203741

namespace A100886

/-- `a(n-2)+2*a(n-3)+a(n-4)` -/
def P7730280681639203741.Spec : Prop :=
  ∀ n, (P7730280681639203741.a n : ℤ) = A100886 n

/-- Found by the tactic `generating_function`. -/
theorem P7730280681639203741.correct : P7730280681639203741.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100886, Nat.add_sub_cancel, A100886.P7730280681639203741.a, A100886.P5467426869250509720.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100886

/-! ## A100886.P18428032135932045729

`A000032(n+1)-A366043(n+1)`
-/

namespace A100886.P18428032135932045729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) - A366043 (n + 1)

end

end A100886.P18428032135932045729

namespace A100886

/-- `A000032(n+1)-A366043(n+1)` -/
def P18428032135932045729.Spec : Prop :=
  ∀ n, P18428032135932045729.a n = A100886 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18428032135932045729.correct : P18428032135932045729.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100886] [A100886.P18428032135932045729.a, A100886.P5467426869250509720.a] [A000032, A000032.P8352177345629330861.a, A366043, A366043.P18219701237679968499.a]

end A100886

/-! ## A100886.P3206499537446422530

`A000032(n-1)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A100886.P3206499537446422530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  A000032 (n - 1) + a (n - 3)

end

end A100886.P3206499537446422530

namespace A100886

/-- `A000032(n-1)+a(n-3)` -/
def P3206499537446422530.Spec : Prop :=
  ∀ n, P3206499537446422530.a n = A100886 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3206499537446422530.correct : P3206499537446422530.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100886] [A100886.P3206499537446422530.a, A100886.P5467426869250509720.a] [A000032, A000032.P8352177345629330861.a]

end A100886

/-! ## A100886.P10488312606947545752

`A000045(n)+Δ[A093040(n)]`
-/

namespace A100886.P10488312606947545752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (f1 (n + 1) - f1 n)

end

end A100886.P10488312606947545752

namespace A100886

/-- `A000045(n)+Δ[A093040(n)]` -/
def P10488312606947545752.Spec : Prop :=
  ∀ n, P10488312606947545752.a n = A100886 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10488312606947545752.correct : P10488312606947545752.Spec := by
  sequence_tactic Tactics.window7_closers_references [A100886] [A100886.P10488312606947545752.f1, A100886.P10488312606947545752.a, A100886.P5467426869250509720.a] [A000045, A000045.P11838749114346432762.a, A093040, A093040.P12314796627639220076.a]

end A100886

/-! ## A100886.P16886282520947838454

`A173714(n)+Δ[A002264(n)]`
-/

namespace A100886.P16886282520947838454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173714 n + (f1 (n + 1) - f1 n)

end

end A100886.P16886282520947838454

namespace A100886

/-- `A173714(n)+Δ[A002264(n)]` -/
def P16886282520947838454.Spec : Prop :=
  ∀ n, P16886282520947838454.a n = A100886 n

end A100886

/-! ## A100886.P9007053123613004225

`A173714(n)+Δ[A008620(n)]`
-/

namespace A100886.P9007053123613004225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173714 n + (f1 (n + 1) - f1 n)

end

end A100886.P9007053123613004225

namespace A100886

/-- `A173714(n)+Δ[A008620(n)]` -/
def P9007053123613004225.Spec : Prop :=
  ∀ n, P9007053123613004225.a n = A100886 n

end A100886

/-! ## A100886.P12722521825003159676

`A366043(n+1)-A061347(n+1)`
-/

namespace A100886.P12722521825003159676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366043 (n + 1) - A061347 (n + 1)

end

end A100886.P12722521825003159676

namespace A100886

/-- `A366043(n+1)-A061347(n+1)` -/
def P12722521825003159676.Spec : Prop :=
  ∀ n, P12722521825003159676.a n = A100886 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12722521825003159676.correct : P12722521825003159676.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100886] [A100886.P12722521825003159676.a, A100886.P5467426869250509720.a] [A061347, A061347.P16495184045730708209.a, A366043, A366043.P18219701237679968499.a]

end A100886

/-! ## A100886.P6573560125416095011

`A000045(n)+A094686(n)-A057078(n)`
-/

namespace A100886.P6573560125416095011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A094686 n - A057078 n)

end

end A100886.P6573560125416095011

namespace A100886

/-- `A000045(n)+A094686(n)-A057078(n)` -/
def P6573560125416095011.Spec : Prop :=
  ∀ n, P6573560125416095011.a n = A100886 n

end A100886

/-! ## A100886.P11021030077391948032

`A049347(n+1)+A094686(n)+A000045(n)`
-/

namespace A100886.P11021030077391948032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (n + 1) + (A094686 n + A000045 n)

end

end A100886.P11021030077391948032

namespace A100886

/-- `A049347(n+1)+A094686(n)+A000045(n)` -/
def P11021030077391948032.Spec : Prop :=
  ∀ n, P11021030077391948032.a n = A100886 n

end A100886

/-! ## A100886.P11428865540064049273

`A093040(n+1)+A000045(n)-A093040(n)`
-/

namespace A100886.P11428865540064049273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093040 (n + 1) + (A000045 n - A093040 n)

end

end A100886.P11428865540064049273

namespace A100886

/-- `A093040(n+1)+A000045(n)-A093040(n)` -/
def P11428865540064049273.Spec : Prop :=
  ∀ n, P11428865540064049273.a n = A100886 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11428865540064049273.correct : P11428865540064049273.Spec := by
  sequence_tactic Tactics.window7_closers_references [A100886] [A100886.P11428865540064049273.a, A100886.P5467426869250509720.a] [A000045, A000045.P11838749114346432762.a, A093040, A093040.P12314796627639220076.a]

end A100886

/-! ## A100886.P11061281576538175938

`A093040(n+1)+A212804(n+1)-A093040(n)`
-/

namespace A100886.P11061281576538175938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093040 (n + 1) + (A212804 (n + 1) - A093040 n)

end

end A100886.P11061281576538175938

namespace A100886

/-- `A093040(n+1)+A212804(n+1)-A093040(n)` -/
def P11061281576538175938.Spec : Prop :=
  ∀ n, P11061281576538175938.a n = A100886 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11061281576538175938.correct : P11061281576538175938.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100886, Nat.add_sub_cancel, A100886.P11061281576538175938.a, A100886.P5467426869250509720.a, A093040, A093040.P12314796627639220076.a, A212804, A212804.P11720252403142705008.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 3, 2] [1, 0, -1, -2, -1] [1] [1, 0, -1, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1] [1, -1, -1] [1, 1, 1] [1, 0, -1, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1] [1, 0, -1, -2, -1] [1] [1, 0, -1, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1] [1, 0, -1, -2, -1] [1] [1, 0, -1, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100886

/-! ## A100886.P2248552949038463712

`A000204(n+1)-A366043(n+1)`
-/

namespace A100886.P2248552949038463712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 1) - A366043 (n + 1)

end

end A100886.P2248552949038463712

namespace A100886

/-- `A000204(n+1)-A366043(n+1)` -/
def P2248552949038463712.Spec : Prop :=
  ∀ n, P2248552949038463712.a n = A100886 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2248552949038463712.correct : P2248552949038463712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100886] [A100886.P2248552949038463712.a, A100886.P5467426869250509720.a] [A000204, A000204.P16665566879852712575.a, A366043, A366043.P18219701237679968499.a]

end A100886

/-! ## A100886.P13071705361573162860

`A007040(n+1)/2*A062157(n)²`
-/

namespace A100886.P13071705361573162860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007040 (n + 1) : ℚ) / 2 * (A062157 n ^ 2 : ℚ)

end

end A100886.P13071705361573162860

namespace A100886

/-- `A007040(n+1)/2*A062157(n)²` -/
def P13071705361573162860.Spec : Prop :=
  ∀ n, P13071705361573162860.a n = (A100886 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13071705361573162860.correct : P13071705361573162860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100886] [A100886.P13071705361573162860.a, A100886.P5467426869250509720.a] [A007040, A007040.P8325823664482931972.a, A062157, A062157.P13834877263571195293.a]

end A100886

/-! ## A100886.P5917188967584330462

`(A000032(n+1)-A061347(n+1))/2`
-/

namespace A100886.P5917188967584330462
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (n + 1) - A061347 (n + 1) : ℚ) / 2

end

end A100886.P5917188967584330462

namespace A100886

/-- `(A000032(n+1)-A061347(n+1))/2` -/
def P5917188967584330462.Spec : Prop :=
  ∀ n, P5917188967584330462.a n = (A100886 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5917188967584330462.correct : P5917188967584330462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100886] [A100886.P5917188967584330462.a, A100886.P5467426869250509720.a] [A000032, A000032.P8352177345629330861.a, A061347, A061347.P16495184045730708209.a]

end A100886

/-! ## A100886.P7598661389556706561

`(A000204(n+1)-A061347(n+1))/2`
-/

namespace A100886.P7598661389556706561
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000204 (n + 1) - A061347 (n + 1) : ℚ) / 2

end

end A100886.P7598661389556706561

namespace A100886

/-- `(A000204(n+1)-A061347(n+1))/2` -/
def P7598661389556706561.Spec : Prop :=
  ∀ n, P7598661389556706561.a n = (A100886 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7598661389556706561.correct : P7598661389556706561.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100886] [A100886.P7598661389556706561.a, A100886.P5467426869250509720.a] [A000204, A000204.P16665566879852712575.a, A061347, A061347.P16495184045730708209.a]

end A100886

/-! ## A100886.P1651036182773923999

`(A000032(n+1)-A057079(2*n))/2`
-/

namespace A100886.P1651036182773923999
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (n + 1) - A057079 (2 * n) : ℚ) / 2

end

end A100886.P1651036182773923999

namespace A100886

/-- `(A000032(n+1)-A057079(2*n))/2` -/
def P1651036182773923999.Spec : Prop :=
  ∀ n, P1651036182773923999.a n = (A100886 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P1651036182773923999.correct : P1651036182773923999.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A100886] [A100886.P1651036182773923999.a, A100886.P5467426869250509720.a] [A000032, A000032.P8352177345629330861.a, A057079, A057079.P8845361426589427543.a]

end A100886

/-! ## A100886.P5466178790536502992

`Δ[A000032(n)+a(n-3)]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A100886.P5466178790536502992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  A000032 n + f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100886.P5466178790536502992

namespace A100886

/-- `Δ[A000032(n)+a(n-3)]` -/
def P5466178790536502992.Spec : Prop :=
  ∀ n, P5466178790536502992.a n = A100886 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5466178790536502992.correct : P5466178790536502992.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100886] [A100886.P5466178790536502992.f1, A100886.P5466178790536502992.a, A100886.P5467426869250509720.a] [A000032, A000032.P8352177345629330861.a]

end A100886

/-! ## A100886.P16930472634436571035

`Δ[abs(Δ[A226447(n)])]`
-/

namespace A100886.P16930472634436571035
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226447 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100886.P16930472634436571035

namespace A100886

/-- `Δ[abs(Δ[A226447(n)])]` -/
def P16930472634436571035.Spec : Prop :=
  ∀ n, P16930472634436571035.a n = A100886 n

end A100886

/-! ## A100886.P415637479260872085

`Δ[Δ[A173495(n+3)]]`
-/

namespace A100886.P415637479260872085
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173495 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100886.P415637479260872085

namespace A100886

/-- `Δ[Δ[A173495(n+3)]]` -/
def P415637479260872085.Spec : Prop :=
  ∀ n, P415637479260872085.a n = A100886 n

end A100886

/-!
# A100887: Expansion of (-1+2x+2x^2)/((1+x+x^2)(1-x-x^2)).

The programs for A100887, the canonical program `A100887.P7352177119360271035` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100887 has offset 0).

The definition of A100887 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((-1+2x+2x^2)/(1-x^2-2x^3-x^4))` (program `A100887.P7352177119360271035`, by `A100887.P7352177119360271035.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100887.P7352177119360271035

`ogf((-1+2x+2x^2)/(1-x^2-2x^3-x^4))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100887

/-- `ogf((-1+2x+2x^2)/(1-x^2-2x^3-x^4))` -/
def P7352177119360271035.Spec : Prop :=
  ∀ n, P7352177119360271035.a n = A100887 n

theorem P7352177119360271035.correct : P7352177119360271035.Spec := by
  intro n
  simp only [A100887]

end A100887

/-! ## A100887.P2247402679428395238

`a(n-2)+2*a(n-3)+a(n-4)` with `a(0)=-1, a(1)=2, a(2)=1, a(3)=0`
-/

namespace A100887.P2247402679428395238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 2, 1, 0] fun n a =>
  a (n - 2) + 2 * a (n - 3) + a (n - 4)

end

end A100887.P2247402679428395238

namespace A100887

/-- `a(n-2)+2*a(n-3)+a(n-4)` -/
def P2247402679428395238.Spec : Prop :=
  ∀ n, P2247402679428395238.a n = A100887 n

/-- Found by the tactic `generating_function`. -/
theorem P2247402679428395238.correct : P2247402679428395238.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100887, Nat.add_sub_cancel, A100887.P2247402679428395238.a, A100887.P7352177119360271035.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100887

/-! ## A100887.P11367560882786486899

`A000045(n+1)/2-sqrt(3)*cos(2*π*n/3+π/6)`
-/

namespace A100887.P11367560882786486899
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((A000045 (n + 1) : ℚ) / 2 : ℝ) - Real.sqrt (3 : ℝ) * Real.cos (2 * Real.pi * (n : ℝ) / 3 + Real.pi / 6)

end

end A100887.P11367560882786486899

namespace A100887

/-- `A000045(n+1)/2-sqrt(3)*cos(2*π*n/3+π/6)` -/
def P11367560882786486899.Spec : Prop :=
  ∀ n, P11367560882786486899.a n = (A100887 n : ℝ)

end A100887

/-! ## A100887.P12790379625020288008

`A094686(n)-2*A049347(n)`
-/

namespace A100887.P12790379625020288008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094686 n - 2 * A049347 n

end

end A100887.P12790379625020288008

namespace A100887

/-- `A094686(n)-2*A049347(n)` -/
def P12790379625020288008.Spec : Prop :=
  ∀ n, P12790379625020288008.a n = A100887 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12790379625020288008.correct : P12790379625020288008.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100887] [A100887.P12790379625020288008.a, A100887.P7352177119360271035.a] [A049347, A049347.P9996747395155426839.a, A094686, A094686.P17669754225829605447.a]

end A100887

/-! ## A100887.P6073681605600940546

`A201864(n+1)+A153727(n)-A130196(n+1)`
-/

namespace A100887.P6073681605600940546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201864 (n + 1) + (A153727 n - A130196 (n + 1))

end

end A100887.P6073681605600940546

namespace A100887

/-- `A201864(n+1)+A153727(n)-A130196(n+1)` -/
def P6073681605600940546.Spec : Prop :=
  ∀ n, P6073681605600940546.a n = A100887 n

end A100887

/-! ## A100887.P1207552398626219838

`A004695(n+1)+A011655(n+1)*A099837(n+2)`
-/

namespace A100887.P1207552398626219838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004695 (n + 1) + A011655 (n + 1) * A099837 (n + 2)

end

end A100887.P1207552398626219838

namespace A100887

/-- `A004695(n+1)+A011655(n+1)*A099837(n+2)` -/
def P1207552398626219838.Spec : Prop :=
  ∀ n, P1207552398626219838.a n = A100887 n

end A100887

/-! ## A100887.P10023411882320293857

`Δ[A000045(n)+a(n-3)]` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A100887.P10023411882320293857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n f1 =>
  A000045 n + f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100887.P10023411882320293857

namespace A100887

/-- `Δ[A000045(n)+a(n-3)]` -/
def P10023411882320293857.Spec : Prop :=
  ∀ n, P10023411882320293857.a n = A100887 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10023411882320293857.correct : P10023411882320293857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100887] [A100887.P10023411882320293857.f1, A100887.P10023411882320293857.a, A100887.P7352177119360271035.a] [A000045, A000045.P11838749114346432762.a]

end A100887

/-! ## A100887.P15028815534751951416

`Δ[a(n-3)+abs(A236191(n))]` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A100887.P15028815534751951416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n f1 =>
  f1 (n - 3) + |A236191 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100887.P15028815534751951416

namespace A100887

/-- `Δ[a(n-3)+abs(A236191(n))]` -/
def P15028815534751951416.Spec : Prop :=
  ∀ n, P15028815534751951416.a n = A100887 n

end A100887

/-! ## A100887.P8204804180475571703

`Δ[A093040(n)-A102283(n)]`
-/

namespace A100887.P8204804180475571703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093040 n - A102283 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100887.P8204804180475571703

namespace A100887

/-- `Δ[A093040(n)-A102283(n)]` -/
def P8204804180475571703.Spec : Prop :=
  ∀ n, P8204804180475571703.a n = A100887 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8204804180475571703.correct : P8204804180475571703.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100887, Nat.add_sub_cancel, A100887.P8204804180475571703.f1, A100887.P8204804180475571703.a, A100887.P7352177119360271035.a, A093040, A093040.P12314796627639220076.a, A102283, A102283.P18218274576938374007.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [-1, 2, 2] [1, 0, -1, -2, -1] [1, 0, 0, -1] [1, 0, -1, -3, -1, 1, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 1] [1, 0, -1, -2, -1] [1, 0, 0, -1] [1, 0, -1, -3, -1, 1, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1] [1, 0, -1, -2, -1] [1, 0, 0, -1] [1, 0, -1, -3, -1, 1, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100887

/-! ## A100887.P636835873990852221

`Δ[A093040(n)]-A131713(n)`
-/

namespace A100887.P636835873990852221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A131713 n

end

end A100887.P636835873990852221

namespace A100887

/-- `Δ[A093040(n)]-A131713(n)` -/
def P636835873990852221.Spec : Prop :=
  ∀ n, P636835873990852221.a n = A100887 n

/-- Found by the tactic `common_recurrence`. -/
theorem P636835873990852221.correct : P636835873990852221.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100887, Nat.add_sub_cancel, A100887.P636835873990852221.f1, A100887.P636835873990852221.a, A100887.P7352177119360271035.a, A093040, A093040.P12314796627639220076.a, A131713, A131713.P14902708299758432573.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [-1, 2, 2] [1, 0, -1, -2, -1] [1, 0, 0, -1] [1, 0, -1, -3, -1, 1, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 1] [1, 0, -1, -2, -1] [1, 0, 0, -1] [1, 0, -1, -3, -1, 1, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1] [1, 0, -1, -2, -1] [1, 0, 0, -1] [1, 0, -1, -3, -1, 1, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100887

/-! ## A100887.P3586676739978198981

`Δ[A102283(2*n)+A093040(n)]`
-/

namespace A100887.P3586676739978198981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102283 (2 * n) + A093040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100887.P3586676739978198981

namespace A100887

/-- `Δ[A102283(2*n)+A093040(n)]` -/
def P3586676739978198981.Spec : Prop :=
  ∀ n, P3586676739978198981.a n = A100887 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3586676739978198981.correct : P3586676739978198981.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100887] [A100887.P3586676739978198981.f1, A100887.P3586676739978198981.a, A100887.P7352177119360271035.a] [A093040, A093040.P12314796627639220076.a, A102283, A102283.P18218274576938374007.a]

end A100887

/-! ## A100887.P4658029959170020314

`Δ[Δ[A094686(n+2)]]`
-/

namespace A100887.P4658029959170020314
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094686 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100887.P4658029959170020314

namespace A100887

/-- `Δ[Δ[A094686(n+2)]]` -/
def P4658029959170020314.Spec : Prop :=
  ∀ n, P4658029959170020314.a n = A100887 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4658029959170020314.correct : P4658029959170020314.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100887] [A100887.P4658029959170020314.f2, A100887.P4658029959170020314.f1, A100887.P4658029959170020314.a, A100887.P7352177119360271035.a] [A094686, A094686.P17669754225829605447.a]

end A100887

/-! ## A100887.P8085780838906707909

`Δ[a(n-3)+A022086(n)/3]` with `a(0)=2, a(1)=1, a(2)=3`
-/

namespace A100887.P8085780838906707909
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [2, 1, 3] fun n f1 =>
  f1 (n - 3) + (A022086 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100887.P8085780838906707909

namespace A100887

/-- `Δ[a(n-3)+A022086(n)/3]` -/
def P8085780838906707909.Spec : Prop :=
  ∀ n, P8085780838906707909.a n = (A100887 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8085780838906707909.correct : P8085780838906707909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100887] [A100887.P8085780838906707909.f1, A100887.P8085780838906707909.a, A100887.P7352177119360271035.a] [A022086, A022086.P12032342305681498850.a, A187893, A187893.P11336405958645449488.a]

end A100887

/-! ## A100887.P1129517018735622169

`A000045(n+1)-Δ[Δ[A093040(n+1)]]`
-/

namespace A100887.P1129517018735622169
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093040 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) - (f1 (n + 1) - f1 n)

end

end A100887.P1129517018735622169

namespace A100887

/-- `A000045(n+1)-Δ[Δ[A093040(n+1)]]` -/
def P1129517018735622169.Spec : Prop :=
  ∀ n, P1129517018735622169.a n = A100887 n

end A100887

/-! ## A100887.P18261308294404550392

`Δ[Δ[Δ[A004695(n+4)]]]`
-/

namespace A100887.P18261308294404550392
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004695 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100887.P18261308294404550392

namespace A100887

/-- `Δ[Δ[Δ[A004695(n+4)]]]` -/
def P18261308294404550392.Spec : Prop :=
  ∀ n, P18261308294404550392.a n = A100887 n

end A100887

/-!
# A100888: Expansion of (3+x-x^2)/((1+x+x^2)(1-x-x^2)).

The programs for A100888, the canonical program `A100888.P9087362163447098940` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100888 has offset 0).

The definition of A100888 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((3+x-x^2)/(1-x^2-2x^3-x^4))` (program `A100888.P9087362163447098940`, by `A100888.P9087362163447098940.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100888.P9087362163447098940

`ogf((3+x-x^2)/(1-x^2-2x^3-x^4))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100888

/-- `ogf((3+x-x^2)/(1-x^2-2x^3-x^4))` -/
def P9087362163447098940.Spec : Prop :=
  ∀ n, P9087362163447098940.a n = A100888 n

theorem P9087362163447098940.correct : P9087362163447098940.Spec := by
  intro n
  simp only [A100888]

end A100888

/-! ## A100888.P12314889275048599013

`a(n-2)+2*a(n-3)+a(n-4)` with `a(0)=3, a(1)=1, a(2)=2, a(3)=7`
-/

namespace A100888.P12314889275048599013
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 1, 2, 7] fun n a =>
  a (n - 2) + 2 * a (n - 3) + a (n - 4)

end

end A100888.P12314889275048599013

namespace A100888

/-- `a(n-2)+2*a(n-3)+a(n-4)` -/
def P12314889275048599013.Spec : Prop :=
  ∀ n, (P12314889275048599013.a n : ℤ) = A100888 n

/-- Found by the tactic `generating_function`. -/
theorem P12314889275048599013.correct : P12314889275048599013.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100888, Nat.add_sub_cancel, A100888.P12314889275048599013.a, A100888.P9087362163447098940.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100888

/-! ## A100888.P1118464882775187585

`∑[A000045(n)]+C(gcd(3, n), 2)`
-/

namespace A100888.P1118464882775187585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (Nat.choose (Nat.gcd 3 n) 2 : ℤ)

end

end A100888.P1118464882775187585

namespace A100888

/-- `∑[A000045(n)]+C(gcd(3, n), 2)` -/
def P1118464882775187585.Spec : Prop :=
  ∀ n, P1118464882775187585.a n = A100888 n

end A100888

/-! ## A100888.P14296298739293864983

`A049347(n)+2*A093040(n)`
-/

namespace A100888.P14296298739293864983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 n + 2 * A093040 n

end

end A100888.P14296298739293864983

namespace A100888

/-- `A049347(n)+2*A093040(n)` -/
def P14296298739293864983.Spec : Prop :=
  ∀ n, P14296298739293864983.a n = A100888 n

end A100888

/-! ## A100888.P3691105835193783670

`A000045(n+2)-A131713(n+1)`
-/

namespace A100888.P3691105835193783670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) - A131713 (n + 1)

end

end A100888.P3691105835193783670

namespace A100888

/-- `A000045(n+2)-A131713(n+1)` -/
def P3691105835193783670.Spec : Prop :=
  ∀ n, P3691105835193783670.a n = A100888 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3691105835193783670.correct : P3691105835193783670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100888] [A100888.P3691105835193783670.a, A100888.P9087362163447098940.a] [A000045, A000045.P11838749114346432762.a, A131713, A131713.P14902708299758432573.a]

end A100888

/-! ## A100888.P3015449903272670346

`A102283(n+1)+2*A093040(n)`
-/

namespace A100888.P3015449903272670346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102283 (n + 1) + 2 * A093040 n

end

end A100888.P3015449903272670346

namespace A100888

/-- `A102283(n+1)+2*A093040(n)` -/
def P3015449903272670346.Spec : Prop :=
  ∀ n, P3015449903272670346.a n = A100888 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3015449903272670346.correct : P3015449903272670346.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100888, Nat.add_sub_cancel, A100888.P3015449903272670346.a, A100888.P9087362163447098940.a, A093040, A093040.P12314796627639220076.a, A102283, A102283.P18218274576938374007.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 1, -1] [1, 0, -1, -2, -1] [1, 0, 0, -1] [1, 0, -1, -3, -1, 1, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1] [1, 0, -1, -2, -1] [1, 0, 0, -1] [1, 0, -1, -3, -1, 1, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100888

/-! ## A100888.P745032713851703193

`A000045(n+2)-A061347(n+3)`
-/

namespace A100888.P745032713851703193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) - A061347 (n + 3)

end

end A100888.P745032713851703193

namespace A100888

/-- `A000045(n+2)-A061347(n+3)` -/
def P745032713851703193.Spec : Prop :=
  ∀ n, P745032713851703193.a n = A100888 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P745032713851703193.correct : P745032713851703193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100888] [A100888.P745032713851703193.a, A100888.P9087362163447098940.a] [A000045, A000045.P11838749114346432762.a, A061347, A061347.P16495184045730708209.a]

end A100888

/-! ## A100888.P14132911700484337505

`A087204(2*n)+A000045(n+2)`
-/

namespace A100888.P14132911700484337505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087204 (2 * n) + A000045 (n + 2)

end

end A100888.P14132911700484337505

namespace A100888

/-- `A087204(2*n)+A000045(n+2)` -/
def P14132911700484337505.Spec : Prop :=
  ∀ n, P14132911700484337505.a n = A100888 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14132911700484337505.correct : P14132911700484337505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100888] [A100888.P14132911700484337505.a, A100888.P9087362163447098940.a] [A000045, A000045.P11838749114346432762.a, A087204, A087204.P12496729143361995151.a]

end A100888

/-! ## A100888.P15288899362960332555

`A057079(2*n+1)+A000045(n+2)`
-/

namespace A100888.P15288899362960332555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057079 (2 * n + 1) + A000045 (n + 2)

end

end A100888.P15288899362960332555

namespace A100888

/-- `A057079(2*n+1)+A000045(n+2)` -/
def P15288899362960332555.Spec : Prop :=
  ∀ n, P15288899362960332555.a n = A100888 n

end A100888

/-! ## A100888.P14149809264844491291

`2*A100887(n+1)-A061347(n+1)`
-/

namespace A100888.P14149809264844491291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A100887 (n + 1) - A061347 (n + 1)

end

end A100888.P14149809264844491291

namespace A100888

/-- `2*A100887(n+1)-A061347(n+1)` -/
def P14149809264844491291.Spec : Prop :=
  ∀ n, P14149809264844491291.a n = A100888 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14149809264844491291.correct : P14149809264844491291.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100888, Nat.add_sub_cancel, A100888.P14149809264844491291.a, A100888.P9087362163447098940.a, A061347, A061347.P16495184045730708209.a, A100887, A100887.P7352177119360271035.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 1, -1] [1, 0, -1, -2, -1] [1, 0, 0, -1] [1, 0, -1, -3, -1, 1, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [-1, 2, 2] [1, 0, -1, -2, -1] [1, 0, 0, -1] [1, 0, -1, -3, -1, 1, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100888

/-! ## A100888.P5585004038188125200

`∑[A100887(n+1)]-A100887(n)`
-/

namespace A100888.P5585004038188125200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100887 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A100887 n

end

end A100888.P5585004038188125200

namespace A100888

/-- `∑[A100887(n+1)]-A100887(n)` -/
def P5585004038188125200.Spec : Prop :=
  ∀ n, P5585004038188125200.a n = A100888 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5585004038188125200.correct : P5585004038188125200.Spec := by
  sequence_tactic Tactics.window7_closers_references [A100888] [A100888.P5585004038188125200.f1, A100888.P5585004038188125200.a, A100888.P9087362163447098940.a] [A100887, A100887.P7352177119360271035.a]

end A100888

/-! ## A100888.P11141896250375393012

`Δ[A000045(n+3)+(2*n)%3]`
-/

namespace A100888.P11141896250375393012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 3) + ((2 * n % 3 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100888.P11141896250375393012

namespace A100888

/-- `Δ[A000045(n+3)+(2*n)%3]` -/
def P11141896250375393012.Spec : Prop :=
  ∀ n, P11141896250375393012.a n = A100888 n

end A100888

/-! ## A100888.P18408050003773785686

`Δ[A001911(n)-A010892(4*n)]`
-/

namespace A100888.P18408050003773785686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 n - A010892 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100888.P18408050003773785686

namespace A100888

/-- `Δ[A001911(n)-A010892(4*n)]` -/
def P18408050003773785686.Spec : Prop :=
  ∀ n, P18408050003773785686.a n = A100888 n

end A100888

/-!
# A100891: Prime Padovan numbers.

The programs for A100891, there is no canonical definition to state claims against.
-/

/-! ## A100891.P6570295499941503984

`A000931(A152870(n+2))`
-/

namespace A100891.P6570295499941503984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (A152870 (n + 2)).toNat

end

end A100891.P6570295499941503984

/-! ## A100891.P9399909000722721012

`A228361(A112882(n+2))`
-/

namespace A100891.P9399909000722721012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228361 (A112882 (n + 2)).toNat

end

end A100891.P9399909000722721012

/-! ## A100891.P12451170966097624945

`A127682(2*A112882(n+2))`
-/

namespace A100891.P12451170966097624945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127682 (2 * A112882 (n + 2)).toNat

end

end A100891.P12451170966097624945

/-! ## A100891.P17108931348746923664

`p?[a(n-2)+a(n-3)]` with `a(0)=2, a(1)=3, a(2)=4`
-/

namespace A100891.P17108931348746923664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 3, 4] fun n f1 =>
  f1 (n - 2) + f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A100891.P17108931348746923664

/-!
# A100892: a(n) = (2*n-1) XOR (2*n+1), bitwise.

The programs for A100892, the canonical program `A100892.P5668575000177681908` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100892 has offset 1).

The definition of A100892 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100892.P3495110523297599787

`4*2^val(n+1, 2)-2`
-/

namespace A100892.P3495110523297599787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * 2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℤ) - 2

end

end A100892.P3495110523297599787

namespace A100892

/-- `4*2^val(n+1, 2)-2` -/
def P3495110523297599787.Spec : Prop :=
  ∀ n, P3495110523297599787.a n = A100892 (n + 1)

end A100892

/-! ## A100892.P10416908929018934004

`xor(2*(n+1)-1, 2*(n+1)+1)`
-/

namespace A100892.P10416908929018934004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((2 * (n + 1) : ℤ) - 1) (2 * (n + 1) + 1 : ℤ)

end

end A100892.P10416908929018934004

namespace A100892

/-- `xor(2*(n+1)-1, 2*(n+1)+1)` -/
def P10416908929018934004.Spec : Prop :=
  ∀ n, P10416908929018934004.a n = A100892 (n + 1)

end A100892

/-! ## A100892.P5668575000177681908

`A088837(n+1)-1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A100892

/-- `A088837(n+1)-1` -/
def P5668575000177681908.Spec : Prop :=
  ∀ n, P5668575000177681908.a n = A100892 (n + 1)

theorem P5668575000177681908.correct : P5668575000177681908.Spec := by
  intro n
  simp only [A100892, Nat.add_sub_cancel]

end A100892

/-! ## A100892.P12613580652783494874

`2*A038712(n+1)`
-/

namespace A100892.P12613580652783494874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A038712 (n + 1)

end

end A100892.P12613580652783494874

namespace A100892

/-- `2*A038712(n+1)` -/
def P12613580652783494874.Spec : Prop :=
  ∀ n, P12613580652783494874.a n = A100892 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12613580652783494874.correct : P12613580652783494874.Spec := by
  intro n
  simp only [A100892, Nat.add_sub_cancel, A100892.P12613580652783494874.a, A100892.P5668575000177681908.a, A038712, A038712.P3404197303190209645.a, A088837, A088837.P13542131755671239569.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100892

/-! ## A100892.P9700460559737126623

`4*2^A007814(n+1)-2`
-/

namespace A100892.P9700460559737126623
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 * (2 : ℚ) ^ (A007814 (n + 1) : ℤ) - 2

end

end A100892.P9700460559737126623

namespace A100892

/-- `4*2^A007814(n+1)-2` -/
def P9700460559737126623.Spec : Prop :=
  ∀ n, P9700460559737126623.a n = (A100892 (n + 1) : ℚ)

end A100892

/-! ## A100892.P11051435704635980273

`A074400(n+1)/A000593(n+1)`
-/

namespace A100892.P11051435704635980273
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074400 (n + 1) : ℚ) / (A000593 (n + 1) : ℚ)

end

end A100892.P11051435704635980273

namespace A100892

/-- `A074400(n+1)/A000593(n+1)` -/
def P11051435704635980273.Spec : Prop :=
  ∀ n, P11051435704635980273.a n = (A100892 (n + 1) : ℚ)

end A100892

/-! ## A100892.P9678417020129147861

`2*A000203(n+1)/A000593(n+1)`
-/

namespace A100892.P9678417020129147861
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A000203 (n + 1) : ℚ) / (A000593 (n + 1) : ℚ)

end

end A100892.P9678417020129147861

namespace A100892

/-- `2*A000203(n+1)/A000593(n+1)` -/
def P9678417020129147861.Spec : Prop :=
  ∀ n, P9678417020129147861.a n = (A100892 (n + 1) : ℚ)

end A100892

/-! ## A100892.P12213756483213344758

`2*xor(n, n+1)`
-/

namespace A100892.P12213756483213344758
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.xor n (n + 1)

end

end A100892.P12213756483213344758

namespace A100892

/-- `2*xor(n, n+1)` -/
def P12213756483213344758.Spec : Prop :=
  ∀ n, (P12213756483213344758.a n : ℤ) = A100892 (n + 1)

end A100892

/-! ## A100892.P16341804413064450546

`lcm(2, xor(n, n+1))`
-/

namespace A100892.P16341804413064450546
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (Nat.xor n (n + 1))

end

end A100892.P16341804413064450546

namespace A100892

/-- `lcm(2, xor(n, n+1))` -/
def P16341804413064450546.Spec : Prop :=
  ∀ n, (P16341804413064450546.a n : ℤ) = A100892 (n + 1)

end A100892

/-! ## A100892.P17742158663907891872

`xor(n, n+1)/log2(sqrt(2))`
-/

namespace A100892.P17742158663907891872
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.xor n (n + 1) : ℝ) / Real.logb 2 (Real.sqrt (2 : ℝ))

end

end A100892.P17742158663907891872

namespace A100892

/-- `xor(n, n+1)/log2(sqrt(2))` -/
def P17742158663907891872.Spec : Prop :=
  ∀ n, P17742158663907891872.a n = (A100892 (n + 1) : ℝ)

end A100892

/-! ## A100892.P14481262454654785027

`4*and(n, -(n+2))+2`
-/

namespace A100892.P14481262454654785027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * Int.land (n : ℤ) (-(n + 2 : ℤ)) + 2

end

end A100892.P14481262454654785027

namespace A100892

/-- `4*and(n, -(n+2))+2` -/
def P14481262454654785027.Spec : Prop :=
  ∀ n, P14481262454654785027.a n = A100892 (n + 1)

end A100892

/-! ## A100892.P13078992939258594066

`2/xor(n, n+1)^-1`
-/

namespace A100892.P13078992939258594066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (Nat.xor n (n + 1) : ℚ) ^ (-1 : ℤ)

end

end A100892.P13078992939258594066

namespace A100892

/-- `2/xor(n, n+1)^-1` -/
def P13078992939258594066.Spec : Prop :=
  ∀ n, P13078992939258594066.a n = (A100892 (n + 1) : ℚ)

end A100892

/-! ## A100892.P7232731663333505834

`2^(log2(xor(n, n+1))+1)`
-/

namespace A100892.P7232731663333505834
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (Real.logb 2 (Nat.xor n (n + 1) : ℝ) + 1)

end

end A100892.P7232731663333505834

namespace A100892

/-- `2^(log2(xor(n, n+1))+1)` -/
def P7232731663333505834.Spec : Prop :=
  ∀ n, P7232731663333505834.a n = (A100892 (n + 1) : ℝ)

end A100892

/-! ## A100892.P3880946723542473615

`lcm(4, and(n, -(n+2)))+2`
-/

namespace A100892.P3880946723542473615
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 (Int.land (n : ℤ) (-(n + 2 : ℤ))) + 2

end

end A100892.P3880946723542473615

namespace A100892

/-- `lcm(4, and(n, -(n+2)))+2` -/
def P3880946723542473615.Spec : Prop :=
  ∀ n, (P3880946723542473615.a n : ℤ) = A100892 (n + 1)

end A100892

/-! ## A100892.P14374626385362181770

`∑{d}[xor(n, -(n+2)), #]-1`
-/

namespace A100892.P14374626385362181770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n + 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n).natAbs, d : ℕ) : ℤ) - 1

end

end A100892.P14374626385362181770

namespace A100892

/-- `∑{d}[xor(n, -(n+2)), #]-1` -/
def P14374626385362181770.Spec : Prop :=
  ∀ n, P14374626385362181770.a n = A100892 (n + 1)

end A100892

/-! ## A100892.P63027974903842697

`4*(n-and(n, n+1))+2`
-/

namespace A100892.P63027974903842697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n : ℤ) - (Nat.land n (n + 1) : ℤ)) + 2

end

end A100892.P63027974903842697

namespace A100892

/-- `4*(n-and(n, n+1))+2` -/
def P63027974903842697.Spec : Prop :=
  ∀ n, P63027974903842697.a n = A100892 (n + 1)

end A100892

/-! ## A100892.P7468358572592843670

`abs(2*xor(n, 2*n-(n-1)))`
-/

namespace A100892.P7468358572592843670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 * Int.xor (n : ℤ) ((2 * n : ℤ) - ((n : ℤ) - 1))|

end

end A100892.P7468358572592843670

namespace A100892

/-- `abs(2*xor(n, 2*n-(n-1)))` -/
def P7468358572592843670.Spec : Prop :=
  ∀ n, P7468358572592843670.a n = A100892 (n + 1)

end A100892

/-! ## A100892.P761204237032847982

`2*∑{d}[or(n+1, -(n+1)), #]`
-/

namespace A100892.P761204237032847982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) (-(n + 1 : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A100892.P761204237032847982

namespace A100892

/-- `2*∑{d}[or(n+1, -(n+1)), #]` -/
def P761204237032847982.Spec : Prop :=
  ∀ n, (P761204237032847982.a n : ℤ) = A100892 (n + 1)

end A100892

/-! ## A100892.P4200360357831606722

`A393210(n+1)+1`
-/

namespace A100892.P4200360357831606722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393210 (n + 1) + 1

end

end A100892.P4200360357831606722

namespace A100892

/-- `A393210(n+1)+1` -/
def P4200360357831606722.Spec : Prop :=
  ∀ n, P4200360357831606722.a n = A100892 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4200360357831606722.correct : P4200360357831606722.Spec := by
  intro n
  simp only [A100892, Nat.add_sub_cancel, A100892.P4200360357831606722.a, A100892.P5668575000177681908.a, A088837, A088837.P13542131755671239569.a, A393210, A393210.P3107208145558068616.a, A038712, A038712.P3404197303190209645.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100892

/-! ## A100892.P16062027242732619682

`A059159(n+1)-2`
-/

namespace A100892.P16062027242732619682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059159 (n + 1) - 2

end

end A100892.P16062027242732619682

namespace A100892

/-- `A059159(n+1)-2` -/
def P16062027242732619682.Spec : Prop :=
  ∀ n, P16062027242732619682.a n = A100892 (n + 1)

end A100892

/-!
# A100893: a(n) = smallest n-digit prime formed by appending a digit to a(n-1); a(1) = 2.

The programs for A100893, there is no canonical definition to state claims against.
-/

/-! ## A100893.P7577282637698900911

`ogf((2+3x+3x^2+3x^3+3x^4)/(1-10x))`
-/

namespace A100893.P7577282637698900911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 3, 3, 3, 3] [1, -10] n

end

end A100893.P7577282637698900911

/-!
# A100894: a(n) = smallest n-digit prime formed by appending a digit to a(n-1); a(1) = 3.

The programs for A100894, there is no canonical definition to state claims against.
-/

/-! ## A100894.P15735465516153064518

`ogf((3+x+x^2+9x^3+3x^4)/(1-10x))`
-/

namespace A100894.P15735465516153064518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 1, 1, 9, 3] [1, -10] n

end

end A100894.P15735465516153064518

/-!
# A100895: a(n) = smallest n-digit prime formed by appending a digit to a(n-1); a(1) = 7.

The programs for A100895, there is no canonical definition to state claims against.
-/

/-! ## A100895.P631990098883410493

`∑[ogf((7-6x+8x^2-6x^3)/(1-10x))]`
-/

namespace A100895.P631990098883410493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -6, 8, -6] [1, -10] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100895.P631990098883410493

/-!
# A100896: a(n) has decimal expansion 3nn3.

The programs for A100896, there is no canonical definition to state claims against.
-/

/-! ## A100896.P2065608213158710226

`A102484(n+1)+A100846(n)-A100897(n)`
-/

namespace A100896.P2065608213158710226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102484 (n + 1) + (A100846 n - A100897 n)

end

end A100896.P2065608213158710226

/-!
# A100897: a(n) is the decimal expansion of 7nn7.

The programs for A100897, there is no canonical definition to state claims against.
-/

/-! ## A100897.P15227901541290666332

`A102484(n+1)+A100846(n)-A100896(n)`
-/

namespace A100897.P15227901541290666332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102484 (n + 1) + (A100846 n - A100896 n)

end

end A100897.P15227901541290666332

/-!
# A100898: Triangle read by rows: T(n,k) is the number of k-matchings of the fan graph on n+1 vertices (i.e., the join of the path graph on n vertices with one extra vertex).

The programs for A100898, there is no canonical definition to state claims against.
-/

/-! ## A100898.P15838646210833736271

`A287355(A093127(n+1))`
-/

namespace A100898.P15838646210833736271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287355 (A093127 (n + 1)).toNat

end

end A100898.P15838646210833736271

