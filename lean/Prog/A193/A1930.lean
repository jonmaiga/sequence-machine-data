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
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C049
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A193002: Triangle T(n,k)=0 (k odd), T(0,0)=-3, T(n,0)=1 (n > 0) and T(n,k) = T(n-1,k) - T(n-2,k-2).

The programs for A193002, the canonical program `A193002.P2160559410080569519` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193002 has offset 0).

The definition of A193002 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `T(n-1,k)-T(row(n)-2, col(n)-2)` (program `A193002.P2160559410080569519`, by `A193002.P2160559410080569519.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A193002.P2160559410080569519

`T(n-1,k)-T(row(n)-2, col(n)-2)` with `a(0)=-3, a(1)=1`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193002

/-- `T(n-1,k)-T(row(n)-2, col(n)-2)` -/
def P2160559410080569519.Spec : Prop :=
  ∀ n, P2160559410080569519.a n = A193002 n

theorem P2160559410080569519.correct : P2160559410080569519.Spec := by
  intro n
  simp only [A193002]

end A193002

/-! ## A193002.P8505071790173955326

`2*A192174(n)-A053119(n)`
-/

namespace A193002.P8505071790173955326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192174 n - A053119 n

end

end A193002.P8505071790173955326

namespace A193002

/-- `2*A192174(n)-A053119(n)` -/
def P8505071790173955326.Spec : Prop :=
  ∀ n, P8505071790173955326.a n = A193002 n

end A193002

/-! ## A193002.P11794809204756148334

`A192011(n)-A127672(A061579(n))`
-/

namespace A193002.P11794809204756148334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192011 n - A127672 (A061579 n).toNat

end

end A193002.P11794809204756148334

namespace A193002

/-- `A192011(n)-A127672(A061579(n))` -/
def P11794809204756148334.Spec : Prop :=
  ∀ n, P11794809204756148334.a n = A193002 n

end A193002

/-! ## A193002.P614928421466356519

`2*A192174(n)-A049310(A061579(n))`
-/

namespace A193002.P614928421466356519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192174 n - A049310 (A061579 n).toNat

end

end A193002.P614928421466356519

namespace A193002

/-- `2*A192174(n)-A049310(A061579(n))` -/
def P614928421466356519.Spec : Prop :=
  ∀ n, P614928421466356519.a n = A193002 n

end A193002

/-! ## A193002.P709876958131696133

`A192011(n)-(A133607(n)+A108299(n))`
-/

namespace A193002.P709876958131696133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192011 n - (A133607 n + A108299 n)

end

end A193002.P709876958131696133

namespace A193002

/-- `A192011(n)-(A133607(n)+A108299(n))` -/
def P709876958131696133.Spec : Prop :=
  ∀ n, P709876958131696133.a n = A193002 n

end A193002

/-! ## A193002.P12634834611988282760

`A192011(n)-A127672(A114327(n)+n)`
-/

namespace A193002.P12634834611988282760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192011 n - A127672 (A114327 n + (n : ℤ)).toNat

end

end A193002.P12634834611988282760

namespace A193002

/-- `A192011(n)-A127672(A114327(n)+n)` -/
def P12634834611988282760.Spec : Prop :=
  ∀ n, P12634834611988282760.a n = A193002 n

end A193002

/-! ## A193002.P13483918327922938943

`A192174(n)+A195662(n)-A192011(n)`
-/

namespace A193002.P13483918327922938943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192174 n + (A195662 n - A192011 n)

end

end A193002.P13483918327922938943

namespace A193002

/-- `A192174(n)+A195662(n)-A192011(n)` -/
def P13483918327922938943.Spec : Prop :=
  ∀ n, P13483918327922938943.a n = A193002 n

end A193002

/-! ## A193002.P9053906938368536678

`2*A192174(n)-A259875(A004202(n+1))`
-/

namespace A193002.P9053906938368536678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192174 n - A259875 (A004202 (n + 1)).toNat

end

end A193002.P9053906938368536678

namespace A193002

/-- `2*A192174(n)-A259875(A004202(n+1))` -/
def P9053906938368536678.Spec : Prop :=
  ∀ n, P9053906938368536678.a n = A193002 n

end A193002

/-! ## A193002.P6665375063372524864

`A195673(n)-A192575(n)`
-/

namespace A193002.P6665375063372524864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195673 n - A192575 n

end

end A193002.P6665375063372524864

namespace A193002

/-- `A195673(n)-A192575(n)` -/
def P6665375063372524864.Spec : Prop :=
  ∀ n, P6665375063372524864.a n = A193002 n

end A193002

/-! ## A193002.P3669222083394500748

`A174559(n)-2*A053119(n)`
-/

namespace A193002.P3669222083394500748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174559 n - 2 * A053119 n

end

end A193002.P3669222083394500748

namespace A193002

/-- `A174559(n)-2*A053119(n)` -/
def P3669222083394500748.Spec : Prop :=
  ∀ n, P3669222083394500748.a n = A193002 n

end A193002

/-!
# A193004: Constant term of the reduction by x^2->x+1 of the polynomial p(n,x) defined at Comments.

The programs for A193004, the canonical program `A193004.P14118123259240090036` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193004 has offset 0).

The definition of A193004 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193004.P4756528716463983983

`ogf((1-3x+10x^2-3x^3+x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A193004.P4756528716463983983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 10, -3, 1] [1, -4, 5, -1, -2, 1] n

end

end A193004.P4756528716463983983

namespace A193004

/-- `ogf((1-3x+10x^2-3x^3+x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P4756528716463983983.Spec : Prop :=
  ∀ n, P4756528716463983983.a n = A193004 n

/-- Found by the tactic `generating_function`. -/
theorem P4756528716463983983.correct : P4756528716463983983.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A193004, Nat.add_sub_cancel, A193004.P4756528716463983983.a, A193004.P14118123259240090036.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A193004

/-! ## A193004.P14118123259240090036

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=1, a(1)=1, a(2)=9, a(3)=29, a(4)=75`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193004

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P14118123259240090036.Spec : Prop :=
  ∀ n, P14118123259240090036.a n = A193004 n

theorem P14118123259240090036.correct : P14118123259240090036.Spec := by
  intro n
  simp only [A193004]

end A193004

/-! ## A193004.P5227565678317964229

`∑[∑[a(n-1)+a(n-2)+6]]-A000045(n)` with `a(0)=1, a(1)=0`
-/

namespace A193004.P5227565678317964229
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  f2 (n - 1) + (f2 (n - 2) + 6)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A000045 n

end

end A193004.P5227565678317964229

namespace A193004

/-- `∑[∑[a(n-1)+a(n-2)+6]]-A000045(n)` -/
def P5227565678317964229.Spec : Prop :=
  ∀ n, P5227565678317964229.a n = A193004 n

end A193004

/-! ## A193004.P17075076119411453132

`A193006(n)+A000045(n)`
-/

namespace A193004.P17075076119411453132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193006 n + A000045 n

end

end A193004.P17075076119411453132

namespace A193004

/-- `A193006(n)+A000045(n)` -/
def P17075076119411453132.Spec : Prop :=
  ∀ n, P17075076119411453132.a n = A193004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17075076119411453132.correct : P17075076119411453132.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193004] [A193004.P17075076119411453132.a, A193004.P14118123259240090036.a] [A000045, A000045.P11838749114346432762.a, A193006, A193006.P2425708564637493765.a]

end A193004

/-! ## A193004.P6988191608831126081

`A193008(n)-A000045(n)`
-/

namespace A193004.P6988191608831126081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193008 n - A000045 n

end

end A193004.P6988191608831126081

namespace A193004

/-- `A193008(n)-A000045(n)` -/
def P6988191608831126081.Spec : Prop :=
  ∀ n, P6988191608831126081.a n = A193004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6988191608831126081.correct : P6988191608831126081.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193004] [A193004.P6988191608831126081.a, A193004.P14118123259240090036.a] [A000045, A000045.P11838749114346432762.a, A193008, A193008.P5745610349608384695.a]

end A193004

/-! ## A193004.P13272413925301163226

`A193008(n)-Δ[A001595(n)/2]`
-/

namespace A193004.P13272413925301163226
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001595 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193008 n : ℚ) - (f1 (n + 1) - f1 n)

end

end A193004.P13272413925301163226

namespace A193004

/-- `A193008(n)-Δ[A001595(n)/2]` -/
def P13272413925301163226.Spec : Prop :=
  ∀ n, P13272413925301163226.a n = (A193004 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13272413925301163226.correct : P13272413925301163226.Spec := by
  sequence_tactic Tactics.window7_closers_references [A193004] [A193004.P13272413925301163226.f1, A193004.P13272413925301163226.a, A193004.P14118123259240090036.a] [A001595, A001595.P7415644279485961533.a, A193008, A193008.P5745610349608384695.a]

end A193004

/-! ## A193004.P4560265253751588319

`Δ[A193005(n)]`
-/

namespace A193004.P4560265253751588319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193005 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193004.P4560265253751588319

namespace A193004

/-- `Δ[A193005(n)]` -/
def P4560265253751588319.Spec : Prop :=
  ∀ n, P4560265253751588319.a n = A193004 n

end A193004

/-! ## A193004.P14003682960093152282

`A000045(n)+Δ[A193007(n)]`
-/

namespace A193004.P14003682960093152282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (f1 (n + 1) - f1 n)

end

end A193004.P14003682960093152282

namespace A193004

/-- `A000045(n)+Δ[A193007(n)]` -/
def P14003682960093152282.Spec : Prop :=
  ∀ n, P14003682960093152282.a n = A193004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14003682960093152282.correct : P14003682960093152282.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193004] [A193004.P14003682960093152282.f1, A193004.P14003682960093152282.a, A193004.P14118123259240090036.a] [A000045, A000045.P11838749114346432762.a, A193007, A193007.P5323247498261827952.a]

end A193004

/-! ## A193004.P4773206896493437054

`A193005(n+1)-A193005(n)`
-/

namespace A193004.P4773206896493437054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193005 (n + 1) - A193005 n

end

end A193004.P4773206896493437054

namespace A193004

/-- `A193005(n+1)-A193005(n)` -/
def P4773206896493437054.Spec : Prop :=
  ∀ n, P4773206896493437054.a n = A193004 n

end A193004

/-! ## A193004.P11898203344019147284

`A193041(n+1)-(A193041(n)+A000045(n))`
-/

namespace A193004.P11898203344019147284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193041 (n + 1) - (A193041 n + A000045 n)

end

end A193004.P11898203344019147284

namespace A193004

/-- `A193041(n+1)-(A193041(n)+A000045(n))` -/
def P11898203344019147284.Spec : Prop :=
  ∀ n, P11898203344019147284.a n = A193004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11898203344019147284.correct : P11898203344019147284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193004] [A193004.P11898203344019147284.a, A193004.P14118123259240090036.a] [A000045, A000045.P11838749114346432762.a, A193041, A193041.P5100362341602035009.a]

end A193004

/-!
# A193005: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined at Comments.

The programs for A193005, the canonical program `A193005.P13670215407463304369` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193005 has offset 0).

The definition of A193005 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193005.P13670215407463304369

`10*A000045(n+4)+4*A000045(n+5)-50-24*n-6*n²-n^3`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A193005

/-- `10*A000045(n+4)+4*A000045(n+5)-50-24*n-6*n²-n^3` -/
def P13670215407463304369.Spec : Prop :=
  ∀ n, P13670215407463304369.a n = A193005 n

theorem P13670215407463304369.correct : P13670215407463304369.Spec := by
  intro n
  simp only [A193005]

end A193005

/-! ## A193005.P2944768407677946067

`ogf((x-3x^2+10x^3-3x^4+x^5)/(1-5x+9x^2-6x^3-x^4+3x^5-x^6))`
-/

namespace A193005.P2944768407677946067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -3, 10, -3, 1] [1, -5, 9, -6, -1, 3, -1] n

end

end A193005.P2944768407677946067

namespace A193005

/-- `ogf((x-3x^2+10x^3-3x^4+x^5)/(1-5x+9x^2-6x^3-x^4+3x^5-x^6))` -/
def P2944768407677946067.Spec : Prop :=
  ∀ n, P2944768407677946067.a n = A193005 n

end A193005

/-! ## A193005.P18273417435065265651

`(n-1)^3+a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A193005.P18273417435065265651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((n : ℤ) - 1) ^ 3 + (a (n - 1) + a (n - 2))

end

end A193005.P18273417435065265651

namespace A193005

/-- `(n-1)^3+a(n-1)+a(n-2)` -/
def P18273417435065265651.Spec : Prop :=
  ∀ n, P18273417435065265651.a n = A193005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18273417435065265651.correct : P18273417435065265651.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193005] [A193005.P18273417435065265651.a, A193005.P13670215407463304369.a] [A000045, A000045.P11838749114346432762.a]

end A193005

/-! ## A193005.P16342127031583934843

`a(n-1)-((1-n)^3-a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A193005.P16342127031583934843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) - ((1 - (n : ℤ)) ^ 3 - a (n - 2))

end

end A193005.P16342127031583934843

namespace A193005

/-- `a(n-1)-((1-n)^3-a(n-2))` -/
def P16342127031583934843.Spec : Prop :=
  ∀ n, P16342127031583934843.a n = A193005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16342127031583934843.correct : P16342127031583934843.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193005] [A193005.P16342127031583934843.a, A193005.P13670215407463304369.a] [A000045, A000045.P11838749114346432762.a]

end A193005

/-! ## A193005.P3699540740465270460

`A193004(n+1)-(n+1)^3`
-/

namespace A193005.P3699540740465270460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193004 (n + 1) - ((n + 1) ^ 3 : ℤ)

end

end A193005.P3699540740465270460

namespace A193005

/-- `A193004(n+1)-(n+1)^3` -/
def P3699540740465270460.Spec : Prop :=
  ∀ n, P3699540740465270460.a n = A193005 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3699540740465270460.correct : P3699540740465270460.Spec := by
  sequence_tactic Tactics.window7_closers_references [A193005] [A193005.P3699540740465270460.a, A193005.P13670215407463304369.a] [A000045, A000045.P11838749114346432762.a, A193004, A193004.P14118123259240090036.a]

end A193005

/-! ## A193005.P16728764920967281161

`A193007(n)+A000071(n+1)`
-/

namespace A193005.P16728764920967281161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193007 n + A000071 (n + 1)

end

end A193005.P16728764920967281161

namespace A193005

/-- `A193007(n)+A000071(n+1)` -/
def P16728764920967281161.Spec : Prop :=
  ∀ n, P16728764920967281161.a n = A193005 n

end A193005

/-! ## A193005.P15257187311389929585

`A193041(n)-A000071(n+1)`
-/

namespace A193005.P15257187311389929585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193041 n - A000071 (n + 1)

end

end A193005.P15257187311389929585

namespace A193005

/-- `A193041(n)-A000071(n+1)` -/
def P15257187311389929585.Spec : Prop :=
  ∀ n, P15257187311389929585.a n = A193005 n

end A193005

/-! ## A193005.P17683596981300218815

`A000045(n+1)+A193007(n)-1`
-/

namespace A193005.P17683596981300218815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A193007 n - 1)

end

end A193005.P17683596981300218815

namespace A193005

/-- `A000045(n+1)+A193007(n)-1` -/
def P17683596981300218815.Spec : Prop :=
  ∀ n, P17683596981300218815.a n = A193005 n

end A193005

/-! ## A193005.P13420026139263197110

`A193007(n)+A019274(n+1)/2`
-/

namespace A193005.P13420026139263197110
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193007 n : ℚ) + (A019274 (n + 1) : ℚ) / 2

end

end A193005.P13420026139263197110

namespace A193005

/-- `A193007(n)+A019274(n+1)/2` -/
def P13420026139263197110.Spec : Prop :=
  ∀ n, P13420026139263197110.a n = (A193005 n : ℚ)

end A193005

/-! ## A193005.P10325004764057892975

`A193041(n)-A019274(n+1)/2`
-/

namespace A193005.P10325004764057892975
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193041 n : ℚ) - (A019274 (n + 1) : ℚ) / 2

end

end A193005.P10325004764057892975

namespace A193005

/-- `A193041(n)-A019274(n+1)/2` -/
def P10325004764057892975.Spec : Prop :=
  ∀ n, P10325004764057892975.a n = (A193005 n : ℚ)

end A193005

/-! ## A193005.P11519251966483535898

`A001924(n)+A193007(n)-A104161(n)`
-/

namespace A193005.P11519251966483535898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 n + (A193007 n - A104161 n)

end

end A193005.P11519251966483535898

namespace A193005

/-- `A001924(n)+A193007(n)-A104161(n)` -/
def P11519251966483535898.Spec : Prop :=
  ∀ n, P11519251966483535898.a n = A193005 n

end A193005

/-! ## A193005.P1451031824827052675

`∑[A193004(n)]-A193004(n)`
-/

namespace A193005.P1451031824827052675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193004 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A193004 n

end

end A193005.P1451031824827052675

namespace A193005

/-- `∑[A193004(n)]-A193004(n)` -/
def P1451031824827052675.Spec : Prop :=
  ∀ n, P1451031824827052675.a n = A193005 n

end A193005

/-!
# A193006: Constant term of the reduction by x^2->x+1 of the polynomial p(n,x) defined at Comments.

The programs for A193006, the canonical program `A193006.P2425708564637493765` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193006 has offset 0).

The definition of A193006 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193006.P17827717607694054950

`ogf((1-4x+13x^2-6x^3+2x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A193006.P17827717607694054950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 13, -6, 2] [1, -4, 5, -1, -2, 1] n

end

end A193006.P17827717607694054950

namespace A193006

/-- `ogf((1-4x+13x^2-6x^3+2x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P17827717607694054950.Spec : Prop :=
  ∀ n, P17827717607694054950.a n = A193006 n

/-- Found by the tactic `generating_function`. -/
theorem P17827717607694054950.correct : P17827717607694054950.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A193006, Nat.add_sub_cancel, A193006.P17827717607694054950.a, A193006.P2425708564637493765.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A193006

/-! ## A193006.P2425708564637493765

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=1, a(1)=0, a(2)=8, a(3)=27, a(4)=72`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193006

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P2425708564637493765.Spec : Prop :=
  ∀ n, P2425708564637493765.a n = A193006 n

theorem P2425708564637493765.correct : P2425708564637493765.Spec := by
  intro n
  simp only [A193006]

end A193006

/-! ## A193006.P12243044651654349207

`A193004(n)-A000045(n)`
-/

namespace A193006.P12243044651654349207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193004 n - A000045 n

end

end A193006.P12243044651654349207

namespace A193006

/-- `A193004(n)-A000045(n)` -/
def P12243044651654349207.Spec : Prop :=
  ∀ n, P12243044651654349207.a n = A193006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12243044651654349207.correct : P12243044651654349207.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193006] [A193006.P12243044651654349207.a, A193006.P2425708564637493765.a] [A000045, A000045.P11838749114346432762.a, A193004, A193004.P14118123259240090036.a]

end A193006

/-! ## A193006.P12045506859123798944

`A193004(n)-abs(A236191(n))`
-/

namespace A193006.P12045506859123798944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193004 n - |A236191 n|

end

end A193006.P12045506859123798944

namespace A193006

/-- `A193004(n)-abs(A236191(n))` -/
def P12045506859123798944.Spec : Prop :=
  ∀ n, P12045506859123798944.a n = A193006 n

end A193006

/-! ## A193006.P13063295411073164850

`A193008(n)-Δ[A001595(n)]`
-/

namespace A193006.P13063295411073164850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193008 n - (f1 (n + 1) - f1 n)

end

end A193006.P13063295411073164850

namespace A193006

/-- `A193008(n)-Δ[A001595(n)]` -/
def P13063295411073164850.Spec : Prop :=
  ∀ n, P13063295411073164850.a n = A193006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13063295411073164850.correct : P13063295411073164850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193006] [A193006.P13063295411073164850.f1, A193006.P13063295411073164850.a, A193006.P2425708564637493765.a] [A001595, A001595.P7415644279485961533.a, A193008, A193008.P5745610349608384695.a]

end A193006

/-! ## A193006.P4393258453875502462

`A193008(n)-2*A000045(n)`
-/

namespace A193006.P4393258453875502462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193008 n - 2 * A000045 n

end

end A193006.P4393258453875502462

namespace A193006

/-- `A193008(n)-2*A000045(n)` -/
def P4393258453875502462.Spec : Prop :=
  ∀ n, P4393258453875502462.a n = A193006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4393258453875502462.correct : P4393258453875502462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193006] [A193006.P4393258453875502462.a, A193006.P2425708564637493765.a] [A000045, A000045.P11838749114346432762.a, A193008, A193008.P5745610349608384695.a]

end A193006

/-! ## A193006.P632785183785094945

`A193004(n)-Δ[A000071(n+1)]`
-/

namespace A193006.P632785183785094945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193004 n - (f1 (n + 1) - f1 n)

end

end A193006.P632785183785094945

namespace A193006

/-- `A193004(n)-Δ[A000071(n+1)]` -/
def P632785183785094945.Spec : Prop :=
  ∀ n, P632785183785094945.a n = A193006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P632785183785094945.correct : P632785183785094945.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193006] [A193006.P632785183785094945.f1, A193006.P632785183785094945.a, A193006.P2425708564637493765.a] [A000071, A000071.P17543778731970887199.a, A193004, A193004.P14118123259240090036.a, A000045, A000045.P11838749114346432762.a]

end A193006

/-! ## A193006.P11698688544040820541

`Δ[A193007(n)]`
-/

namespace A193006.P11698688544040820541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193006.P11698688544040820541

namespace A193006

/-- `Δ[A193007(n)]` -/
def P11698688544040820541.Spec : Prop :=
  ∀ n, P11698688544040820541.a n = A193006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11698688544040820541.correct : P11698688544040820541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193006] [A193006.P11698688544040820541.f1, A193006.P11698688544040820541.a, A193006.P2425708564637493765.a] [A193007, A193007.P5323247498261827952.a]

end A193006

/-! ## A193006.P4684021941008943485

`Δ[A193005(n)]-A000045(n)`
-/

namespace A193006.P4684021941008943485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193005 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000045 n

end

end A193006.P4684021941008943485

namespace A193006

/-- `Δ[A193005(n)]-A000045(n)` -/
def P4684021941008943485.Spec : Prop :=
  ∀ n, P4684021941008943485.a n = A193006 n

end A193006

/-! ## A193006.P404531161804423293

`A193007(n+1)-A193007(n)`
-/

namespace A193006.P404531161804423293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193007 (n + 1) - A193007 n

end

end A193006.P404531161804423293

namespace A193006

/-- `A193007(n+1)-A193007(n)` -/
def P404531161804423293.Spec : Prop :=
  ∀ n, P404531161804423293.a n = A193006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P404531161804423293.correct : P404531161804423293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193006] [A193006.P404531161804423293.a, A193006.P2425708564637493765.a] [A193007, A193007.P5323247498261827952.a]

end A193006

/-! ## A193006.P3140350770187677005

`Δ[A193005(n)-A000071(n+1)]`
-/

namespace A193006.P3140350770187677005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193005 n - A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193006.P3140350770187677005

namespace A193006

/-- `Δ[A193005(n)-A000071(n+1)]` -/
def P3140350770187677005.Spec : Prop :=
  ∀ n, P3140350770187677005.a n = A193006 n

end A193006

/-! ## A193006.P6933928054703102309

`A193005(n+1)-(A193005(n)+A000045(n))`
-/

namespace A193006.P6933928054703102309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193005 (n + 1) - (A193005 n + A000045 n)

end

end A193006.P6933928054703102309

namespace A193006

/-- `A193005(n+1)-(A193005(n)+A000045(n))` -/
def P6933928054703102309.Spec : Prop :=
  ∀ n, P6933928054703102309.a n = A193006 n

end A193006

/-!
# A193007: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined at Comments.

The programs for A193007, the canonical program `A193007.P5323247498261827952` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193007 has offset 0).

The definition of A193007 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193007.P5323247498261827952

`ogf((x-4x^2+13x^3-6x^4+2x^5)/(1-5x+9x^2-6x^3-x^4+3x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193007

/-- `ogf((x-4x^2+13x^3-6x^4+2x^5)/(1-5x+9x^2-6x^3-x^4+3x^5-x^6))` -/
def P5323247498261827952.Spec : Prop :=
  ∀ n, P5323247498261827952.a n = A193007 n

theorem P5323247498261827952.correct : P5323247498261827952.Spec := by
  intro n
  simp only [A193007]

end A193007

/-! ## A193007.P7217741966688429233

`∑[A193006(abs(1-n))]`
-/

namespace A193007.P7217741966688429233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193006 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193007.P7217741966688429233

namespace A193007

/-- `∑[A193006(abs(1-n))]` -/
def P7217741966688429233.Spec : Prop :=
  ∀ n, P7217741966688429233.a n = A193007 n

end A193007

/-! ## A193007.P1409511156150540493

`A193006(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A193007.P1409511156150540493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A193006 (n - 1) + a (n - 1)

end

end A193007.P1409511156150540493

namespace A193007

/-- `A193006(n-1)+a(n-1)` -/
def P1409511156150540493.Spec : Prop :=
  ∀ n, P1409511156150540493.a n = A193007 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1409511156150540493.correct : P1409511156150540493.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193007] [A193007.P1409511156150540493.a, A193007.P5323247498261827952.a] [A193006, A193006.P2425708564637493765.a]

end A193007

/-! ## A193007.P982929134648246429

`A193005(n)-A000071(n+1)`
-/

namespace A193007.P982929134648246429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193005 n - A000071 (n + 1)

end

end A193007.P982929134648246429

namespace A193007

/-- `A193005(n)-A000071(n+1)` -/
def P982929134648246429.Spec : Prop :=
  ∀ n, P982929134648246429.a n = A193007 n

end A193007

/-! ## A193007.P6255213537483575811

`A193041(n)-A019274(n+1)`
-/

namespace A193007.P6255213537483575811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193041 n - A019274 (n + 1)

end

end A193007.P6255213537483575811

namespace A193007

/-- `A193041(n)-A019274(n+1)` -/
def P6255213537483575811.Spec : Prop :=
  ∀ n, P6255213537483575811.a n = A193007 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6255213537483575811.correct : P6255213537483575811.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193007] [A193007.P6255213537483575811.a, A193007.P5323247498261827952.a] [A019274, A019274.P14139806031149399444.a, A193041, A193041.P5100362341602035009.a]

end A193007

/-! ## A193007.P126785791019228159

`A193005(n)+1-A000045(n+1)`
-/

namespace A193007.P126785791019228159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193005 n + (1 - A000045 (n + 1))

end

end A193007.P126785791019228159

namespace A193007

/-- `A193005(n)+1-A000045(n+1)` -/
def P126785791019228159.Spec : Prop :=
  ∀ n, P126785791019228159.a n = A193007 n

end A193007

/-! ## A193007.P14113069463184297674

`A193041(n)-2*A000071(n+1)`
-/

namespace A193007.P14113069463184297674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193041 n - 2 * A000071 (n + 1)

end

end A193007.P14113069463184297674

namespace A193007

/-- `A193041(n)-2*A000071(n+1)` -/
def P14113069463184297674.Spec : Prop :=
  ∀ n, P14113069463184297674.a n = A193007 n

end A193007

/-! ## A193007.P2654426438540690458

`∑[A193006(n)]-A193006(n)`
-/

namespace A193007.P2654426438540690458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193006 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A193006 n

end

end A193007.P2654426438540690458

namespace A193007

/-- `∑[A193006(n)]-A193006(n)` -/
def P2654426438540690458.Spec : Prop :=
  ∀ n, P2654426438540690458.a n = A193007 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2654426438540690458.correct : P2654426438540690458.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193007] [A193007.P2654426438540690458.f1, A193007.P2654426438540690458.a, A193007.P5323247498261827952.a] [A193006, A193006.P2425708564637493765.a]

end A193007

/-!
# A193008: Constant term of the reduction by x^2->x+1 of the polynomial p(n,x) defined at Comments.

The programs for A193008, the canonical program `A193008.P5745610349608384695` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193008 has offset 0).

The definition of A193008 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193008.P12917048695057601078

`ogf((1-2x+7x^2)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A193008.P12917048695057601078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 7] [1, -4, 5, -1, -2, 1] n

end

end A193008.P12917048695057601078

namespace A193008

/-- `ogf((1-2x+7x^2)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P12917048695057601078.Spec : Prop :=
  ∀ n, P12917048695057601078.a n = A193008 n

/-- Found by the tactic `generating_function`. -/
theorem P12917048695057601078.correct : P12917048695057601078.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A193008, Nat.add_sub_cancel, A193008.P12917048695057601078.a, A193008.P5745610349608384695.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A193008

/-! ## A193008.P5745610349608384695

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=1, a(1)=2, a(2)=10, a(3)=31, a(4)=78`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193008

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P5745610349608384695.Spec : Prop :=
  ∀ n, P5745610349608384695.a n = A193008 n

theorem P5745610349608384695.correct : P5745610349608384695.Spec := by
  intro n
  simp only [A193008]

end A193008

/-! ## A193008.P14173500805697715061

`∑[∑[a(n-1)+a(n-2)+6]]` with `a(0)=1, a(1)=0`
-/

namespace A193008.P14173500805697715061
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  f2 (n - 1) + (f2 (n - 2) + 6)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193008.P14173500805697715061

namespace A193008

/-- `∑[∑[a(n-1)+a(n-2)+6]]` -/
def P14173500805697715061.Spec : Prop :=
  ∀ n, (P14173500805697715061.a n : ℤ) = A193008 n

end A193008

/-! ## A193008.P14663288615408225089

`A193004(n)+A000045(n)`
-/

namespace A193008.P14663288615408225089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193004 n + A000045 n

end

end A193008.P14663288615408225089

namespace A193008

/-- `A193004(n)+A000045(n)` -/
def P14663288615408225089.Spec : Prop :=
  ∀ n, P14663288615408225089.a n = A193008 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14663288615408225089.correct : P14663288615408225089.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193008] [A193008.P14663288615408225089.a, A193008.P5745610349608384695.a] [A000045, A000045.P11838749114346432762.a, A193004, A193004.P14118123259240090036.a]

end A193008

/-! ## A193008.P9563360492083407589

`A193004(n)+abs(A236191(n))`
-/

namespace A193008.P9563360492083407589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193004 n + |A236191 n|

end

end A193008.P9563360492083407589

namespace A193008

/-- `A193004(n)+abs(A236191(n))` -/
def P9563360492083407589.Spec : Prop :=
  ∀ n, P9563360492083407589.a n = A193008 n

end A193008

/-! ## A193008.P5722873387133361912

`A193006(n)+2*A000045(n)`
-/

namespace A193008.P5722873387133361912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193006 n + 2 * A000045 n

end

end A193008.P5722873387133361912

namespace A193008

/-- `A193006(n)+2*A000045(n)` -/
def P5722873387133361912.Spec : Prop :=
  ∀ n, P5722873387133361912.a n = A193008 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5722873387133361912.correct : P5722873387133361912.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193008] [A193008.P5722873387133361912.a, A193008.P5745610349608384695.a] [A000045, A000045.P11838749114346432762.a, A193006, A193006.P2425708564637493765.a]

end A193008

/-! ## A193008.P5239958367902845956

`A193004(n)+Δ[A000071(n+1)]`
-/

namespace A193008.P5239958367902845956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193004 n + (f1 (n + 1) - f1 n)

end

end A193008.P5239958367902845956

namespace A193008

/-- `A193004(n)+Δ[A000071(n+1)]` -/
def P5239958367902845956.Spec : Prop :=
  ∀ n, P5239958367902845956.a n = A193008 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5239958367902845956.correct : P5239958367902845956.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193008] [A193008.P5239958367902845956.f1, A193008.P5239958367902845956.a, A193008.P5745610349608384695.a] [A000071, A000071.P17543778731970887199.a, A193004, A193004.P14118123259240090036.a, A000045, A000045.P11838749114346432762.a]

end A193008

/-! ## A193008.P10208680915267115659

`A192389(n+1)+A192976(n+1)-A192951(n+1)`
-/

namespace A193008.P10208680915267115659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192389 (n + 1) + (A192976 (n + 1) - A192951 (n + 1))

end

end A193008.P10208680915267115659

namespace A193008

/-- `A192389(n+1)+A192976(n+1)-A192951(n+1)` -/
def P10208680915267115659.Spec : Prop :=
  ∀ n, P10208680915267115659.a n = A193008 n

end A193008

/-! ## A193008.P12204649350026805020

`Δ[A193041(n)]`
-/

namespace A193008.P12204649350026805020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193008.P12204649350026805020

namespace A193008

/-- `Δ[A193041(n)]` -/
def P12204649350026805020.Spec : Prop :=
  ∀ n, P12204649350026805020.a n = A193008 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12204649350026805020.correct : P12204649350026805020.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193008] [A193008.P12204649350026805020.f1, A193008.P12204649350026805020.a, A193008.P5745610349608384695.a] [A193041, A193041.P5100362341602035009.a]

end A193008

/-! ## A193008.P18317646560609094740

`A000045(n)+Δ[A193005(n)]`
-/

namespace A193008.P18317646560609094740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193005 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (f1 (n + 1) - f1 n)

end

end A193008.P18317646560609094740

namespace A193008

/-- `A000045(n)+Δ[A193005(n)]` -/
def P18317646560609094740.Spec : Prop :=
  ∀ n, P18317646560609094740.a n = A193008 n

end A193008

/-! ## A193008.P10797649066004232429

`A193041(n+1)-A193041(n)`
-/

namespace A193008.P10797649066004232429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193041 (n + 1) - A193041 n

end

end A193008.P10797649066004232429

namespace A193008

/-- `A193041(n+1)-A193041(n)` -/
def P10797649066004232429.Spec : Prop :=
  ∀ n, P10797649066004232429.a n = A193008 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10797649066004232429.correct : P10797649066004232429.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193008] [A193008.P10797649066004232429.a, A193008.P5745610349608384695.a] [A193041, A193041.P5100362341602035009.a]

end A193008

/-! ## A193008.P4592634195613794164

`Δ[A193005(n)+A000071(n+1)]`
-/

namespace A193008.P4592634195613794164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193005 n + A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193008.P4592634195613794164

namespace A193008

/-- `Δ[A193005(n)+A000071(n+1)]` -/
def P4592634195613794164.Spec : Prop :=
  ∀ n, P4592634195613794164.a n = A193008 n

end A193008

/-! ## A193008.P9841623375270854305

`Δ[A193007(n)]+2*A000045(n)`
-/

namespace A193008.P9841623375270854305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2 * A000045 n

end

end A193008.P9841623375270854305

namespace A193008

/-- `Δ[A193007(n)]+2*A000045(n)` -/
def P9841623375270854305.Spec : Prop :=
  ∀ n, P9841623375270854305.a n = A193008 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9841623375270854305.correct : P9841623375270854305.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193008] [A193008.P9841623375270854305.f1, A193008.P9841623375270854305.a, A193008.P5745610349608384695.a] [A000045, A000045.P11838749114346432762.a, A193007, A193007.P5323247498261827952.a]

end A193008

/-! ## A193008.P16581845735892597856

`A193005(n+1)+A000045(n)-A193005(n)`
-/

namespace A193008.P16581845735892597856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193005 (n + 1) + (A000045 n - A193005 n)

end

end A193008.P16581845735892597856

namespace A193008

/-- `A193005(n+1)+A000045(n)-A193005(n)` -/
def P16581845735892597856.Spec : Prop :=
  ∀ n, P16581845735892597856.a n = A193008 n

end A193008

/-!
# A193020: Number of distinct self-shuffles of the word given by the binary representation of n.

The programs for A193020, there is no canonical definition to state claims against.
-/

/-! ## A193020.P9168217416042216135

`runs[A358893(n)%2]`
-/

namespace A193020.P9168217416042216135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A358893 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A193020.P9168217416042216135

/-!
# A193021: G.f.: A(x) = 1/(1 - x*(1+x)/(1 - x^2*(1+x)/(1 - x^3*(1+x)/(1 - x^4*(1+x)/(1 - ...))))), a continued fraction.

The programs for A193021, there is no canonical definition to state claims against.
-/

/-! ## A193021.P16275750061891092932

`A226190(floor(sqrt(A151220(n))))`
-/

namespace A193021.P16275750061891092932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (Int.sqrt (A151220 n)).toNat

end

end A193021.P16275750061891092932

/-! ## A193021.P5597447451140322766

`A347011(n)-A025466(A080874(n)+2)`
-/

namespace A193021.P5597447451140322766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347011 n - A025466 (A080874 n + 2).toNat

end

end A193021.P5597447451140322766

/-! ## A193021.P2539636854787803392

`A126257(A111633(2*n)+A024557(n))`
-/

namespace A193021.P2539636854787803392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126257 (A111633 (2 * n) + A024557 n).toNat

end

end A193021.P2539636854787803392

/-! ## A193021.P1576339187126856765

`A265370(A149909(n)+3)`
-/

namespace A193021.P1576339187126856765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265370 (A149909 n + 3).toNat

end

end A193021.P1576339187126856765

/-! ## A193021.P11612144380087627043

`A000006(A186576(n)+n)`
-/

namespace A193021.P11612144380087627043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (A186576 n + (n : ℤ)).toNat

end

end A193021.P11612144380087627043

/-!
# A193022: Numbers k that divide (omega(k)*Omega(k))^k.

The programs for A193022, there is no canonical definition to state claims against.
-/

/-! ## A193022.P10265876972759721061

`record[A067575(n+1)/A061704(A000204(n+1))]`
-/

namespace A193022.P10265876972759721061
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A067575 (n + 1) : ℚ) / (A061704 (A000204 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A193022.P10265876972759721061

/-!
# A193023: Triangle read by rows: the n-th row has length A000110(n) and contains all set partitions of an n-set in canonical order.

The programs for A193023, there is no canonical definition to state claims against.
-/

/-! ## A193023.P1087112800671736022

`∪[A071159(n+1), A273977(n+1)]`
-/

namespace A193023.P1087112800671736022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071159 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A193023.P1087112800671736022

/-! ## A193023.P11463350626093494643

`∪[A110380(n+1), A273977(n+1)]`
-/

namespace A193023.P11463350626093494643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110380 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A193023.P11463350626093494643

/-! ## A193023.P14389997564161477022

`∪[A110382(n+1), A273977(n+1)]`
-/

namespace A193023.P14389997564161477022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A193023.P14389997564161477022

/-! ## A193023.P3158716975816760725

`∪[A239903(A057549(n+1)), A273977(n+1)]`
-/

namespace A193023.P3158716975816760725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239903 (A057549 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A193023.P3158716975816760725

/-! ## A193023.P11601240485303151692

`∩[A240763(n+1), A125098(n)]`
-/

namespace A193023.P11601240485303151692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240763 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125098 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193023.P11601240485303151692

/-! ## A193023.P12989813180470791554

`∩[A084545(n+1), A125098(n)]`
-/

namespace A193023.P12989813180470791554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084545 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125098 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193023.P12989813180470791554

/-! ## A193023.P9482289396919216783

`∪[A273977(n+1), A358615(n+1)]`
-/

namespace A193023.P9482289396919216783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358615 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A193023.P9482289396919216783

/-! ## A193023.P6756932406466619908

`∩[A001729(n+1), A125098(n)]`
-/

namespace A193023.P6756932406466619908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001729 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125098 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193023.P6756932406466619908

/-! ## A193023.P4964913062320602316

`∩[A057436(n+1), A125098(n)]`
-/

namespace A193023.P4964913062320602316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125098 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193023.P4964913062320602316

/-! ## A193023.P2157332035740000228

`∩[A039117(n+1), A125098(n)]`
-/

namespace A193023.P2157332035740000228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125098 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193023.P2157332035740000228

/-!
# A193024: The number of isomorphism classes of Alexander (a.k.a. affine) quandles of order n.

The programs for A193024, there is no canonical definition to state claims against.
-/

/-! ## A193024.P6653650286061455057

`xor(A047994(n+1), A236972(A008833(n+1)))`
-/

namespace A193024.P6653650286061455057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A047994 (n + 1)) (A236972 (A008833 (n + 1)).toNat)

end

end A193024.P6653650286061455057

/-! ## A193024.P3458238413964656936

`A374248(A238122(n))+A047994(n+1)`
-/

namespace A193024.P3458238413964656936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374248 (A238122 n).toNat + A047994 (n + 1)

end

end A193024.P3458238413964656936

/-! ## A193024.P16387340922875581144

`A178910(A187829(n+1)/A000034(n))`
-/

namespace A193024.P16387340922875581144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178910 (SequenceMachineLib.roundAway ((A187829 (n + 1) : ℚ) / (A000034 n : ℚ))).toNat

end

end A193024.P16387340922875581144

/-!
# A193036: G.f. A(x) satisfies: x = Sum_{n>=1} x^n*A(-x)^A006519(n), where A006519(n) is the highest power of 2 dividing n.

The programs for A193036, there is no canonical definition to state claims against.
-/

/-! ## A193036.P14276845200122699092

`A049093(floor(sqrt(A352300(n))))`
-/

namespace A193036.P14276845200122699092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049093 (Int.sqrt (A352300 n)).toNat

end

end A193036.P14276845200122699092

/-! ## A193036.P9462983664002424684

`A248227(A365268(n))+A002266(n)`
-/

namespace A193036.P9462983664002424684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248227 (A365268 n).toNat + A002266 n

end

end A193036.P9462983664002424684

/-! ## A193036.P2817941734648574399

`A289601(n)-A101030(A392124(n+1))`
-/

namespace A193036.P2817941734648574399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289601 n - A101030 (A392124 (n + 1)).toNat

end

end A193036.P2817941734648574399

/-!
# A193037: G.f. A(x) satisfies: x = Sum_{n>=1} x^n*A(-x)^A022998(n), where A022998 is defined as "if n is odd then n else 2*n.".

The programs for A193037, there is no canonical definition to state claims against.
-/

/-! ## A193037.P11050041512918449156

`A302478(A066815(∑[n]))`
-/

namespace A193037.P11050041512918449156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302478 (A066815 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A193037.P11050041512918449156

/-! ## A193037.P5153789317155641311

`A055034((A039021(n+1)+n!)*C(n, 2)+1)`
-/

namespace A193037.P5153789317155641311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055034 ((A039021 (n + 1) + (Nat.factorial n : ℤ)) * (Nat.choose n 2 : ℤ) + 1).toNat

end

end A193037.P5153789317155641311

/-!
# A193038: G.f. A(x) satisfies: x = Sum_{n>=1} x^n*A(-x)^sigma(n), where sigma(n) = sum of divisors of n (A000203).

The programs for A193038, there is no canonical definition to state claims against.
-/

/-! ## A193038.P5688540193039838864

`A289498(A343350(n))`
-/

namespace A193038.P5688540193039838864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289498 (A343350 n).toNat

end

end A193038.P5688540193039838864

/-! ## A193038.P5835555287267132171

`∑[A165125(∑[A356782(n+1)])]`
-/

namespace A193038.P5835555287267132171
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356782 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165125 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193038.P5835555287267132171

/-! ## A193038.P9820971066257067208

`A193115(n)-A004526(A193112(n))`
-/

namespace A193038.P9820971066257067208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193115 n - A004526 (A193112 n).toNat

end

end A193038.P9820971066257067208

/-!
# A193039: G.f. A(x) satisfies: 1 = Sum_{n>=0} x^n*A(-x)^A002024(n+1), where A002024 is defined as "n appears n times.".

The programs for A193039, there is no canonical definition to state claims against.
-/

/-! ## A193039.P380940387457740966

`A256133(A091600(n+1))`
-/

namespace A193039.P380940387457740966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256133 (A091600 (n + 1)).toNat

end

end A193039.P380940387457740966

/-! ## A193039.P914554018340390226

`A226190(round(sqrt(A107596(n))))`
-/

namespace A193039.P914554018340390226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (SequenceMachineLib.roundAway (Real.sqrt (A107596 n : ℝ))).toNat

end

end A193039.P914554018340390226

/-! ## A193039.P15570582377134047155

`A000006(A000248(abs(1-n)))`
-/

namespace A193039.P15570582377134047155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (A000248 |1 - (n : ℤ)|.toNat).toNat

end

end A193039.P15570582377134047155

/-! ## A193039.P4817458644885854309

`round(A028310(A052529(n))/A004277(n))`
-/

namespace A193039.P4817458644885854309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A028310 (A052529 n).toNat : ℚ) / (A004277 n : ℚ))

end

end A193039.P4817458644885854309

/-!
# A193040: G.f. A(x) satisfies: 1 = Sum_{n>=0} x^n*A(-x)^A131507(n), where A131507 is defined as "2*n+1 appears n times.".

The programs for A193040, there is no canonical definition to state claims against.
-/

/-! ## A193040.P3612188058822802326

`A138997(A150861(n))`
-/

namespace A193040.P3612188058822802326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138997 (A150861 n).toNat

end

end A193040.P3612188058822802326

/-! ## A193040.P15934861772170724241

`A289496(∑[A370217(n)])`
-/

namespace A193040.P15934861772170724241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289496 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A193040.P15934861772170724241

/-! ## A193040.P5378416115728966625

`A108954(A015537(n)+1)`
-/

namespace A193040.P5378416115728966625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108954 (A015537 n + 1).toNat

end

end A193040.P5378416115728966625

/-!
# A193041: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined at Comments.

The programs for A193041, the canonical program `A193041.P5100362341602035009` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193041 has offset 0).

The definition of A193041 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193041.P5100362341602035009

`ogf((x-2x^2+7x^3)/(1-5x+9x^2-6x^3-x^4+3x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193041

/-- `ogf((x-2x^2+7x^3)/(1-5x+9x^2-6x^3-x^4+3x^5-x^6))` -/
def P5100362341602035009.Spec : Prop :=
  ∀ n, P5100362341602035009.a n = A193041 n

theorem P5100362341602035009.correct : P5100362341602035009.Spec := by
  intro n
  simp only [A193041]

end A193041

/-! ## A193041.P11284727698982766000

`A193005(n)+A000071(n+1)`
-/

namespace A193041.P11284727698982766000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193005 n + A000071 (n + 1)

end

end A193041.P11284727698982766000

namespace A193041

/-- `A193005(n)+A000071(n+1)` -/
def P11284727698982766000.Spec : Prop :=
  ∀ n, P11284727698982766000.a n = A193041 n

end A193041

/-! ## A193041.P12399910519193014631

`A193007(n)+A019274(n+1)`
-/

namespace A193041.P12399910519193014631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193007 n + A019274 (n + 1)

end

end A193041.P12399910519193014631

namespace A193041

/-- `A193007(n)+A019274(n+1)` -/
def P12399910519193014631.Spec : Prop :=
  ∀ n, P12399910519193014631.a n = A193041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12399910519193014631.correct : P12399910519193014631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193041] [A193041.P12399910519193014631.a, A193041.P5100362341602035009.a] [A019274, A019274.P14139806031149399444.a, A193007, A193007.P5323247498261827952.a]

end A193041

/-! ## A193041.P11840689052063856215

`A001595(n)+A193007(n)-1`
-/

namespace A193041.P11840689052063856215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 n + (A193007 n - 1)

end

end A193041.P11840689052063856215

namespace A193041

/-- `A001595(n)+A193007(n)-1` -/
def P11840689052063856215.Spec : Prop :=
  ∀ n, P11840689052063856215.a n = A193041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11840689052063856215.correct : P11840689052063856215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193041] [A193041.P11840689052063856215.a, A193041.P5100362341602035009.a] [A001595, A001595.P7415644279485961533.a, A193007, A193007.P5323247498261827952.a]

end A193041

/-! ## A193041.P14807271363474497169

`A000045(n+1)+A193005(n)-1`
-/

namespace A193041.P14807271363474497169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A193005 n - 1)

end

end A193041.P14807271363474497169

namespace A193041

/-- `A000045(n+1)+A193005(n)-1` -/
def P14807271363474497169.Spec : Prop :=
  ∀ n, P14807271363474497169.a n = A193041 n

end A193041

/-! ## A193041.P10900149097093368430

`A193007(n)+2*A000071(n+1)`
-/

namespace A193041.P10900149097093368430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193007 n + 2 * A000071 (n + 1)

end

end A193041.P10900149097093368430

namespace A193041

/-- `A193007(n)+2*A000071(n+1)` -/
def P10900149097093368430.Spec : Prop :=
  ∀ n, P10900149097093368430.a n = A193041 n

end A193041

/-! ## A193041.P16519384163156517311

`A193005(n)+A193005(n)-A193007(n)`
-/

namespace A193041.P16519384163156517311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193005 n + (A193005 n - A193007 n)

end

end A193041.P16519384163156517311

namespace A193041

/-- `A193005(n)+A193005(n)-A193007(n)` -/
def P16519384163156517311.Spec : Prop :=
  ∀ n, P16519384163156517311.a n = A193041 n

end A193041

/-! ## A193041.P2436217546864653407

`∑[A193008(n)]-A193008(n)`
-/

namespace A193041.P2436217546864653407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193008 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A193008 n

end

end A193041.P2436217546864653407

namespace A193041

/-- `∑[A193008(n)]-A193008(n)` -/
def P2436217546864653407.Spec : Prop :=
  ∀ n, P2436217546864653407.a n = A193041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2436217546864653407.correct : P2436217546864653407.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193041] [A193041.P2436217546864653407.f1, A193041.P2436217546864653407.a, A193041.P5100362341602035009.a] [A193008, A193008.P5745610349608384695.a]

end A193041

/-! ## A193041.P6756404789879880586

`2*A193005(n)-A193007(n)`
-/

namespace A193041.P6756404789879880586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A193005 n - A193007 n

end

end A193041.P6756404789879880586

namespace A193041

/-- `2*A193005(n)-A193007(n)` -/
def P6756404789879880586.Spec : Prop :=
  ∀ n, P6756404789879880586.a n = A193041 n

end A193041

/-!
# A193042: Natural fractal sequence of A194126.

The programs for A193042, there is no canonical definition to state claims against.
-/

/-! ## A193042.P4966383647967924441

`A194103(A194104(A194101(A194105(A194104(n+1)))))`
-/

namespace A193042.P4966383647967924441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194103 (A194104 (A194101 (A194105 (A194104 (n + 1)).toNat).toNat).toNat).toNat

end

end A193042.P4966383647967924441

/-!
# A193043: Listed by antidiagonals, array A(k,n) = digital root of n-th nonzero k-gonal number.

The programs for A193043, there is no canonical definition to state claims against.
-/

/-! ## A193043.P9054258089352414478

`dr(A086271(n+1))`
-/

namespace A193043.P9054258089352414478
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A086271 (n + 1))

end

end A193043.P9054258089352414478

/-! ## A193043.P12638661987563696395

`dr(A139601(comp[∑[n]]))`
-/

namespace A193043.P12638661987563696395
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A139601 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n))

end

end A193043.P12638661987563696395

/-! ## A193043.P17864757657870211241

`dr(A057145(comp[∑[n]]+1))`
-/

namespace A193043.P17864757657870211241
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A057145 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1))

end

end A193043.P17864757657870211241

/-! ## A193043.P15574491096002093092

`dr(A086270(A038722(n+1)))`
-/

namespace A193043.P15574491096002093092
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A086270 (A038722 (n + 1)).toNat)

end

end A193043.P15574491096002093092

/-! ## A193043.P11032132983907568073

`dr(A139600(lt[1, A048004(n)]))`
-/

namespace A193043.P11032132983907568073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048004 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A139600 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n))

end

end A193043.P11032132983907568073

/-! ## A193043.P2255818959706682671

`A010888(A086271(n+1)+9)`
-/

namespace A193043.P2255818959706682671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010888 (A086271 (n + 1) + 9).toNat

end

end A193043.P2255818959706682671

/-! ## A193043.P8257321302785388352

`A007953(∑{digits}[A086271(n+1), #])`
-/

namespace A193043.P8257321302785388352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086271 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A193043.P8257321302785388352

/-! ## A193043.P16041791647418448071

`dr(A139600(lt[1, A139600(n+1)]))`
-/

namespace A193043.P16041791647418448071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139600 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A139600 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n))

end

end A193043.P16041791647418448071

/-!
# A193044: Constant term of the reduction by x^2->x+1 of the polynomial p(n,x) defined at Comments.

The programs for A193044, the canonical program `A193044.P17935013301325074945` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193044 has offset 0).

The definition of A193044 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193044.P9408726991969201715

`ogf((1-4x+7x^2-4x^3+x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A193044.P9408726991969201715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 7, -4, 1] [1, -4, 5, -1, -2, 1] n

end

end A193044.P9408726991969201715

namespace A193044

/-- `ogf((1-4x+7x^2-4x^3+x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P9408726991969201715.Spec : Prop :=
  ∀ n, P9408726991969201715.a n = A193044 n

/-- Found by the tactic `generating_function`. -/
theorem P9408726991969201715.correct : P9408726991969201715.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A193044, Nat.add_sub_cancel, A193044.P9408726991969201715.a, A193044.P17935013301325074945.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A193044

/-! ## A193044.P17935013301325074945

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=1, a(1)=0, a(2)=2, a(3)=5, a(4)=13`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193044

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P17935013301325074945.Spec : Prop :=
  ∀ n, P17935013301325074945.a n = A193044 n

theorem P17935013301325074945.correct : P17935013301325074945.Spec := by
  intro n
  simp only [A193044]

end A193044

/-! ## A193044.P15853742730076479998

`a(n-1)+a(n-2)+C(n, 2)` with `a(0)=1, a(1)=0`
-/

namespace A193044.P15853742730076479998
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 1) + (a (n - 2) + Nat.choose n 2)

end

end A193044.P15853742730076479998

namespace A193044

/-- `a(n-1)+a(n-2)+C(n, 2)` -/
def P15853742730076479998.Spec : Prop :=
  ∀ n, (P15853742730076479998.a n : ℤ) = A193044 n

end A193044

/-! ## A193044.P1397617197048226562

`a(n-1)+a(n-2)+∑[n]-n` with `a(0)=1, a(1)=0`
-/

namespace A193044.P1397617197048226562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 1) + (a (n - 2) + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)))

end

end A193044.P1397617197048226562

namespace A193044

/-- `a(n-1)+a(n-2)+∑[n]-n` -/
def P1397617197048226562.Spec : Prop :=
  ∀ n, P1397617197048226562.a n = A193044 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1397617197048226562.correct : P1397617197048226562.Spec := by
  sequence_tactic Tactics.keepers_merged [A193044] [A193044.P1397617197048226562.f1, A193044.P1397617197048226562.a, A193044.P17935013301325074945.a] []

end A193044

/-! ## A193044.P4911818277554576419

`a(n-1)-(n-a(n-2)-∑[n])` with `a(0)=1, a(1)=0`
-/

namespace A193044.P4911818277554576419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 1) - ((n : ℤ) - a (n - 2) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A193044.P4911818277554576419

namespace A193044

/-- `a(n-1)-(n-a(n-2)-∑[n])` -/
def P4911818277554576419.Spec : Prop :=
  ∀ n, P4911818277554576419.a n = A193044 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4911818277554576419.correct : P4911818277554576419.Spec := by
  sequence_tactic Tactics.keepers_merged [A193044] [A193044.P4911818277554576419.f1, A193044.P4911818277554576419.a, A193044.P17935013301325074945.a] []

end A193044

/-! ## A193044.P12828293501770681268

`A192954(n)-∑[n]`
-/

namespace A193044.P12828293501770681268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192954 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A193044.P12828293501770681268

namespace A193044

/-- `A192954(n)-∑[n]` -/
def P12828293501770681268.Spec : Prop :=
  ∀ n, P12828293501770681268.a n = A193044 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12828293501770681268.correct : P12828293501770681268.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193044] [A193044.P12828293501770681268.f1, A193044.P12828293501770681268.a, A193044.P17935013301325074945.a] [A192954, A192954.P6151483265708356681.a]

end A193044

/-! ## A193044.P10597178804619486893

`A179991(n+1)-∑[n+1]`
-/

namespace A193044.P10597178804619486893
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179991 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A193044.P10597178804619486893

namespace A193044

/-- `A179991(n+1)-∑[n+1]` -/
def P10597178804619486893.Spec : Prop :=
  ∀ n, P10597178804619486893.a n = A193044 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10597178804619486893.correct : P10597178804619486893.Spec := by
  sequence_tactic Tactics.window7_closers_references [A193044] [A193044.P10597178804619486893.f1, A193044.P10597178804619486893.a, A193044.P17935013301325074945.a] [A179991, A179991.P7533001981995731436.a]

end A193044

/-! ## A193044.P15529556042956591440

`∑[2*A000032(n)-(n+2)]-1`
-/

namespace A193044.P15529556042956591440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000032 n - (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A193044.P15529556042956591440

namespace A193044

/-- `∑[2*A000032(n)-(n+2)]-1` -/
def P15529556042956591440.Spec : Prop :=
  ∀ n, P15529556042956591440.a n = A193044 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15529556042956591440.correct : P15529556042956591440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193044] [A193044.P15529556042956591440.f1, A193044.P15529556042956591440.a, A193044.P17935013301325074945.a] [A000032, A000032.P8352177345629330861.a]

end A193044

/-! ## A193044.P16306710038229471688

`A210728(n)-A000096(n)`
-/

namespace A193044.P16306710038229471688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210728 n - A000096 n

end

end A193044.P16306710038229471688

namespace A193044

/-- `A210728(n)-A000096(n)` -/
def P16306710038229471688.Spec : Prop :=
  ∀ n, P16306710038229471688.a n = A193044 n

end A193044

/-! ## A193044.P5436493540950309479

`A000045(n)+A192956(n)-∑[n]`
-/

namespace A193044.P5436493540950309479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A192956 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A193044.P5436493540950309479

namespace A193044

/-- `A000045(n)+A192956(n)-∑[n]` -/
def P5436493540950309479.Spec : Prop :=
  ∀ n, P5436493540950309479.a n = A193044 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5436493540950309479.correct : P5436493540950309479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193044] [A193044.P5436493540950309479.f1, A193044.P5436493540950309479.a, A193044.P17935013301325074945.a] [A000045, A000045.P11838749114346432762.a, A192956, A192956.P5250262210065637541.a]

end A193044

/-! ## A193044.P12106342747472944017

`A192964(n)+∑[A000045(n)-n]`
-/

namespace A193044.P12106342747472944017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192964 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193044.P12106342747472944017

namespace A193044

/-- `A192964(n)+∑[A000045(n)-n]` -/
def P12106342747472944017.Spec : Prop :=
  ∀ n, P12106342747472944017.a n = A193044 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12106342747472944017.correct : P12106342747472944017.Spec := by
  sequence_tactic Tactics.window7_closers_references [A193044] [A193044.P12106342747472944017.f1, A193044.P12106342747472944017.a, A193044.P17935013301325074945.a] [A000045, A000045.P11838749114346432762.a, A192964, A192964.P13304285455171180663.a]

end A193044

/-! ## A193044.P1888072603931581862

`A022319(n+1)-A134869(n+2)`
-/

namespace A193044.P1888072603931581862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022319 (n + 1) - A134869 (n + 2)

end

end A193044.P1888072603931581862

namespace A193044

/-- `A022319(n+1)-A134869(n+2)` -/
def P1888072603931581862.Spec : Prop :=
  ∀ n, P1888072603931581862.a n = A193044 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1888072603931581862.correct : P1888072603931581862.Spec := by
  sequence_tactic Tactics.window7_closers_references [A193044] [A193044.P1888072603931581862.a, A193044.P17935013301325074945.a] [A022319, A022319.P18148402883930728064.a, A134869, A134869.P9057984702614790290.a]

end A193044

/-! ## A193044.P17197404199755848335

`2*A066982(n+1)-A000124(n)`
-/

namespace A193044.P17197404199755848335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A066982 (n + 1) - A000124 n

end

end A193044.P17197404199755848335

namespace A193044

/-- `2*A066982(n+1)-A000124(n)` -/
def P17197404199755848335.Spec : Prop :=
  ∀ n, P17197404199755848335.a n = A193044 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17197404199755848335.correct : P17197404199755848335.Spec := by
  sequence_tactic Tactics.window7_closers_references [A193044] [A193044.P17197404199755848335.a, A193044.P17935013301325074945.a] [A000124, A000124.P675563980313077261.a, A066982, A066982.P5304761987955669287.a, A000032, A000032.P8352177345629330861.a]

end A193044

/-! ## A193044.P10441858909821417198

`A212804(n)+∑[∑[A000071(n+1)]]`
-/

namespace A193044.P10441858909821417198
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193044.P10441858909821417198

namespace A193044

/-- `A212804(n)+∑[∑[A000071(n+1)]]` -/
def P10441858909821417198.Spec : Prop :=
  ∀ n, P10441858909821417198.a n = A193044 n

end A193044

/-! ## A193044.P2343383742700581861

`A168674(n+1)-(A000096(n+1)+1)`
-/

namespace A193044.P2343383742700581861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168674 (n + 1) - (A000096 (n + 1) + 1)

end

end A193044.P2343383742700581861

namespace A193044

/-- `A168674(n+1)-(A000096(n+1)+1)` -/
def P2343383742700581861.Spec : Prop :=
  ∀ n, P2343383742700581861.a n = A193044 n

end A193044

/-! ## A193044.P10336184565952676310

`∑[A000032(n+1)-(n+2)]+A000032(n)`
-/

namespace A193044.P10336184565952676310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) - (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + A000032 n

end

end A193044.P10336184565952676310

namespace A193044

/-- `∑[A000032(n+1)-(n+2)]+A000032(n)` -/
def P10336184565952676310.Spec : Prop :=
  ∀ n, P10336184565952676310.a n = A193044 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10336184565952676310.correct : P10336184565952676310.Spec := by
  sequence_tactic Tactics.window7_closers_references [A193044] [A193044.P10336184565952676310.f1, A193044.P10336184565952676310.a, A193044.P17935013301325074945.a] [A000032, A000032.P8352177345629330861.a]

end A193044

/-! ## A193044.P14145312738734850389

`A192967(n)+A192968(n)-A000045(n)`
-/

namespace A193044.P14145312738734850389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192967 n + (A192968 n - A000045 n)

end

end A193044.P14145312738734850389

namespace A193044

/-- `A192967(n)+A192968(n)-A000045(n)` -/
def P14145312738734850389.Spec : Prop :=
  ∀ n, P14145312738734850389.a n = A193044 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14145312738734850389.correct : P14145312738734850389.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193044] [A193044.P14145312738734850389.a, A193044.P17935013301325074945.a] [A000045, A000045.P11838749114346432762.a, A192967, A192967.P321848668491388483.a, A192968, A192968.P10843956129552738578.a]

end A193044

/-! ## A193044.P15279433783063729041

`A192955(n)-a(n-1)` with `a(0)=1`
-/

namespace A193044.P15279433783063729041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A192955 n - a (n - 1)

end

end A193044.P15279433783063729041

namespace A193044

/-- `A192955(n)-a(n-1)` -/
def P15279433783063729041.Spec : Prop :=
  ∀ n, P15279433783063729041.a n = A193044 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15279433783063729041.correct : P15279433783063729041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193044] [A193044.P15279433783063729041.a, A193044.P17935013301325074945.a] [A192955, A192955.P1552245814087774324.a]

end A193044

/-! ## A193044.P14227775682354449245

`A192966(n)+A152163(n)`
-/

namespace A193044.P14227775682354449245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192966 n + A152163 n

end

end A193044.P14227775682354449245

namespace A193044

/-- `A192966(n)+A152163(n)` -/
def P14227775682354449245.Spec : Prop :=
  ∀ n, P14227775682354449245.a n = A193044 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14227775682354449245.correct : P14227775682354449245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193044] [A193044.P14227775682354449245.a, A193044.P17935013301325074945.a] [A152163, A152163.P15912959983015136417.a, A192966, A192966.P5720599041917744151.a]

end A193044

/-! ## A193044.P7922674583628374725

`A192968(n+1)-A000045(n)`
-/

namespace A193044.P7922674583628374725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192968 (n + 1) - A000045 n

end

end A193044.P7922674583628374725

namespace A193044

/-- `A192968(n+1)-A000045(n)` -/
def P7922674583628374725.Spec : Prop :=
  ∀ n, P7922674583628374725.a n = A193044 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7922674583628374725.correct : P7922674583628374725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193044] [A193044.P7922674583628374725.a, A193044.P17935013301325074945.a] [A000045, A000045.P11838749114346432762.a, A192968, A192968.P10843956129552738578.a]

end A193044

/-!
# A193045: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined at Comments.

The programs for A193045, the canonical program `A193045.P11685996047937522007` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193045 has offset 0).

The definition of A193045 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193045.P11685996047937522007

`ogf((x-4x^2+7x^3-4x^4+x^5)/(1-5x+9x^2-6x^3-x^4+3x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193045

/-- `ogf((x-4x^2+7x^3-4x^4+x^5)/(1-5x+9x^2-6x^3-x^4+3x^5-x^6))` -/
def P11685996047937522007.Spec : Prop :=
  ∀ n, P11685996047937522007.a n = A193045 n

theorem P11685996047937522007.correct : P11685996047937522007.Spec := by
  intro n
  simp only [A193045]

end A193045

/-! ## A193045.P2827464153145323467

`∑[A193044(abs(1-n))]`
-/

namespace A193045.P2827464153145323467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193044 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193045.P2827464153145323467

namespace A193045

/-- `∑[A193044(abs(1-n))]` -/
def P2827464153145323467.Spec : Prop :=
  ∀ n, P2827464153145323467.a n = A193045 n

end A193045

/-! ## A193045.P13492895805240822098

`A192955(n)-∑[C(n, 2)]`
-/

namespace A193045.P13492895805240822098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192955 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A193045.P13492895805240822098

namespace A193045

/-- `A192955(n)-∑[C(n, 2)]` -/
def P13492895805240822098.Spec : Prop :=
  ∀ n, P13492895805240822098.a n = A193045 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13492895805240822098.correct : P13492895805240822098.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193045] [A193045.P13492895805240822098.f1, A193045.P13492895805240822098.a, A193045.P11685996047937522007.a] [A192955, A192955.P1552245814087774324.a]

end A193045

/-! ## A193045.P15305367295327708474

`A193044(n+1)-∑[∑[n]]`
-/

namespace A193045.P15305367295327708474
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193044 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A193045.P15305367295327708474

namespace A193045

/-- `A193044(n+1)-∑[∑[n]]` -/
def P15305367295327708474.Spec : Prop :=
  ∀ n, P15305367295327708474.a n = A193045 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15305367295327708474.correct : P15305367295327708474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193045] [A193045.P15305367295327708474.f2, A193045.P15305367295327708474.f1, A193045.P15305367295327708474.a, A193045.P11685996047937522007.a] [A193044, A193044.P17935013301325074945.a]

end A193045

/-! ## A193045.P4431802066609643917

`A192954(n+1)-∑[∑[n+1]]`
-/

namespace A193045.P4431802066609643917
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192954 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A193045.P4431802066609643917

namespace A193045

/-- `A192954(n+1)-∑[∑[n+1]]` -/
def P4431802066609643917.Spec : Prop :=
  ∀ n, P4431802066609643917.a n = A193045 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4431802066609643917.correct : P4431802066609643917.Spec := by
  sequence_tactic Tactics.window7_closers_references [A193045] [A193045.P4431802066609643917.f2, A193045.P4431802066609643917.f1, A193045.P4431802066609643917.a, A193045.P11685996047937522007.a] [A192954, A192954.P6151483265708356681.a]

end A193045

/-! ## A193045.P18241205720776702446

`∑[A022319(n)-A134869(n+1)]`
-/

namespace A193045.P18241205720776702446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022319 n - A134869 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193045.P18241205720776702446

namespace A193045

/-- `∑[A022319(n)-A134869(n+1)]` -/
def P18241205720776702446.Spec : Prop :=
  ∀ n, P18241205720776702446.a n = A193045 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P18241205720776702446.correct : P18241205720776702446.Spec := by
  sequence_tactic Tactics.window7_closers_references [A193045] [A193045.P18241205720776702446.f1, A193045.P18241205720776702446.a, A193045.P11685996047937522007.a] [A022319, A022319.P18148402883930728064.a, A134869, A134869.P9057984702614790290.a]

end A193045

/-! ## A193045.P5674891269477084656

`∑[A168674(n)-A000096(n)]-n`
-/

namespace A193045.P5674891269477084656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168674 n - A000096 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A193045.P5674891269477084656

namespace A193045

/-- `∑[A168674(n)-A000096(n)]-n` -/
def P5674891269477084656.Spec : Prop :=
  ∀ n, P5674891269477084656.a n = A193045 n

end A193045

/-! ## A193045.P100936194211340616

`∑[A193044(n)]-A193044(n)`
-/

namespace A193045.P100936194211340616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193044 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A193044 n

end

end A193045.P100936194211340616

namespace A193045

/-- `∑[A193044(n)]-A193044(n)` -/
def P100936194211340616.Spec : Prop :=
  ∀ n, P100936194211340616.a n = A193045 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P100936194211340616.correct : P100936194211340616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193045] [A193045.P100936194211340616.f1, A193045.P100936194211340616.a, A193045.P11685996047937522007.a] [A193044, A193044.P17935013301325074945.a]

end A193045

/-! ## A193045.P17385676349122370278

`∑[A192968(n)]-A000071(n+1)`
-/

namespace A193045.P17385676349122370278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192968 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000071 (n + 1)

end

end A193045.P17385676349122370278

namespace A193045

/-- `∑[A192968(n)]-A000071(n+1)` -/
def P17385676349122370278.Spec : Prop :=
  ∀ n, P17385676349122370278.a n = A193045 n

end A193045

/-!
# A193046: Constant term of the reduction by x^2->x+1 of the polynomial p(n,x) defined at Comments.

The programs for A193046, the canonical program `A193046.P8530958416497379356` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193046 has offset 0).

The definition of A193046 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193046.P8530958416497379356

`ogf((1-4x+21x^2+x^3+6x^4-x^5)/(1-5x+9x^2-6x^3-x^4+3x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193046

/-- `ogf((1-4x+21x^2+x^3+6x^4-x^5)/(1-5x+9x^2-6x^3-x^4+3x^5-x^6))` -/
def P8530958416497379356.Spec : Prop :=
  ∀ n, P8530958416497379356.a n = A193046 n

theorem P8530958416497379356.correct : P8530958416497379356.Spec := by
  intro n
  simp only [A193046]

end A193046

/-! ## A193046.P4195873391393066853

`Δ[(1-n)^4]+a(n-1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A193046.P4195873391393066853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 4

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  f1 (n + 1) - f1 n + (a (n - 1) + a (n - 2))

end

end A193046.P4195873391393066853

namespace A193046

/-- `Δ[(1-n)^4]+a(n-1)+a(n-2)` -/
def P4195873391393066853.Spec : Prop :=
  ∀ n, P4195873391393066853.a n = A193046 n

/-- Found by the tactic `generating_function`. -/
theorem P4195873391393066853.correct : P4195873391393066853.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A193046, Nat.add_sub_cancel, A193046.P4195873391393066853.f1, A193046.P4195873391393066853.a, A193046.P8530958416497379356.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A193046

/-! ## A193046.P17356400525137439200

`Δ[(1-n)²²+a(n-1)+a(n-2)]` with `a(0)=0, a(1)=1`
-/

namespace A193046.P17356400525137439200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  ((1 - (n : ℤ)) ^ 2) ^ 2 + (f1 (n - 1) + f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193046.P17356400525137439200

namespace A193046

/-- `Δ[(1-n)²²+a(n-1)+a(n-2)]` -/
def P17356400525137439200.Spec : Prop :=
  ∀ n, P17356400525137439200.a n = A193046 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17356400525137439200.correct : P17356400525137439200.Spec := by
  sequence_tactic Tactics.keepers_merged [A193046] [A193046.P17356400525137439200.f1, A193046.P17356400525137439200.a, A193046.P8530958416497379356.a] []

end A193046

/-! ## A193046.P5637321739755133488

`Δ[A193047(n)]`
-/

namespace A193046.P5637321739755133488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193047 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193046.P5637321739755133488

namespace A193046

/-- `Δ[A193047(n)]` -/
def P5637321739755133488.Spec : Prop :=
  ∀ n, P5637321739755133488.a n = A193046 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5637321739755133488.correct : P5637321739755133488.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A193046, Nat.add_sub_cancel, A193046.P5637321739755133488.f1, A193046.P5637321739755133488.a, A193046.P8530958416497379356.a, A193047, A193047.P5556774991389918280.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, -4, 21, 1, 6, -1] [1, -5, 9, -6, -1, 3, -1] [1, -6, 14, -15, 5, 4, -4, 1] [1, -11, 53, -145, 241, -231, 78, 90, -129, 59, 5, -17, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [0, 1, -4, 21, 1, 6, -1] [1, -6, 14, -15, 5, 4, -4, 1] [1, -5, 9, -6, -1, 3, -1] [1, -11, 53, -145, 241, -231, 78, 90, -129, 59, 5, -17, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega, show m + 14 - 13 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 1, -4, 21, 1, 6, -1] [1, -6, 14, -15, 5, 4, -4, 1] [1, -5, 9, -6, -1, 3, -1] [1, -11, 53, -145, 241, -231, 78, 90, -129, 59, 5, -17, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A193046

/-! ## A193046.P75401586237938955

`A193047(n+1)-A193047(n)`
-/

namespace A193046.P75401586237938955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193047 (n + 1) - A193047 n

end

end A193046.P75401586237938955

namespace A193046

/-- `A193047(n+1)-A193047(n)` -/
def P75401586237938955.Spec : Prop :=
  ∀ n, P75401586237938955.a n = A193046 n

/-- Found by the tactic `common_recurrence`. -/
theorem P75401586237938955.correct : P75401586237938955.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A193046, Nat.add_sub_cancel, A193046.P75401586237938955.a, A193046.P8530958416497379356.a, A193047, A193047.P5556774991389918280.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, -4, 21, 1, 6, -1] [1, -5, 9, -6, -1, 3, -1] [1, -6, 14, -15, 5, 4, -4, 1] [1, -11, 53, -145, 241, -231, 78, 90, -129, 59, 5, -17, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [0, 1, -4, 21, 1, 6, -1] [1, -6, 14, -15, 5, 4, -4, 1] [1, -5, 9, -6, -1, 3, -1] [1, -11, 53, -145, 241, -231, 78, 90, -129, 59, 5, -17, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega, show m + 14 - 13 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 1, -4, 21, 1, 6, -1] [1, -6, 14, -15, 5, 4, -4, 1] [1, -5, 9, -6, -1, 3, -1] [1, -11, 53, -145, 241, -231, 78, 90, -129, 59, 5, -17, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A193046

/-!
# A193047: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined at Comments.

The programs for A193047, the canonical program `A193047.P5556774991389918280` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193047 has offset 0).

The definition of A193047 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193047.P5556774991389918280

`ogf((x-4x^2+21x^3+x^4+6x^5-x^6)/(1-6x+14x^2-15x^3+5x^4+4x^5-4x^6+x^7))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193047

/-- `ogf((x-4x^2+21x^3+x^4+6x^5-x^6)/(1-6x+14x^2-15x^3+5x^4+4x^5-4x^6+x^7))` -/
def P5556774991389918280.Spec : Prop :=
  ∀ n, P5556774991389918280.a n = A193047 n

theorem P5556774991389918280.correct : P5556774991389918280.Spec := by
  intro n
  simp only [A193047]

end A193047

/-! ## A193047.P17711022330559835664

`(1-n)²²+a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A193047.P17711022330559835664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((1 - (n : ℤ)) ^ 2) ^ 2 + (a (n - 1) + a (n - 2))

end

end A193047.P17711022330559835664

namespace A193047

/-- `(1-n)²²+a(n-1)+a(n-2)` -/
def P17711022330559835664.Spec : Prop :=
  ∀ n, P17711022330559835664.a n = A193047 n

/-- Found by the tactic `generating_function`. -/
theorem P17711022330559835664.correct : P17711022330559835664.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A193047, Nat.add_sub_cancel, A193047.P17711022330559835664.a, A193047.P5556774991389918280.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A193047

/-! ## A193047.P5922055565761359158

`A193046(n+1)-(n+1)²²`
-/

namespace A193047.P5922055565761359158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193046 (n + 1) - (((n + 1) ^ 2) ^ 2 : ℤ)

end

end A193047.P5922055565761359158

namespace A193047

/-- `A193046(n+1)-(n+1)²²` -/
def P5922055565761359158.Spec : Prop :=
  ∀ n, P5922055565761359158.a n = A193047 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5922055565761359158.correct : P5922055565761359158.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A193047, Nat.add_sub_cancel, A193047.P5922055565761359158.a, A193047.P5556774991389918280.a, A193046, A193046.P8530958416497379356.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, -4, 21, 1, 6, -1] [1, -6, 14, -15, 5, 4, -4, 1] [1] [1, -6, 14, -15, 5, 4, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -4, 21, 1, 6, -1] [1, -5, 9, -6, -1, 3, -1] [1, -1] [1, -6, 14, -15, 5, 4, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A193047

/-! ## A193047.P7742532985930338643

`∑[A193046(n)]-A193046(n)`
-/

namespace A193047.P7742532985930338643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193046 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A193046 n

end

end A193047.P7742532985930338643

namespace A193047

/-- `∑[A193046(n)]-A193046(n)` -/
def P7742532985930338643.Spec : Prop :=
  ∀ n, P7742532985930338643.a n = A193047 n

end A193047

/-!
# A193048: Constant term of the reduction by x^2->x+1 of the polynomial p(n,x) defined at Comments.

The programs for A193048, the canonical program `A193048.P11322434609860975372` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193048 has offset 0).

The definition of A193048 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193048.P11322434609860975372

`ogf((1-6x+15x^2-19x^3+15x^4-6x^5+x^6)/(1-6x+14x^2-15x^3+5x^4+4x^5-4x^6+x^7))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193048

/-- `ogf((1-6x+15x^2-19x^3+15x^4-6x^5+x^6)/(1-6x+14x^2-15x^3+5x^4+4x^5-4x^6+x^7))` -/
def P11322434609860975372.Spec : Prop :=
  ∀ n, P11322434609860975372.a n = A193048 n

theorem P11322434609860975372.correct : P11322434609860975372.Spec := by
  intro n
  simp only [A193048]

end A193048

/-! ## A193048.P11747303590426001134

`A179992(n+1)-C(n+4, 4)`
-/

namespace A193048.P11747303590426001134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179992 (n + 1) - (Nat.choose (n + 4) 4 : ℤ)

end

end A193048.P11747303590426001134

namespace A193048

/-- `A179992(n+1)-C(n+4, 4)` -/
def P11747303590426001134.Spec : Prop :=
  ∀ n, P11747303590426001134.a n = A193048 n

end A193048

/-! ## A193048.P4812967821815037037

`A000332(n+1)+a(n-2)+a(n-1)` with `a(0)=1, a(1)=0`
-/

namespace A193048.P4812967821815037037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A000332 (n + 1) + (a (n - 2) + a (n - 1))

end

end A193048.P4812967821815037037

namespace A193048

/-- `A000332(n+1)+a(n-2)+a(n-1)` -/
def P4812967821815037037.Spec : Prop :=
  ∀ n, P4812967821815037037.a n = A193048 n

end A193048

/-! ## A193048.P9837046623778525994

`∑[A193045(n)-Δ[A006355(n)]]`
-/

namespace A193048.P9837046623778525994
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193045 n - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193048.P9837046623778525994

namespace A193048

/-- `∑[A193045(n)-Δ[A006355(n)]]` -/
def P9837046623778525994.Spec : Prop :=
  ∀ n, P9837046623778525994.a n = A193048 n

end A193048

/-! ## A193048.P5170959831263166573

`Δ[A193049(n)]`
-/

namespace A193048.P5170959831263166573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193049 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193048.P5170959831263166573

namespace A193048

/-- `Δ[A193049(n)]` -/
def P5170959831263166573.Spec : Prop :=
  ∀ n, P5170959831263166573.a n = A193048 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5170959831263166573.correct : P5170959831263166573.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A193048, Nat.add_sub_cancel, A193048.P5170959831263166573.f1, A193048.P5170959831263166573.a, A193048.P11322434609860975372.a, A193049, A193049.P13931240295220451758.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 15 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [1, -6, 15, -19, 15, -6, 1] [1, -6, 14, -15, 5, 4, -4, 1] [1, -7, 20, -29, 20, -1, -8, 5, -1] [1, -13, 76, -262, 584, -858, 781, -297, -231, 407, -242, 32, 46, -32, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega, show m + 15 - 10 = m + 5 by omega, show m + 15 - 11 = m + 4 by omega, show m + 15 - 12 = m + 3 by omega, show m + 15 - 13 = m + 2 by omega, show m + 15 - 14 = m + 1 by omega, show m + 15 - 15 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 16) [0, 1, -6, 15, -19, 15, -6, 1] [1, -7, 20, -29, 20, -1, -8, 5, -1] [1, -6, 14, -15, 5, 4, -4, 1] [1, -13, 76, -262, 584, -858, 781, -297, -231, 407, -242, 32, 46, -32, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 16 - 1 = m + 15 by omega, show m + 16 - 2 = m + 14 by omega, show m + 16 - 3 = m + 13 by omega, show m + 16 - 4 = m + 12 by omega, show m + 16 - 5 = m + 11 by omega, show m + 16 - 6 = m + 10 by omega, show m + 16 - 7 = m + 9 by omega, show m + 16 - 8 = m + 8 by omega, show m + 16 - 9 = m + 7 by omega, show m + 16 - 10 = m + 6 by omega, show m + 16 - 11 = m + 5 by omega, show m + 16 - 12 = m + 4 by omega, show m + 16 - 13 = m + 3 by omega, show m + 16 - 14 = m + 2 by omega, show m + 16 - 15 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [0, 1, -6, 15, -19, 15, -6, 1] [1, -7, 20, -29, 20, -1, -8, 5, -1] [1, -6, 14, -15, 5, 4, -4, 1] [1, -13, 76, -262, 584, -858, 781, -297, -231, 407, -242, 32, 46, -32, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega, show m + 15 - 10 = m + 5 by omega, show m + 15 - 11 = m + 4 by omega, show m + 15 - 12 = m + 3 by omega, show m + 15 - 13 = m + 2 by omega, show m + 15 - 14 = m + 1 by omega, show m + 15 - 15 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A193048

/-! ## A193048.P3928021089351061216

`A193049(n+1)-A193049(n)`
-/

namespace A193048.P3928021089351061216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193049 (n + 1) - A193049 n

end

end A193048.P3928021089351061216

namespace A193048

/-- `A193049(n+1)-A193049(n)` -/
def P3928021089351061216.Spec : Prop :=
  ∀ n, P3928021089351061216.a n = A193048 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3928021089351061216.correct : P3928021089351061216.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A193048, Nat.add_sub_cancel, A193048.P3928021089351061216.a, A193048.P11322434609860975372.a, A193049, A193049.P13931240295220451758.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 15 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [1, -6, 15, -19, 15, -6, 1] [1, -6, 14, -15, 5, 4, -4, 1] [1, -7, 20, -29, 20, -1, -8, 5, -1] [1, -13, 76, -262, 584, -858, 781, -297, -231, 407, -242, 32, 46, -32, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega, show m + 15 - 10 = m + 5 by omega, show m + 15 - 11 = m + 4 by omega, show m + 15 - 12 = m + 3 by omega, show m + 15 - 13 = m + 2 by omega, show m + 15 - 14 = m + 1 by omega, show m + 15 - 15 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 16) [0, 1, -6, 15, -19, 15, -6, 1] [1, -7, 20, -29, 20, -1, -8, 5, -1] [1, -6, 14, -15, 5, 4, -4, 1] [1, -13, 76, -262, 584, -858, 781, -297, -231, 407, -242, 32, 46, -32, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 16 - 1 = m + 15 by omega, show m + 16 - 2 = m + 14 by omega, show m + 16 - 3 = m + 13 by omega, show m + 16 - 4 = m + 12 by omega, show m + 16 - 5 = m + 11 by omega, show m + 16 - 6 = m + 10 by omega, show m + 16 - 7 = m + 9 by omega, show m + 16 - 8 = m + 8 by omega, show m + 16 - 9 = m + 7 by omega, show m + 16 - 10 = m + 6 by omega, show m + 16 - 11 = m + 5 by omega, show m + 16 - 12 = m + 4 by omega, show m + 16 - 13 = m + 3 by omega, show m + 16 - 14 = m + 2 by omega, show m + 16 - 15 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [0, 1, -6, 15, -19, 15, -6, 1] [1, -7, 20, -29, 20, -1, -8, 5, -1] [1, -6, 14, -15, 5, 4, -4, 1] [1, -13, 76, -262, 584, -858, 781, -297, -231, 407, -242, 32, 46, -32, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega, show m + 15 - 10 = m + 5 by omega, show m + 15 - 11 = m + 4 by omega, show m + 15 - 12 = m + 3 by omega, show m + 15 - 13 = m + 2 by omega, show m + 15 - 14 = m + 1 by omega, show m + 15 - 15 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A193048

/-!
# A193049: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined at Comments.

The programs for A193049, the canonical program `A193049.P13931240295220451758` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193049 has offset 0).

The definition of A193049 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193049.P13931240295220451758

`ogf((x-6x^2+15x^3-19x^4+15x^5-6x^6+x^7)/(1-7x+20x^2-29x^3+20x^4-x^5-8x^6+5x^7-x^8))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193049

/-- `ogf((x-6x^2+15x^3-19x^4+15x^5-6x^6+x^7)/(1-7x+20x^2-29x^3+20x^4-x^5-8x^6+5x^7-x^8))` -/
def P13931240295220451758.Spec : Prop :=
  ∀ n, P13931240295220451758.a n = A193049 n

theorem P13931240295220451758.correct : P13931240295220451758.Spec := by
  intro n
  simp only [A193049]

end A193049

/-! ## A193049.P17144919572664860240

`∑[A193048(abs(1-n))]`
-/

namespace A193049.P17144919572664860240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193048 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193049.P17144919572664860240

namespace A193049

/-- `∑[A193048(abs(1-n))]` -/
def P17144919572664860240.Spec : Prop :=
  ∀ n, P17144919572664860240.a n = A193049 n

end A193049

/-! ## A193049.P4510082951233924207

`A193048(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A193049.P4510082951233924207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A193048 (n - 1) + a (n - 1)

end

end A193049.P4510082951233924207

namespace A193049

/-- `A193048(n-1)+a(n-1)` -/
def P4510082951233924207.Spec : Prop :=
  ∀ n, P4510082951233924207.a n = A193049 n

end A193049

/-! ## A193049.P10027720231002203279

`∑[A193048(n)]-A193048(n)`
-/

namespace A193049.P10027720231002203279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193048 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A193048 n

end

end A193049.P10027720231002203279

namespace A193049

/-- `∑[A193048(n)]-A193048(n)` -/
def P10027720231002203279.Spec : Prop :=
  ∀ n, P10027720231002203279.a n = A193049 n

end A193049

/-!
# A193050: G.f. A(x) satisfies: 1 = Sum_{n>=0} x^n*A(-x)^A003059(n+1), where A003059 is defined by "n appears 2n-1 times.".

The programs for A193050, there is no canonical definition to state claims against.
-/

/-! ## A193050.P13506706940512634342

`A249728(A380634(n))`
-/

namespace A193050.P13506706940512634342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249728 (A380634 n).toNat

end

end A193050.P13506706940512634342

/-! ## A193050.P5149359015231029165

`A187257(n)+A051889(A129519(n))`
-/

namespace A193050.P5149359015231029165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187257 n + A051889 (A129519 n).toNat

end

end A193050.P5149359015231029165

/-! ## A193050.P3023145150559506534

`A030035(n)-A352128(A030037(n))`
-/

namespace A193050.P3023145150559506534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030035 n - A352128 (A030037 n).toNat

end

end A193050.P3023145150559506534

/-! ## A193050.P7161113918209305821

`A089796(n+1)+A011735(A000111(n))`
-/

namespace A193050.P7161113918209305821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089796 (n + 1) + A011735 (A000111 n).toNat

end

end A193050.P7161113918209305821

/-! ## A193050.P1942987748451918481

`A112482(n+1)+A011735(A000111(n))`
-/

namespace A193050.P1942987748451918481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112482 (n + 1) + A011735 (A000111 n).toNat

end

end A193050.P1942987748451918481

/-!
# A193051: Primes p such that 12*p^2-1 and 16*p^3-1 are also primes.

The programs for A193051, there is no canonical definition to state claims against.
-/

/-! ## A193051.P11537084301649869769

`∑[A033721(A192874(n)²)]`
-/

namespace A193051.P11537084301649869769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033721 (A192874 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193051.P11537084301649869769

/-! ## A193051.P2854276284434670886

`A316428(A077510(p?[a(n-1)+2]-1))` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A193051.P2854276284434670886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316428 (A077510 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) - 1)).toNat

end

end A193051.P2854276284434670886

/-!
# A193052: a(n) = 5^n - 4^n - 3^n.

The programs for A193052, the canonical program `A193052.P8142829727168776448` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193052 has offset 0).

The definition of A193052 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5^n-4^n-3^n` (program `A193052.P8142829727168776448`, by `A193052.P8142829727168776448.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A193052.P14572956940421825730

`5^n-3^n-4^n`
-/

namespace A193052.P14572956940421825730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℤ) - (3 ^ n : ℤ) - (4 ^ n : ℤ)

end

end A193052.P14572956940421825730

namespace A193052

/-- `5^n-3^n-4^n` -/
def P14572956940421825730.Spec : Prop :=
  ∀ n, P14572956940421825730.a n = A193052 n

/-- Found by the tactic `unfold_ring`. -/
theorem P14572956940421825730.correct : P14572956940421825730.Spec := by
  intro n
  simp only [A193052, Nat.add_sub_cancel, A193052.P14572956940421825730.a, A193052.P8142829727168776448.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A193052

/-! ## A193052.P8142829727168776448

`5^n-4^n-3^n`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193052

/-- `5^n-4^n-3^n` -/
def P8142829727168776448.Spec : Prop :=
  ∀ n, P8142829727168776448.a n = A193052 n

theorem P8142829727168776448.correct : P8142829727168776448.Spec := by
  intro n
  simp only [A193052]

end A193052

/-! ## A193052.P7232722835474538357

`ogf((-1+10x-23x^2)/(1-12x+47x^2-60x^3))`
-/

namespace A193052.P7232722835474538357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 10, -23] [1, -12, 47, -60] n

end

end A193052.P7232722835474538357

namespace A193052

/-- `ogf((-1+10x-23x^2)/(1-12x+47x^2-60x^3))` -/
def P7232722835474538357.Spec : Prop :=
  ∀ n, P7232722835474538357.a n = A193052 n

/-- Found by the tactic `generating_function`. -/
theorem P7232722835474538357.correct : P7232722835474538357.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A193052, Nat.add_sub_cancel, A193052.P7232722835474538357.a, A193052.P8142829727168776448.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A193052

/-! ## A193052.P4355804876807973463

`12*a(n-1)-47*a(n-2)+60*a(n-3)` with `a(0)=-1, a(1)=-2, a(2)=0`
-/

namespace A193052.P4355804876807973463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, -2, 0] fun n a =>
  12 * a (n - 1) - 47 * a (n - 2) + 60 * a (n - 3)

end

end A193052.P4355804876807973463

namespace A193052

/-- `12*a(n-1)-47*a(n-2)+60*a(n-3)` -/
def P4355804876807973463.Spec : Prop :=
  ∀ n, P4355804876807973463.a n = A193052 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4355804876807973463.correct : P4355804876807973463.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A193052, Nat.add_sub_cancel, A193052.P4355804876807973463.a, A193052.P8142829727168776448.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A193052, Nat.add_sub_cancel, A193052.P4355804876807973463.a, A193052.P8142829727168776448.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A193052

/-! ## A193052.P17817128398443100192

`∑{#}[n, C(n, #)*A137786(#)]`
-/

namespace A193052.P17817128398443100192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A137786 k

end

end A193052.P17817128398443100192

namespace A193052

/-- `∑{#}[n, C(n, #)*A137786(#)]` -/
def P17817128398443100192.Spec : Prop :=
  ∀ n, P17817128398443100192.a n = A193052 n

end A193052

/-! ## A193052.P10649004605857422545

`Δ[A007798(n)-A002450(n)]`
-/

namespace A193052.P10649004605857422545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007798 n - A002450 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193052.P10649004605857422545

namespace A193052

/-- `Δ[A007798(n)-A002450(n)]` -/
def P10649004605857422545.Spec : Prop :=
  ∀ n, P10649004605857422545.a n = A193052 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10649004605857422545.correct : P10649004605857422545.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193052] [A193052.P10649004605857422545.f1, A193052.P10649004605857422545.a, A193052.P8142829727168776448.a] [A002450, A002450.P11965591501849022414.a, A007798, A007798.P3646928430632063612.a]

end A193052

/-! ## A193052.P6967769820403040178

`Δ[A003463(n)-A036557(2*n+1)]`
-/

namespace A193052.P6967769820403040178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003463 n - A036557 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193052.P6967769820403040178

namespace A193052

/-- `Δ[A003463(n)-A036557(2*n+1)]` -/
def P6967769820403040178.Spec : Prop :=
  ∀ n, P6967769820403040178.a n = A193052 n

end A193052

/-! ## A193052.P15486708039296613321

`Δ[A003463(n)-(A007051(n)+A002450(n))]`
-/

namespace A193052.P15486708039296613321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003463 n - (A007051 n + A002450 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193052.P15486708039296613321

namespace A193052

/-- `Δ[A003463(n)-(A007051(n)+A002450(n))]` -/
def P15486708039296613321.Spec : Prop :=
  ∀ n, P15486708039296613321.a n = A193052 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15486708039296613321.correct : P15486708039296613321.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193052] [A193052.P15486708039296613321.f1, A193052.P15486708039296613321.a, A193052.P8142829727168776448.a] [A002450, A002450.P11965591501849022414.a, A003463, A003463.P9179413395597355560.a, A007051, A007051.P7538091996316338365.a]

end A193052

/-!
# A193053: a(n) = (14*n*(n+3) + (2*n-5)*(-1)^n + 21)/16.

The programs for A193053, the canonical program `A193053.P9112538412696112889` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193053 has offset 0).

The definition of A193053 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A193053.anchor (n : ℕ) : (A193053 n : ℚ) = ((14 * n * (n + 3) : ℤ) + ((2 * n : ℤ) - 5) * (-1) ^ n + 21 : ℚ) / 16` in `Proof.A193.A193053`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A193053.P7071906815572133843

`ogf((1+4x+3x^2-x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A193053.P7071906815572133843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 3, -1] [1, -1, -2, 2, 1, -1] n

end

end A193053.P7071906815572133843

namespace A193053

/-- `ogf((1+4x+3x^2-x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P7071906815572133843.Spec : Prop :=
  ∀ n, P7071906815572133843.a n = A193053 n

end A193053

/-! ## A193053.P9112538412696112889

`(14*n*(n+3)+(2*n-5)*(-1)^n+21)/16`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193053

/-- `(14*n*(n+3)+(2*n-5)*(-1)^n+21)/16` -/
def P9112538412696112889.Spec : Prop :=
  ∀ n, P9112538412696112889.a n = (A193053 n : ℚ)

end A193053

/-! ## A193053.P13739462359806345897

`A195020(n)+n+1`
-/

namespace A193053.P13739462359806345897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195020 n + (n : ℤ) + 1

end

end A193053.P13739462359806345897

namespace A193053

/-- `A195020(n)+n+1` -/
def P13739462359806345897.Spec : Prop :=
  ∀ n, P13739462359806345897.a n = A193053 n

end A193053

/-! ## A193053.P13805151015526392454

`∑[gcd(2, n)+a(n-2)+2]` with `a(0)=1, a(1)=4`
-/

namespace A193053.P13805151015526392454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  Nat.gcd 2 n + (f1 (n - 2) + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193053.P13805151015526392454

namespace A193053

/-- `∑[gcd(2, n)+a(n-2)+2]` -/
def P13805151015526392454.Spec : Prop :=
  ∀ n, (P13805151015526392454.a n : ℤ) = A193053 n

end A193053

/-! ## A193053.P12882095273235550129

`∑[a(n-2)+4-n%2]` with `a(0)=1, a(1)=4`
-/

namespace A193053.P12882095273235550129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  f1 (n - 2) + (4 - ((n % 2 : ℕ) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193053.P12882095273235550129

namespace A193053

/-- `∑[a(n-2)+4-n%2]` -/
def P12882095273235550129.Spec : Prop :=
  ∀ n, P12882095273235550129.a n = A193053 n

end A193053

/-! ## A193053.P11632403893451084467

`∑[∑[a(n-2)+(-1)^n]]` with `a(0)=1, a(1)=3, a(2)=1`
-/

namespace A193053.P11632403893451084467
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 1] fun n f2 =>
  f2 (n - 2) + (-1) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193053.P11632403893451084467

namespace A193053

/-- `∑[∑[a(n-2)+(-1)^n]]` -/
def P11632403893451084467.Spec : Prop :=
  ∀ n, P11632403893451084467.a n = A193053 n

end A193053

/-! ## A193053.P13125292467675758331

`A195020(n)+n+1`
-/

namespace A193053.P13125292467675758331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195020 n + (n + 1 : ℤ)

end

end A193053.P13125292467675758331

namespace A193053

/-- `A195020(n)+n+1` -/
def P13125292467675758331.Spec : Prop :=
  ∀ n, P13125292467675758331.a n = A193053 n

end A193053

/-! ## A193053.P4148773819684312773

`∑[2*(n+1)-A057979(n)]`
-/

namespace A193053.P4148773819684312773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A057979 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193053.P4148773819684312773

namespace A193053

/-- `∑[2*(n+1)-A057979(n)]` -/
def P4148773819684312773.Spec : Prop :=
  ∀ n, P4148773819684312773.a n = A193053 n

end A193053

/-! ## A193053.P2769235000309399976

`A271937(n)-a(n-1)+n` with `a(0)=1`
-/

namespace A193053.P2769235000309399976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A271937 n - a (n - 1) + (n : ℤ)

end

end A193053.P2769235000309399976

namespace A193053

/-- `A271937(n)-a(n-1)+n` -/
def P2769235000309399976.Spec : Prop :=
  ∀ n, P2769235000309399976.a n = A193053 n

end A193053

/-! ## A193053.P6676680031086415213

`A135276(n)+A111710(n+1)`
-/

namespace A193053.P6676680031086415213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135276 n + A111710 (n + 1)

end

end A193053.P6676680031086415213

namespace A193053

/-- `A135276(n)+A111710(n+1)` -/
def P6676680031086415213.Spec : Prop :=
  ∀ n, P6676680031086415213.a n = A193053 n

end A193053

/-! ## A193053.P12816895892725942989

`A130472(n)+A118277(n+1)`
-/

namespace A193053.P12816895892725942989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130472 n + A118277 (n + 1)

end

end A193053.P12816895892725942989

namespace A193053

/-- `A130472(n)+A118277(n+1)` -/
def P12816895892725942989.Spec : Prop :=
  ∀ n, P12816895892725942989.a n = A193053 n

end A193053

/-! ## A193053.P1972336561579294017

`A211538(n+1)+A052905(n)`
-/

namespace A193053.P1972336561579294017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211538 (n + 1) + A052905 n

end

end A193053.P1972336561579294017

namespace A193053

/-- `A211538(n+1)+A052905(n)` -/
def P1972336561579294017.Spec : Prop :=
  ∀ n, P1972336561579294017.a n = A193053 n

end A193053

/-! ## A193053.P12887917738242820893

`A194073(n+1)+A165157(n)`
-/

namespace A193053.P12887917738242820893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194073 (n + 1) + A165157 n

end

end A193053.P12887917738242820893

namespace A193053

/-- `A194073(n+1)+A165157(n)` -/
def P12887917738242820893.Spec : Prop :=
  ∀ n, P12887917738242820893.a n = A193053 n

end A193053

/-! ## A193053.P13336867911861125103

`A118277(n+1)-A001057(n)`
-/

namespace A193053.P13336867911861125103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118277 (n + 1) - A001057 n

end

end A193053.P13336867911861125103

namespace A193053

/-- `A118277(n+1)-A001057(n)` -/
def P13336867911861125103.Spec : Prop :=
  ∀ n, P13336867911861125103.a n = A193053 n

end A193053

/-! ## A193053.P15509938566540141930

`A171769(n+1)-A114220(n)`
-/

namespace A193053.P15509938566540141930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171769 (n + 1) - A114220 n

end

end A193053.P15509938566540141930

namespace A193053

/-- `A171769(n+1)-A114220(n)` -/
def P15509938566540141930.Spec : Prop :=
  ∀ n, P15509938566540141930.a n = A193053 n

end A193053

/-! ## A193053.P5311145032755406662

`A006010(n+1)-A331429(n)`
-/

namespace A193053.P5311145032755406662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006010 (n + 1) - A331429 n

end

end A193053.P5311145032755406662

namespace A193053

/-- `A006010(n+1)-A331429(n)` -/
def P5311145032755406662.Spec : Prop :=
  ∀ n, P5311145032755406662.a n = A193053 n

end A193053

/-! ## A193053.P10609710009513932590

`A026381(n+2)-A131805(n)`
-/

namespace A193053.P10609710009513932590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026381 (n + 2) - A131805 n

end

end A193053.P10609710009513932590

namespace A193053

/-- `A026381(n+2)-A131805(n)` -/
def P10609710009513932590.Spec : Prop :=
  ∀ n, P10609710009513932590.a n = A193053 n

end A193053

/-! ## A193053.P12250231044513078042

`∑[A005408(n)+1-A057979(n)]`
-/

namespace A193053.P12250231044513078042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n + (1 - A057979 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193053.P12250231044513078042

namespace A193053

/-- `∑[A005408(n)+1-A057979(n)]` -/
def P12250231044513078042.Spec : Prop :=
  ∀ n, P12250231044513078042.a n = A193053 n

end A193053

/-! ## A193053.P2809562830869712183

`A002378(n)-∑[A057979(n)-2]`
-/

namespace A193053.P2809562830869712183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193053.P2809562830869712183

namespace A193053

/-- `A002378(n)-∑[A057979(n)-2]` -/
def P2809562830869712183.Spec : Prop :=
  ∀ n, P2809562830869712183.a n = A193053 n

end A193053

/-! ## A193053.P16392610603787234050

`∑[∑[A000034(n)²]]-A001318(n)`
-/

namespace A193053.P16392610603787234050
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A001318 n

end

end A193053.P16392610603787234050

namespace A193053

/-- `∑[∑[A000034(n)²]]-A001318(n)` -/
def P16392610603787234050.Spec : Prop :=
  ∀ n, P16392610603787234050.a n = A193053 n

end A193053

/-!
# A193056: Reciprocals are the complement to logarithm of Riemann zeta. a(1)=0, for n>1: a(n) = A008683(n) + A100995(n).

The programs for A193056, the canonical program `A193056.P17018867967852316490` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193056 has offset 1).

The definition of A193056 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193056.P17018867967852316490

`A100995(n+1)-round(-(∏{p}[n+1, -#]/(n+3)))`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A193056

/-- `A100995(n+1)-round(-(∏{p}[n+1, -#]/(n+3)))` -/
def P17018867967852316490.Spec : Prop :=
  ∀ n, P17018867967852316490.a n = A193056 (n + 1)

theorem P17018867967852316490.correct : P17018867967852316490.Spec := by
  intro n
  simp only [A193056, Nat.add_sub_cancel]

end A193056

/-! ## A193056.P6247560367390459928

`A100995(1+n)-A157658(n+1)`
-/

namespace A193056.P6247560367390459928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100995 (1 + n) - A157658 (n + 1)

end

end A193056.P6247560367390459928

namespace A193056

/-- `A100995(1+n)-A157658(n+1)` -/
def P6247560367390459928.Spec : Prop :=
  ∀ n, P6247560367390459928.a n = A193056 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6247560367390459928.correct : P6247560367390459928.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193056] [A193056.P6247560367390459928.a, A193056.P17018867967852316490.f1, A193056.P17018867967852316490.a] [A100995, A100995.P515386377817646012.f1, A100995.P515386377817646012.a, A157658, A157658.P9261385800012601708.f1, A157658.P9261385800012601708.a]

end A193056

/-! ## A193056.P11496002400994050756

`(A100995(n+1)+A008683(n+1))%(n+1)`
-/

namespace A193056.P11496002400994050756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A100995 (n + 1) + A008683 (n + 1)) (n + 1 : ℤ)

end

end A193056.P11496002400994050756

namespace A193056

/-- `(A100995(n+1)+A008683(n+1))%(n+1)` -/
def P11496002400994050756.Spec : Prop :=
  ∀ n, P11496002400994050756.a n = A193056 (n + 1)

end A193056

/-! ## A193056.P13966337054938293117

`A001222(A100994(n+1))-A157658(n+1)`
-/

namespace A193056.P13966337054938293117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A100994 (n + 1)).toNat - A157658 (n + 1)

end

end A193056.P13966337054938293117

namespace A193056

/-- `A001222(A100994(n+1))-A157658(n+1)` -/
def P13966337054938293117.Spec : Prop :=
  ∀ n, P13966337054938293117.a n = A193056 (n + 1)

end A193056

/-! ## A193056.P4851080743228252902

`(A052409(A014963(n+1))+A008683(n+1))*A052409(n+1)`
-/

namespace A193056.P4851080743228252902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A052409 (A014963 (n + 1)).toNat + A008683 (n + 1)) * A052409 (n + 1)

end

end A193056.P4851080743228252902

namespace A193056

/-- `(A052409(A014963(n+1))+A008683(n+1))*A052409(n+1)` -/
def P4851080743228252902.Spec : Prop :=
  ∀ n, P4851080743228252902.a n = A193056 (n + 1)

end A193056

/-! ## A193056.P7493677286568706027

`A008683(n+1)-A005361(n+1)*A008683(A034444(n+1))`
-/

namespace A193056.P7493677286568706027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) - A005361 (n + 1) * A008683 (A034444 (n + 1)).toNat

end

end A193056.P7493677286568706027

namespace A193056

/-- `A008683(n+1)-A005361(n+1)*A008683(A034444(n+1))` -/
def P7493677286568706027.Spec : Prop :=
  ∀ n, P7493677286568706027.a n = A193056 (n + 1)

end A193056

/-! ## A193056.P2500928720788539533

`A100995(A045965(n+1))-A157657(n+1)`
-/

namespace A193056.P2500928720788539533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100995 (A045965 (n + 1)).toNat - A157657 (n + 1)

end

end A193056.P2500928720788539533

namespace A193056

/-- `A100995(A045965(n+1))-A157657(n+1)` -/
def P2500928720788539533.Spec : Prop :=
  ∀ n, P2500928720788539533.a n = A193056 (n + 1)

end A193056

/-! ## A193056.P11629914931015943235

`A157657(2*A045965(n+1))+A100995(n+1)`
-/

namespace A193056.P11629914931015943235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157657 (2 * A045965 (n + 1)).toNat + A100995 (n + 1)

end

end A193056.P11629914931015943235

namespace A193056

/-- `A157657(2*A045965(n+1))+A100995(n+1)` -/
def P11629914931015943235.Spec : Prop :=
  ∀ n, P11629914931015943235.a n = A193056 (n + 1)

end A193056

/-!
# A193057: Number of size n nonnegative integer arrays with new values introduced in increasing order from 0, and no 2 consecutive elements totalling n or more.

The programs for A193057, there is no canonical definition to state claims against.
-/

/-! ## A193057.P4085894739725035863

`∑[A277711(A000110(n)*A113547(n+1))]`
-/

namespace A193057.P4085894739725035863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277711 (A000110 n * A113547 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193057.P4085894739725035863

/-! ## A193057.P10318957627095562666

`A302497(A026765(n))`
-/

namespace A193057.P10318957627095562666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302497 (A026765 n).toNat

end

end A193057.P10318957627095562666

/-!
# A193058: Number of size n nonnegative integer arrays with new values introduced in increasing order from 0, and no 3 consecutive elements totalling n or more.

The programs for A193058, there is no canonical definition to state claims against.
-/

/-! ## A193058.P12951104950882881711

`A309326(A102726(n))+A065619(n+1)`
-/

namespace A193058.P12951104950882881711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309326 (A102726 n).toNat + A065619 (n + 1)

end

end A193058.P12951104950882881711

/-! ## A193058.P10649294579966927442

`A094331(A000124(n))+A072114(A286761(n))+n`
-/

namespace A193058.P10649294579966927442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094331 (A000124 n).toNat + (A072114 (A286761 n).toNat + (n : ℤ))

end

end A193058.P10649294579966927442

/-! ## A193058.P9802622603453630150

`A069905(A000040(n+1))+A003074(A105484(n+4))+1`
-/

namespace A193058.P9802622603453630150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069905 (A000040 (n + 1)).toNat + (A003074 (A105484 (n + 4)).toNat + 1)

end

end A193058.P9802622603453630150

/-!
# A193059: Number of size n nonnegative integer arrays with new values introduced in increasing order from 0, and no 4 consecutive elements totalling n or more.

The programs for A193059, there is no canonical definition to state claims against.
-/

/-! ## A193059.P10038862322181063628

`A228246(A022493(n))+n`
-/

namespace A193059.P10038862322181063628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228246 (A022493 n).toNat + (n : ℤ)

end

end A193059.P10038862322181063628

/-! ## A193059.P3611500399104846838

`∑[A335380(A090368(n!))+floor(n/3)]`
-/

namespace A193059.P3611500399104846838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335380 (A090368 (Nat.factorial n)).toNat + ⌊(n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193059.P3611500399104846838

/-! ## A193059.P14605039091468914736

`round(A155222(2*n+3)/A155226(2*n+3))`
-/

namespace A193059.P14605039091468914736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A155222 (2 * n + 3) : ℚ) / (A155226 (2 * n + 3) : ℚ))

end

end A193059.P14605039091468914736

/-!
# A193060: Number of size n nonnegative integer arrays with new values introduced in increasing order from 0, and no 5 consecutive elements totalling n or more.

The programs for A193060, there is no canonical definition to state claims against.
-/

/-! ## A193060.P2380231094888764646

`A283467(A058693(n+3)+2)`
-/

namespace A193060.P2380231094888764646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283467 (A058693 (n + 3) + 2).toNat

end

end A193060.P2380231094888764646

/-! ## A193060.P14048795278614991114

`A055930(A326563(n)+A055922(3*n))`
-/

namespace A193060.P14048795278614991114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055930 (A326563 n + A055922 (3 * n)).toNat

end

end A193060.P14048795278614991114

/-! ## A193060.P18127253038969531352

`A111439(A069725(n+1)*A130146(n+1))`
-/

namespace A193060.P18127253038969531352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111439 (A069725 (n + 1) * A130146 (n + 1)).toNat

end

end A193060.P18127253038969531352

/-!
# A193061: Number of size n nonnegative integer arrays with new values introduced in increasing order from 0, and no 6 consecutive elements totalling n or more.

The programs for A193061, there is no canonical definition to state claims against.
-/

/-! ## A193061.P7330201024695774194

`A193062(∑[A053497(n)])`
-/

namespace A193061.P7330201024695774194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053497 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193062 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A193061.P7330201024695774194

/-!
# A193065: Odd numbers N for which numerator(sigma(N)/N) is a prime.

The programs for A193065, there is no canonical definition to state claims against.
-/

/-! ## A193065.P13717128665706152438

`A193066(n+1)²`
-/

namespace A193065.P13717128665706152438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1) ^ 2

end

end A193065.P13717128665706152438

/-! ## A193065.P8988765416335999355

`(A008836(n+1)*A193066(n+1))^2`
-/

namespace A193065.P8988765416335999355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008836 (n + 1) * A193066 (n + 1)) ^ 2

end

end A193065.P8988765416335999355

/-! ## A193065.P14425320316993345875

`A193066(A000027(n+1))*A193066(n+1)`
-/

namespace A193065.P14425320316993345875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (A000027 (n + 1)).toNat * A193066 (n + 1)

end

end A193065.P14425320316993345875

/-! ## A193065.P18342058588497825068

`A193066(n+1)*A193066(A005408(n)-n)`
-/

namespace A193065.P18342058588497825068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1) * A193066 (A005408 n - (n : ℤ)).toNat

end

end A193065.P18342058588497825068

/-! ## A193065.P6801901105785379725

`A193066(n+1)*A193066((n+1)%A094305(n+1))`
-/

namespace A193065.P6801901105785379725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1) * A193066 (Int.tmod (n + 1 : ℤ) (A094305 (n + 1))).toNat

end

end A193065.P6801901105785379725

/-! ## A193065.P13242235209411673243

`(A193066(n+2)-Δ[A193066(n+1)])^2`
-/

namespace A193065.P13242235209411673243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A193066 (n + 2) - (f1 (n + 1) - f1 n)) ^ 2

end

end A193065.P13242235209411673243

/-! ## A193065.P5432439856854718901

`A000290(2*A193066(n+1)-A193066(n+1))`
-/

namespace A193065.P5432439856854718901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (2 * A193066 (n + 1) - A193066 (n + 1)).toNat

end

end A193065.P5432439856854718901

/-!
# A193066: Odd numbers N such that numerator(sigma(N^2)/N^2) is a prime.

The programs for A193066, there is no canonical definition to state claims against.
-/

/-! ## A193066.P11551609801718366488

`A000196(A193065(n+1))`
-/

namespace A193066.P11551609801718366488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A193065 (n + 1)).toNat

end

end A193066.P11551609801718366488

/-! ## A193066.P5625027396997908758

`sqrt(A193065(n+1))`
-/

namespace A193066.P5625027396997908758
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A193065 (n + 1) : ℝ)

end

end A193066.P5625027396997908758

/-! ## A193066.P10563241362610707479

`∩[A175679(n+1), A401385(n+1)]`
-/

namespace A193066.P10563241362610707479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175679 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401385 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193066.P10563241362610707479

/-! ## A193066.P4833521144530204112

`∩[A247424(n+1), A401385(n+1)]`
-/

namespace A193066.P4833521144530204112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247424 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401385 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193066.P4833521144530204112

/-! ## A193066.P15018379144801389044

`∩[A353685(n+1), A401385(n+1)]`
-/

namespace A193066.P15018379144801389044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353685 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401385 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193066.P15018379144801389044

/-!
# A193067: The number of isomorphism classes of connected Alexander (a.k.a. indecomposable affine) quandles of order n.

The programs for A193067, there is no canonical definition to state claims against.
-/

/-! ## A193067.P6192743692777660303

`A177886(n+1)-A102683(A131269(n))`
-/

namespace A193067.P6192743692777660303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177886 (n + 1) - A102683 (A131269 n).toNat

end

end A193067.P6192743692777660303

/-! ## A193067.P16611496624323986915

`A177886(n+1)-A088806(A091955(n+1))`
-/

namespace A193067.P16611496624323986915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177886 (n + 1) - A088806 (A091955 (n + 1)).toNat

end

end A193067.P16611496624323986915

/-! ## A193067.P6053241061576056921

`ceil(A177886(n+1)/A342017(A074860(n)))`
-/

namespace A193067.P6053241061576056921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A177886 (n + 1) : ℚ) / (A342017 (A074860 n).toNat : ℚ)⌉

end

end A193067.P6053241061576056921

/-! ## A193067.P17222177822584459820

`A225744(n+1)-A102679(A075500(n+1))`
-/

namespace A193067.P17222177822584459820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225744 (n + 1) - A102679 (A075500 (n + 1)).toNat

end

end A193067.P17222177822584459820

/-!
# A193068: Generating primitive Pythagorean triangles by using (n, n+1) gives perimeters for each n. This sequence lists the sum of these perimeters for each n triangles.

The programs for A193068, the canonical program `A193068.P6563937793198231246` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193068 has offset 1).

The definition of A193068 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193068.P11843827324517754067

`ogf((12-6x+2x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A193068.P11843827324517754067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, -6, 2] [1, -4, 6, -4, 1] n

end

end A193068.P11843827324517754067

namespace A193068

/-- `ogf((12-6x+2x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P11843827324517754067.Spec : Prop :=
  ∀ n, P11843827324517754067.a n = A193068 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11843827324517754067.correct : P11843827324517754067.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A193068, Nat.add_sub_cancel, A193068.P11843827324517754067.a, A193068.P6563937793198231246.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A193068

/-! ## A193068.P11759628649292139535

`(n+1)*(4*(n+1)²+15*(n+1)+17)/3`
-/

namespace A193068.P11759628649292139535
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (4 * (n + 1) ^ 2 + 15 * (n + 1) + 17) : ℚ) / 3

end

end A193068.P11759628649292139535

namespace A193068

/-- `(n+1)*(4*(n+1)²+15*(n+1)+17)/3` -/
def P11759628649292139535.Spec : Prop :=
  ∀ n, P11759628649292139535.a n = (A193068 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11759628649292139535.correct : P11759628649292139535.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A193068, Nat.add_sub_cancel, A193068.P11759628649292139535.a, A193068.P6563937793198231246.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A193068, Nat.add_sub_cancel, A193068.P11759628649292139535.a, A193068.P6563937793198231246.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A193068

/-! ## A193068.P6563937793198231246

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=12, a(1)=42, a(2)=98, a(3)=188`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193068

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P6563937793198231246.Spec : Prop :=
  ∀ n, P6563937793198231246.a n = A193068 (n + 1)

theorem P6563937793198231246.correct : P6563937793198231246.Spec := by
  intro n
  simp only [A193068, Nat.add_sub_cancel]

end A193068

/-! ## A193068.P2961420584655280826

`2*(A002412(n+2)-1)`
-/

namespace A193068.P2961420584655280826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A002412 (n + 2) - 1)

end

end A193068.P2961420584655280826

namespace A193068

/-- `2*(A002412(n+2)-1)` -/
def P2961420584655280826.Spec : Prop :=
  ∀ n, P2961420584655280826.a n = A193068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2961420584655280826.correct : P2961420584655280826.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193068] [A193068.P2961420584655280826.a, A193068.P6563937793198231246.a] [A002412, A002412.P686406262473725018.a]

end A193068

/-! ## A193068.P1443041923090608205

`∑[2*C(2*(n+2), 2)]`
-/

namespace A193068.P1443041923090608205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (2 * (n + 2)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193068.P1443041923090608205

namespace A193068

/-- `∑[2*C(2*(n+2), 2)]` -/
def P1443041923090608205.Spec : Prop :=
  ∀ n, (P1443041923090608205.a n : ℤ) = A193068 (n + 1)

end A193068

/-! ## A193068.P11662537938067292652

`∑[∑[a(n-1)+8]]` with `a(0)=12, a(1)=18`
-/

namespace A193068.P11662537938067292652
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [12, 18] fun n f2 =>
  f2 (n - 1) + 8

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193068.P11662537938067292652

namespace A193068

/-- `∑[∑[a(n-1)+8]]` -/
def P11662537938067292652.Spec : Prop :=
  ∀ n, (P11662537938067292652.a n : ℤ) = A193068 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11662537938067292652.correct : P11662537938067292652.Spec := by
  sequence_tactic Tactics.keepers_merged [A193068] [A193068.P11662537938067292652.f2, A193068.P11662537938067292652.f1, A193068.P11662537938067292652.a, A193068.P6563937793198231246.a] []

end A193068

/-! ## A193068.P16301850074591431665

`∑[A228318(n+1)-3]`
-/

namespace A193068.P16301850074591431665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228318 (n + 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193068.P16301850074591431665

namespace A193068

/-- `∑[A228318(n+1)-3]` -/
def P16301850074591431665.Spec : Prop :=
  ∀ n, P16301850074591431665.a n = A193068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16301850074591431665.correct : P16301850074591431665.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193068] [A193068.P16301850074591431665.f1, A193068.P16301850074591431665.a, A193068.P6563937793198231246.a] [A228318, A228318.P17680154182974769730.a]

end A193068

/-! ## A193068.P5606954600037731276

`A130809(n+3)+A028552(n+1)`
-/

namespace A193068.P5606954600037731276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130809 (n + 3) + A028552 (n + 1)

end

end A193068.P5606954600037731276

namespace A193068

/-- `A130809(n+3)+A028552(n+1)` -/
def P5606954600037731276.Spec : Prop :=
  ∀ n, P5606954600037731276.a n = A193068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5606954600037731276.correct : P5606954600037731276.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193068] [A193068.P5606954600037731276.a, A193068.P6563937793198231246.a] [A028552, A028552.P13982725828206412774.a, A130809, A130809.P3060772486719395803.a]

end A193068

/-! ## A193068.P13093118680248012040

`∑[A280344(n+1)]`
-/

namespace A193068.P13093118680248012040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280344 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193068.P13093118680248012040

namespace A193068

/-- `∑[A280344(n+1)]` -/
def P13093118680248012040.Spec : Prop :=
  ∀ n, P13093118680248012040.a n = A193068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13093118680248012040.correct : P13093118680248012040.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193068] [A193068.P13093118680248012040.f1, A193068.P13093118680248012040.a, A193068.P6563937793198231246.a] [A280344, A280344.P9755056991855217700.a]

end A193068

/-! ## A193068.P12033400239188461562

`∑[A002939(n+2)]`
-/

namespace A193068.P12033400239188461562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002939 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193068.P12033400239188461562

namespace A193068

/-- `∑[A002939(n+2)]` -/
def P12033400239188461562.Spec : Prop :=
  ∀ n, P12033400239188461562.a n = A193068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12033400239188461562.correct : P12033400239188461562.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193068] [A193068.P12033400239188461562.f1, A193068.P12033400239188461562.a, A193068.P6563937793198231246.a] [A002939, A002939.P11095602872349887610.a]

end A193068

/-! ## A193068.P11613180746889344526

`∑[A082108(n+1)+1]`
-/

namespace A193068.P11613180746889344526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082108 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193068.P11613180746889344526

namespace A193068

/-- `∑[A082108(n+1)+1]` -/
def P11613180746889344526.Spec : Prop :=
  ∀ n, P11613180746889344526.a n = A193068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11613180746889344526.correct : P11613180746889344526.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193068] [A193068.P11613180746889344526.f1, A193068.P11613180746889344526.a, A193068.P6563937793198231246.a] [A082108, A082108.P8640110216624797441.a]

end A193068

/-! ## A193068.P15424100193897016105

`Δ[(n+1)*A180118(n)]`
-/

namespace A193068.P15424100193897016105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A180118 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193068.P15424100193897016105

namespace A193068

/-- `Δ[(n+1)*A180118(n)]` -/
def P15424100193897016105.Spec : Prop :=
  ∀ n, P15424100193897016105.a n = A193068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15424100193897016105.correct : P15424100193897016105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193068] [A193068.P15424100193897016105.f1, A193068.P15424100193897016105.a, A193068.P6563937793198231246.a] [A180118, A180118.P4718748631224548894.a]

end A193068

/-! ## A193068.P2713047783785518264

`∑[A300758(n+1)/(n+1)]`
-/

namespace A193068.P2713047783785518264
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A300758 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193068.P2713047783785518264

namespace A193068

/-- `∑[A300758(n+1)/(n+1)]` -/
def P2713047783785518264.Spec : Prop :=
  ∀ n, P2713047783785518264.a n = (A193068 (n + 1) : ℚ)

end A193068

/-! ## A193068.P7330399699860010578

`∑[A164897(n+1)]+(n+1)²`
-/

namespace A193068.P7330399699860010578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164897 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((n + 1) ^ 2 : ℤ)

end

end A193068.P7330399699860010578

namespace A193068

/-- `∑[A164897(n+1)]+(n+1)²` -/
def P7330399699860010578.Spec : Prop :=
  ∀ n, P7330399699860010578.a n = A193068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7330399699860010578.correct : P7330399699860010578.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193068] [A193068.P7330399699860010578.f1, A193068.P7330399699860010578.a, A193068.P6563937793198231246.a] [A164897, A164897.P2809855780232688833.a]

end A193068

/-! ## A193068.P13974528369670820263

`n²+∑[A078370(n+1)]-1`
-/

namespace A193068.P13974528369670820263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078370 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A193068.P13974528369670820263

namespace A193068

/-- `n²+∑[A078370(n+1)]-1` -/
def P13974528369670820263.Spec : Prop :=
  ∀ n, P13974528369670820263.a n = A193068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13974528369670820263.correct : P13974528369670820263.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193068] [A193068.P13974528369670820263.f1, A193068.P13974528369670820263.a, A193068.P6563937793198231246.a] [A078370, A078370.P14272331962349434448.a]

end A193068

/-! ## A193068.P15682643830349769352

`∑[A082109(n+1)]-(n+1)²`
-/

namespace A193068.P15682643830349769352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082109 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 1) ^ 2 : ℤ)

end

end A193068.P15682643830349769352

namespace A193068

/-- `∑[A082109(n+1)]-(n+1)²` -/
def P15682643830349769352.Spec : Prop :=
  ∀ n, P15682643830349769352.a n = A193068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15682643830349769352.correct : P15682643830349769352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193068] [A193068.P15682643830349769352.f1, A193068.P15682643830349769352.a, A193068.P6563937793198231246.a] [A082109, A082109.P15494663758169868970.a]

end A193068

/-! ## A193068.P17832782408547137866

`A111694(n+2)+∑[A116668(n+1)]`
-/

namespace A193068.P17832782408547137866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116668 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111694 (n + 2) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193068.P17832782408547137866

namespace A193068

/-- `A111694(n+2)+∑[A116668(n+1)]` -/
def P17832782408547137866.Spec : Prop :=
  ∀ n, P17832782408547137866.a n = A193068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17832782408547137866.correct : P17832782408547137866.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193068] [A193068.P17832782408547137866.f1, A193068.P17832782408547137866.a, A193068.P6563937793198231246.a] [A111694, A111694.P10360190150979546833.a, A116668, A116668.P6661105361758965347.a, A034856, A034856.P1676305901281367657.a]

end A193068

/-! ## A193068.P13501586303674717659

`A028552(n+1)+2*A210440(n+1)`
-/

namespace A193068.P13501586303674717659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028552 (n + 1) + 2 * A210440 (n + 1)

end

end A193068.P13501586303674717659

namespace A193068

/-- `A028552(n+1)+2*A210440(n+1)` -/
def P13501586303674717659.Spec : Prop :=
  ∀ n, P13501586303674717659.a n = A193068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13501586303674717659.correct : P13501586303674717659.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193068] [A193068.P13501586303674717659.a, A193068.P6563937793198231246.a] [A028552, A028552.P13982725828206412774.a, A210440, A210440.P8137923540614351576.a]

end A193068

/-! ## A193068.P100470600125727593

`A000330(n+1)+A081438(n+1)+n`
-/

namespace A193068.P100470600125727593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 (n + 1) + (A081438 (n + 1) + (n : ℤ))

end

end A193068.P100470600125727593

namespace A193068

/-- `A000330(n+1)+A081438(n+1)+n` -/
def P100470600125727593.Spec : Prop :=
  ∀ n, P100470600125727593.a n = A193068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P100470600125727593.correct : P100470600125727593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193068] [A193068.P100470600125727593.a, A193068.P6563937793198231246.a] [A000330, A000330.P6574240937923917945.a, A081438, A081438.P1060851058232204224.a]

end A193068

/-! ## A193068.P17652020325260488608

`A005563(n+1)+A273316(n+1)+n`
-/

namespace A193068.P17652020325260488608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 (n + 1) + (A273316 (n + 1) + (n : ℤ))

end

end A193068.P17652020325260488608

namespace A193068

/-- `A005563(n+1)+A273316(n+1)+n` -/
def P17652020325260488608.Spec : Prop :=
  ∀ n, P17652020325260488608.a n = A193068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17652020325260488608.correct : P17652020325260488608.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193068] [A193068.P17652020325260488608.a, A193068.P6563937793198231246.a] [A005563, A005563.P13300161655551567421.a, A273316, A273316.P233706607829265150.a]

end A193068

/-!
# A193069: Pretty wild narcissistic numbers - numbers that pwn: - an integer n that can be expressed using just the digits of n (each digit used once only and in order from left to right) and the operators + - * / ^ ! and the radical symbol. Concatenation is allowed.

The programs for A193069, there is no canonical definition to state claims against.
-/

/-! ## A193069.P14412754190708253232

`A064818(2*n+3)-A193470(A148217(n+1))`
-/

namespace A193069.P14412754190708253232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064818 (2 * n + 3) - A193470 (A148217 (n + 1)).toNat

end

end A193069.P14412754190708253232

/-!
# A193070: Odd numbers N for which sigma(N^2) is prime.

The programs for A193070, there is no canonical definition to state claims against.
-/

/-! ## A193070.P16323229739253220405

`A278911(n+1)^(1/2)`
-/

namespace A193070.P16323229739253220405
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A278911 (n + 1) : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A193070.P16323229739253220405

/-! ## A193070.P12447115935877392135

`sqrt(A278911(1+n))`
-/

namespace A193070.P12447115935877392135
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A278911 (1 + n) : ℝ)

end

end A193070.P12447115935877392135

/-! ## A193070.P1986583181577021257

`sqrt(A273459(1+n)/2)`
-/

namespace A193070.P1986583181577021257
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((A273459 (1 + n) : ℚ) / 2 : ℝ)

end

end A193070.P1986583181577021257

/-! ## A193070.P15853067179305739550

`(A273459(n+1)/2)^(1/2)`
-/

namespace A193070.P15853067179305739550
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((A273459 (n + 1) : ℚ) / 2 : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A193070.P15853067179305739550

/-! ## A193070.P2004621839544402539

`root(or(A008966(n+1), A278911(n+1)), 2)`
-/

namespace A193070.P2004621839544402539
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Int.lor (A008966 (n + 1)) (A278911 (n + 1)) : ℝ) ^ (1 / (2 : ℝ))

end

end A193070.P2004621839544402539

/-! ## A193070.P411503293315297929

`row(A247820(n+1))+1`
-/

namespace A193070.P411503293315297929
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A247820 (n + 1)).toNat + 1

end

end A193070.P411503293315297929

/-! ## A193070.P14924004433792261623

`∩[A055638(n+1), A193066(n+1)]`
-/

namespace A193070.P14924004433792261623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055638 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193070.P14924004433792261623

/-! ## A193070.P2886464765243834910

`∩[A055638(n+1), A061345(n)]`
-/

namespace A193070.P2886464765243834910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055638 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061345 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193070.P2886464765243834910

/-! ## A193070.P5758074417168335059

`∩[A061345(n), A193066(n+1)]`
-/

namespace A193070.P5758074417168335059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061345 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193070.P5758074417168335059

/-! ## A193070.P2294572409607777331

`∩[A128603(n+1), A193066(n+1)]`
-/

namespace A193070.P2294572409607777331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128603 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193070.P2294572409607777331

/-! ## A193070.P1468534117582486284

`∩[A193066(n+1), A235868(n+1)]`
-/

namespace A193070.P1468534117582486284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235868 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193070.P1468534117582486284

/-! ## A193070.P8668936474614801312

`∩[A193066(n+1), A283262(n+1)]`
-/

namespace A193070.P8668936474614801312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283262 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193070.P8668936474614801312

/-! ## A193070.P802687595051047031

`∩[A193066(n+1), A380757(n+1)]`
-/

namespace A193070.P802687595051047031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380757 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193070.P802687595051047031

/-! ## A193070.P9228203106657934133

`∩[A193066(n+1), A384419(n+1)]`
-/

namespace A193070.P9228203106657934133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384419 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193070.P9228203106657934133

/-! ## A193070.P15315086871708242976

`∩[A000961(n+1), A193066(n+1)]`
-/

namespace A193070.P15315086871708242976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193070.P15315086871708242976

/-! ## A193070.P12565012456815100933

`∩[A185189(n+1), A193066(n+1)]`
-/

namespace A193070.P12565012456815100933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185189 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193070.P12565012456815100933

/-! ## A193070.P13036060510736776186

`∩[A193066(n+1), A225657(n+1)]`
-/

namespace A193070.P13036060510736776186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225657 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193070.P13036060510736776186

/-! ## A193070.P9176990595021292371

`∩[A193066(n+1), A246655(n+1)]`
-/

namespace A193070.P9176990595021292371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193070.P9176990595021292371

/-! ## A193070.P6953072872181120109

`∩[A059046(n+1), A193066(n+1)]`
-/

namespace A193070.P6953072872181120109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193070.P6953072872181120109

/-! ## A193070.P7409936452615938640

`∩[A141807(n+1), A193066(n+1)]`
-/

namespace A193070.P7409936452615938640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141807 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193070.P7409936452615938640

/-!
# A193071: Odd numbers N for which sigma(N^2) is not prime.

The programs for A193071, there is no canonical definition to state claims against.
-/

/-! ## A193071.P2536143344452169951

`record[A093178(comp[A193070(n+1)])]`
-/

namespace A193071.P2536143344452169951
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193070 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A193071.P2536143344452169951

/-! ## A193071.P14251085002954869935

`eq[char[A193070(n+1)], A035457(n)]`
-/

namespace A193071.P14251085002954869935
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193070 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A193071.P14251085002954869935

/-! ## A193071.P7646392891806594829

`eq[char[A193070(n+1)], A056594(n)]`
-/

namespace A193071.P7646392891806594829
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193070 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A193071.P7646392891806594829

/-! ## A193071.P6705518515069643841

`eq[char[A193070(n+1)], A059841(n)]`
-/

namespace A193071.P6705518515069643841
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193070 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A193071.P6705518515069643841

/-! ## A193071.P12081284552783983134

`eq[char[A193070(n+1)], A003966(n+1)]`
-/

namespace A193071.P12081284552783983134
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193070 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003966 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A193071.P12081284552783983134

/-!
# A193072: Odd numbers N for which numerator(sigma(N^2)/N^2) is prime but sigma(N^2) is composite.

The programs for A193072, there is no canonical definition to state claims against.
-/

/-! ## A193072.P1987193550638061535

`filter[A193066(n+1), A354108(#)]`
-/

namespace A193072.P1987193550638061535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354108 (f1 j).toNat = 1) n)

end

end A193072.P1987193550638061535

/-! ## A193072.P8460969051579322197

`∩[A193066(n+1), A401386(n+1)]`
-/

namespace A193072.P8460969051579322197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401386 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193072.P8460969051579322197

/-!
# A193073: Triangle in which n-th row lists all partitions of n, in graded lexicographical ordering.

The programs for A193073, there is no canonical definition to state claims against.
-/

/-! ## A193073.P2549843769143686520

`A097847(A306014(n+2))`
-/

namespace A193073.P2549843769143686520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097847 (A306014 (n + 2)).toNat

end

end A193073.P2549843769143686520

/-! ## A193073.P16621698452083373502

`A334039(A077636(n+2))`
-/

namespace A193073.P16621698452083373502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334039 (A077636 (n + 2)).toNat

end

end A193073.P16621698452083373502

/-!
# A193074: G.f. satisfies A(x) = 1 + Sum_{n>=1} x^n * A(x)^prime(n).

The programs for A193074, there is no canonical definition to state claims against.
-/

/-! ## A193074.P2531447894163914197

`A003074(5*A098614(n))`
-/

namespace A193074.P2531447894163914197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003074 (5 * A098614 n).toNat

end

end A193074.P2531447894163914197

/-! ## A193074.P4006418036420388256

`A328435(n)+A059995(A020699(n))`
-/

namespace A193074.P4006418036420388256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328435 n + A059995 (A020699 n).toNat

end

end A193074.P4006418036420388256

/-! ## A193074.P14995506563113345072

`xor(A287891(n), A326292(A261049(n)))`
-/

namespace A193074.P14995506563113345072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A287891 n) (A326292 (A261049 n).toNat)

end

end A193074.P14995506563113345072

/-!
# A193090: Digital roots of the nonzero pentagonal numbers.

The programs for A193090, the canonical program `A193090.P4664892587809053047` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193090 has offset 1).

The definition of A193090 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193090.P4664892587809053047

`a(n-9)` with `a(0)=1, a(1)=5, a(2)=3, a(3)=4, a(4)=8, a(5)=6, a(6)=7, a(7)=2, a(8)=9`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A193090

/-- `a(n-9)` -/
def P4664892587809053047.Spec : Prop :=
  ∀ n, (P4664892587809053047.a n : ℤ) = A193090 (n + 1)

theorem P4664892587809053047.correct : P4664892587809053047.Spec := by
  intro n
  simp only [A193090, Nat.add_sub_cancel]

end A193090

/-!
# A193091: Augmentation of the triangular array A158405. See Comments.

The programs for A193091, there is no canonical definition to state claims against.
-/

/-! ## A193091.P7937206369222343367

`A111470(A187120(n+3))`
-/

namespace A193091.P7937206369222343367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111470 (A187120 (n + 3)).toNat

end

end A193091.P7937206369222343367

/-! ## A193091.P6727382385432700885

`A062504(A187120(n+3)-1)`
-/

namespace A193091.P6727382385432700885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062504 (A187120 (n + 3) - 1).toNat

end

end A193091.P6727382385432700885

/-! ## A193091.P8688843689245917206

`A191890(A076112(n+1))+A121757(n)`
-/

namespace A193091.P8688843689245917206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191890 (A076112 (n + 1)).toNat + A121757 n

end

end A193091.P8688843689245917206

/-! ## A193091.P5652287369867228000

`A187120(n+3)-A057918(A000110(n))`
-/

namespace A193091.P5652287369867228000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187120 (n + 3) - A057918 (A000110 n).toNat

end

end A193091.P5652287369867228000

/-!
# A193092: Augmentation of the triangular array P given by p(n,k)=k! for 0<=k<=n. See Comments.

The programs for A193092, there is no canonical definition to state claims against.
-/

/-! ## A193092.P6089584434058487872

`A379599(comp[∑[n-1]]%A116430(n))`
-/

namespace A193092.P6089584434058487872
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379599 (Int.tmod (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) (A116430 n)).toNat

end

end A193092.P6089584434058487872

/-! ## A193092.P13439796076255591632

`A263484(n+1)-A018843(A128099(n))`
-/

namespace A193092.P13439796076255591632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263484 (n + 1) - A018843 (A128099 n).toNat

end

end A193092.P13439796076255591632

/-! ## A193092.P1876952511892258971

`A263484(n+1)-A250002(A089949(n))`
-/

namespace A193092.P1876952511892258971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263484 (n + 1) - A250002 (A089949 n).toNat

end

end A193092.P1876952511892258971

/-!
# A193094: Augmentation of the triangular array P=A130296 whose n-th row is (n+1,1,1,1,1...,1) for 0<=k<=n. See Comments.

The programs for A193094, there is no canonical definition to state claims against.
-/

/-! ## A193094.P12676908264908341476

`T(n,k-1)+(col(n)-(row(n)+1))*(T(n-1,k-1)-T(n-1,k))` with `a(0)=1`
-/

namespace A193094.P12676908264908341476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triLeft a n + ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n + 1 : ℤ)) * (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n)

end

end A193094.P12676908264908341476

/-!
# A193095: Number of times n can be written as concatenation of exactly two nonzero squares in decimal representation.

The programs for A193095, there is no canonical definition to state claims against.
-/

/-! ## A193095.P179875800997712732

`char[A038670(n+1)]+char[A191933(n+1)]`
-/

namespace A193095.P179875800997712732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038670 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191933 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

end

end A193095.P179875800997712732

/-! ## A193095.P4530503544919851960

`char[A191933(n+1)]+char[A192993(n+1)]`
-/

namespace A193095.P4530503544919851960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191933 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192993 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

end

end A193095.P4530503544919851960

/-! ## A193095.P6997598942733377687

`char[A191933(n+1)]*A241479(A007437(n+1))`
-/

namespace A193095.P6997598942733377687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191933 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A241479 (A007437 (n + 1)).toNat

end

end A193095.P6997598942733377687

/-!
# A193096: Numbers that cannot be written as concatenation of two nonzero squares in decimal representation.

The programs for A193096, there is no canonical definition to state claims against.
-/

/-! ## A193096.P16000747199656949025

`comp[A191933(n+1)]`
-/

namespace A193096.P16000747199656949025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191933 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A193096.P16000747199656949025

/-! ## A193096.P6783007673900935030

`comp[∪[A038670(n+1), A193097(n+1)]]`
-/

namespace A193096.P6783007673900935030
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038670 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193097 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A193096.P6783007673900935030

/-! ## A193096.P877774436086403661

`eq[0, A193095(n)]`
-/

namespace A193096.P877774436086403661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193095 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A193096.P877774436086403661

/-! ## A193096.P14621644370242700364

`lt[A193095(n), 3/A028310(n)]`
-/

namespace A193096.P14621644370242700364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193095 n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 / (A028310 n : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A193096.P14621644370242700364

/-! ## A193096.P3996587904122908538

`lt[A007090(n*A193095(n)), 6]`
-/

namespace A193096.P3996587904122908538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 ((n : ℤ) * A193095 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A193096.P3996587904122908538

/-! ## A193096.P459852528064003573

`lt[A163874(n*A193095(n)), 6]`
-/

namespace A193096.P459852528064003573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163874 ((n : ℤ) * A193095 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A193096.P459852528064003573

/-! ## A193096.P7479820686816063906

`lt[A193095(n), A294336((n+1)/10^val(n+1, 10))]`
-/

namespace A193096.P7479820686816063906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193095 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294336 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (10 ^ SequenceMachineLib.valuation (n + 1) 10 : ℚ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A193096.P7479820686816063906

/-! ## A193096.P12194834612669253409

`lt[A003185(n)*A193095(n), 6]`
-/

namespace A193096.P12194834612669253409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003185 n * A193095 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A193096.P12194834612669253409

/-! ## A193096.P3658791471789467641

`lt[A193095(n)^(A039997(n+1)+1), 1]`
-/

namespace A193096.P3658791471789467641
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193095 n : ℚ) ^ (A039997 (n + 1) + 1 : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A193096.P3658791471789467641

/-! ## A193096.P14160111287089192262

`lt[A193095(n), A193095(3*n)+1]`
-/

namespace A193096.P14160111287089192262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193095 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193095 (3 * n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A193096.P14160111287089192262

/-! ## A193096.P570888548909351106

`lt[A193095(A233583(n+1)), 1]`
-/

namespace A193096.P570888548909351106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193095 (A233583 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A193096.P570888548909351106

/-! ## A193096.P17326393395358042965

`lt[A193095(n), A065941(A272863(n+1))]`
-/

namespace A193096.P17326393395358042965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193095 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065941 (A272863 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A193096.P17326393395358042965

/-!
# A193097: Numbers that are the concatenation of exactly one pair of nonzero squares.

The programs for A193097, there is no canonical definition to state claims against.
-/

/-! ## A193097.P2308367366877029301

`eq[1, A193095(n)]`
-/

namespace A193097.P2308367366877029301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193095 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A193097.P2308367366877029301

/-! ## A193097.P8698936397386049658

`filter[A191933(n+1), A193095(#)]`
-/

namespace A193097.P8698936397386049658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191933 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A193095 (f1 j).toNat = 1) n)

end

end A193097.P8698936397386049658

/-! ## A193097.P7946956319310025864

`A191933(A247160(n+1)%A145215(n+1))`
-/

namespace A193097.P7946956319310025864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191933 (Int.tmod (A247160 (n + 1)) (A145215 (n + 1))).toNat

end

end A193097.P7946956319310025864

/-! ## A193097.P13541242756062985125

`∩[A191933(n+1), A206476(n+1)]`
-/

namespace A193097.P13541242756062985125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191933 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206476 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193097.P13541242756062985125

/-!
# A193098: E.g.f. A(x) satisfies A'(x) = 1 + A(A(A(x))), with A(0) = 0.

The programs for A193098, there is no canonical definition to state claims against.
-/

/-! ## A193098.P11615454493452148597

`A396971(∑[2+n])`
-/

namespace A193098.P11615454493452148597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396971 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A193098.P11615454493452148597

/-! ## A193098.P3932775797835898122

`or(A004523(n^n), A289683(n))`
-/

namespace A193098.P3932775797835898122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A004523 (n ^ n)) (A289683 n)

end

end A193098.P3932775797835898122

/-!
# A193099: E.g.f. A(x) satisfies A'(x) = 1 + A(A(A(A(x)))), with A(0) = 0.

The programs for A193099, there is no canonical definition to state claims against.
-/

/-! ## A193099.P3565574435899475861

`A396972(∑[2+n])`
-/

namespace A193099.P3565574435899475861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396972 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A193099.P3565574435899475861

