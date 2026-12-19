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
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B002.C008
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
import Seq.B004.C004
import Seq.B005.C000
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A336602: a(n) = 8*a(n-1) - 21*a(n-2) + 20*a(n-3) - 5*a(n-4), with initial terms a(0)=1, a(1)=7, a(2)=35, a(3)=154.

The programs for A336602, the canonical program `A336602.P15740319770779322371` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336602 has offset 0).

The definition of A336602 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*a(n-1)-21*a(n-2)+20*a(n-3)-5*a(n-4)` (program `A336602.P15740319770779322371`, by `A336602.P15740319770779322371.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A336602.P8124042235728382088

`ogf((1-x+x^3)/(1-8x+21x^2-20x^3+5x^4))`
-/

namespace A336602.P8124042235728382088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 0, 1] [1, -8, 21, -20, 5] n

end

end A336602.P8124042235728382088

namespace A336602

/-- `ogf((1-x+x^3)/(1-8x+21x^2-20x^3+5x^4))` -/
def P8124042235728382088.Spec : Prop :=
  ∀ n, P8124042235728382088.a n = A336602 n

/-- Found by the tactic `generating_function`. -/
theorem P8124042235728382088.correct : P8124042235728382088.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A336602, Nat.add_sub_cancel, A336602.P8124042235728382088.a, A336602.P15740319770779322371.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A336602

/-! ## A336602.P15740319770779322371

`8*a(n-1)-21*a(n-2)+20*a(n-3)-5*a(n-4)` with `a(0)=1, a(1)=7, a(2)=35, a(3)=154`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A336602

/-- `8*a(n-1)-21*a(n-2)+20*a(n-3)-5*a(n-4)` -/
def P15740319770779322371.Spec : Prop :=
  ∀ n, P15740319770779322371.a n = A336602 n

theorem P15740319770779322371.correct : P15740319770779322371.Spec := by
  intro n
  simp only [A336602]

end A336602

/-! ## A336602.P16291803556628708653

`A094865(n)+A094825(n+3)`
-/

namespace A336602.P16291803556628708653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094865 n + A094825 (n + 3)

end

end A336602.P16291803556628708653

namespace A336602

/-- `A094865(n)+A094825(n+3)` -/
def P16291803556628708653.Spec : Prop :=
  ∀ n, P16291803556628708653.a n = A336602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16291803556628708653.correct : P16291803556628708653.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336602] [A336602.P16291803556628708653.a, A336602.P15740319770779322371.a] [A094825, A094825.P15200098355374966176.a, A094865, A094865.P5792462987724488191.a]

end A336602

/-! ## A336602.P14495954673406618723

`A094865(n)+Δ[A094865(n+2)]`
-/

namespace A336602.P14495954673406618723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094865 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094865 n + (f1 (n + 1) - f1 n)

end

end A336602.P14495954673406618723

namespace A336602

/-- `A094865(n)+Δ[A094865(n+2)]` -/
def P14495954673406618723.Spec : Prop :=
  ∀ n, P14495954673406618723.a n = A336602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14495954673406618723.correct : P14495954673406618723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336602] [A336602.P14495954673406618723.f1, A336602.P14495954673406618723.a, A336602.P15740319770779322371.a] [A094865, A094865.P5792462987724488191.a]

end A336602

/-! ## A336602.P14430702057183261406

`A094825(n+3)+A081567(n)-A217778(n)`
-/

namespace A336602.P14430702057183261406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094825 (n + 3) + (A081567 n - A217778 n)

end

end A336602.P14430702057183261406

namespace A336602

/-- `A094825(n+3)+A081567(n)-A217778(n)` -/
def P14430702057183261406.Spec : Prop :=
  ∀ n, P14430702057183261406.a n = A336602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14430702057183261406.correct : P14430702057183261406.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336602] [A336602.P14430702057183261406.a, A336602.P15740319770779322371.a] [A081567, A081567.P17864537435507841872.a, A094825, A094825.P15200098355374966176.a, A217778, A217778.P3409557340999074313.a]

end A336602

/-! ## A336602.P10191711108155218356

`A094788(n+3)+A094865(n)-A030191(n+1)`
-/

namespace A336602.P10191711108155218356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094788 (n + 3) + (A094865 n - A030191 (n + 1))

end

end A336602.P10191711108155218356

namespace A336602

/-- `A094788(n+3)+A094865(n)-A030191(n+1)` -/
def P10191711108155218356.Spec : Prop :=
  ∀ n, P10191711108155218356.a n = A336602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10191711108155218356.correct : P10191711108155218356.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336602] [A336602.P10191711108155218356.a, A336602.P15740319770779322371.a] [A030191, A030191.P204622573558910074.a, A094788, A094788.P18266647774665423363.a, A094865, A094865.P5792462987724488191.a]

end A336602

/-! ## A336602.P16891726369382837772

`A094825(n+3)+A217779(n)-A039717(n+1)`
-/

namespace A336602.P16891726369382837772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094825 (n + 3) + (A217779 n - A039717 (n + 1))

end

end A336602.P16891726369382837772

namespace A336602

/-- `A094825(n+3)+A217779(n)-A039717(n+1)` -/
def P16891726369382837772.Spec : Prop :=
  ∀ n, P16891726369382837772.a n = A336602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16891726369382837772.correct : P16891726369382837772.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336602] [A336602.P16891726369382837772.a, A336602.P15740319770779322371.a] [A039717, A039717.P17407296395431737761.a, A094825, A094825.P15200098355374966176.a, A217779, A217779.P15082564209878692397.a]

end A336602

/-!
# A336605: a(n) is the number of partitions of the n-th tetrahedral number (A000292).

The programs for A336605, there is no canonical definition to state claims against.
-/

/-! ## A336605.P10449554515070232989

`A000041(n*(n+1)*(n+2)/6)`
-/

namespace A336605.P10449554515070232989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (SequenceMachineLib.roundAway ((n * (n + 1) * (n + 2) : ℚ) / 6)).toNat

end

end A336605.P10449554515070232989

/-! ## A336605.P17574119996168451129

`A000041(C(2+n, 3))`
-/

namespace A336605.P17574119996168451129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (Nat.choose (2 + n) 3)

end

end A336605.P17574119996168451129

/-! ## A336605.P17202571183352970885

`1+A000065(∑[∑[n]])`
-/

namespace A336605.P17202571183352970885
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A000065 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A336605.P17202571183352970885

/-! ## A336605.P7913461445333565153

`A035363(∑[∑[2*n]])`
-/

namespace A336605.P7913461445333565153
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A336605.P7913461445333565153

/-! ## A336605.P17457846798446728275

`A119620(∑[∑[2*n]])`
-/

namespace A336605.P17457846798446728275
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119620 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A336605.P17457846798446728275

/-!
# A336606: Sum_{n>=0} a(n) * x^n / (n!)^2 = exp(x) / BesselJ(0,2*sqrt(x)).

The programs for A336606, there is no canonical definition to state claims against.
-/

/-! ## A336606.P5616483057789365090

`n!*∑{#}[n, C(n, #)*A000275(#)/#!]`
-/

namespace A336606.P5616483057789365090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1), ((Nat.choose n k : ℤ) * A000275 k : ℚ) / (Nat.factorial k : ℚ))

end

end A336606.P5616483057789365090

/-!
# A336607: Numbers of the form x^3 + x^2*y + x*y^2 + y^3, where x and y are positive integers.

The programs for A336607, there is no canonical definition to state claims against.
-/

/-! ## A336607.P15408219402678438734

`∪[A336995(n+1), A337786(n+1)]`
-/

namespace A336607.P15408219402678438734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337786 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A336607.P15408219402678438734

/-! ## A336607.P9112150646797896460

`∩[A007412(n+1), A348897(n+1)]`
-/

namespace A336607.P9112150646797896460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007412 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336607.P9112150646797896460

/-! ## A336607.P6332751449334081104

`∩[A207188(n+1), A348897(n+1)]`
-/

namespace A336607.P6332751449334081104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207188 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336607.P6332751449334081104

/-! ## A336607.P12858937326190293004

`A000404(n+1)*A357186(A001359(n+1))`
-/

namespace A336607.P12858937326190293004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1) * A357186 (A001359 (n + 1)).toNat

end

end A336607.P12858937326190293004

/-!
# A336608: Sum_{n>=0} a(n) * x^n / (n!)^2 = exp(-x) / BesselJ(0,2*sqrt(x)).

The programs for A336608, there is no canonical definition to state claims against.
-/

/-! ## A336608.P863575090732991554

`n!*∑{#}[n, (-1)^(n-#)*C(n, #)*A000275(#)/#!]`
-/

namespace A336608.P863575090732991554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A000275 k : ℚ) / (Nat.factorial k : ℚ))

end

end A336608.P863575090732991554

/-! ## A336608.P201869558615135489

`A001281(A167008(n))-A057977(n)`
-/

namespace A336608.P201869558615135489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A167008 n).toNat - A057977 n

end

end A336608.P201869558615135489

/-!
# A336609: Sum_{n>=0} a(n) * x^n / (n!)^2 = exp(1 / BesselJ(0,2*sqrt(x)) - 1).

The programs for A336609, there is no canonical definition to state claims against.
-/

/-! ## A336609.P14146347536212985097

`A187330(a(n-1)*∑[n])` with `a(0)=1`
-/

namespace A336609.P14146347536212985097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A187330 (a (n - 1) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A336609.P14146347536212985097

/-!
# A336611: Always start on the lowest digit of a(n), then visit all digits of a(n) in increasing order. The terms of the sequence are the smallest one that force the visitor to walk n steps to complete his tour (a single step drives you from a digit to the closest one).

The programs for A336611, there is no canonical definition to state claims against.
-/

/-! ## A336611.P14637308375213527514

`A083310(A304453(n))`
-/

namespace A336611.P14637308375213527514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083310 (A304453 n).toNat

end

end A336611.P14637308375213527514

/-!
# A336612: Numbers m such that sigma(tau(m)) divides m, where tau(m) is the number of divisors function (A000005) and sigma(m) is the sum of divisors function (A000203).

The programs for A336612, the canonical program `A336612.P16379185797943986426` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336612 has offset 1).

The definition of A336612 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 586 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A336612.P16379185797943986426

`eq[0, (n+1)%A062069(n+1)]+1`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A336612

/-- `eq[0, (n+1)%A062069(n+1)]+1` -/
def P16379185797943986426.Spec : Prop :=
  ∀ n, (P16379185797943986426.a n : ℤ) = A336612 (n + 1)

theorem P16379185797943986426.correct : P16379185797943986426.Spec := by
  intro n
  simp only [A336612, Nat.add_sub_cancel]

end A336612

/-!
# A336613: Numbers m such that tau(sigma(m)) divides m, where tau(m) is the number of divisors function (A000005) and sigma(m) is the sum of divisors function (A000203).

The programs for A336613, the canonical program `A336613.P6967408703762427172` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336613 has offset 1).

The definition of A336613 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 918 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A336613.P6967408703762427172

`lt[(n+1)%A000005(A000203(n+1)), 1]+1`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A336613

/-- `lt[(n+1)%A000005(A000203(n+1)), 1]+1` -/
def P6967408703762427172.Spec : Prop :=
  ∀ n, (P6967408703762427172.a n : ℤ) = A336613 (n + 1)

theorem P6967408703762427172.correct : P6967408703762427172.Spec := by
  intro n
  simp only [A336613, Nat.add_sub_cancel]

end A336613

/-! ## A336613.P11147413039905527868

`lt[n/gcd(A392652(n+1), n+1), 3]+1`
-/

namespace A336613.P11147413039905527868
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Int.gcd (A392652 (n + 1)) (n + 1 : ℤ) : ℚ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n + 1

end

end A336613.P11147413039905527868

namespace A336613

/-- `lt[n/gcd(A392652(n+1), n+1), 3]+1` -/
def P11147413039905527868.Spec : Prop :=
  ∀ n, (P11147413039905527868.a n : ℤ) = A336613 (n + 1)

end A336613

/-! ## A336613.P15671118810840106767

`record[A001616(A359557(n+1))]`
-/

namespace A336613.P15671118810840106767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001616 (A359557 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336613.P15671118810840106767

namespace A336613

/-- `record[A001616(A359557(n+1))]` -/
def P15671118810840106767.Spec : Prop :=
  ∀ n, P15671118810840106767.a n = A336613 (n + 1)

end A336613

/-! ## A336613.P8140898723238046988

`record[A000005(A029042(2*n))]`
-/

namespace A336613.P8140898723238046988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A029042 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336613.P8140898723238046988

namespace A336613

/-- `record[A000005(A029042(2*n))]` -/
def P8140898723238046988.Spec : Prop :=
  ∀ n, P8140898723238046988.a n = A336613 (n + 1)

end A336613

/-! ## A336613.P12193053919522344211

`filter[A355578(n+1), A279693(#)]`
-/

namespace A336613.P12193053919522344211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355578 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A279693 (f1 j).toNat = 1) n)

end

end A336613.P12193053919522344211

namespace A336613

/-- `filter[A355578(n+1), A279693(#)]` -/
def P12193053919522344211.Spec : Prop :=
  ∀ n, P12193053919522344211.a n = A336613 (n + 1)

end A336613

/-!
# A336614: Number of n X n (0,1)-matrices A over the reals such that A^2 is the transpose of A.

The programs for A336614, there is no canonical definition to state claims against.
-/

/-! ## A336614.P17209296222680313048

`A336174(n)+A000079(n)`
-/

namespace A336614.P17209296222680313048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336174 n + A000079 n

end

end A336614.P17209296222680313048

/-! ## A336614.P3309456731653668922

`A336174(n)+2^n`
-/

namespace A336614.P3309456731653668922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336174 n + (2 ^ n : ℤ)

end

end A336614.P3309456731653668922

/-! ## A336614.P10556276537561072645

`∑{#}[n, C(n, #)*A001470(#)]`
-/

namespace A336614.P10556276537561072645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A001470 k

end

end A336614.P10556276537561072645

/-! ## A336614.P539020856703560100

`∑{#}[floor(n/3), 2^(n-3*#)*n!/(3^#*(n-3*#)!*#!)]`
-/

namespace A336614.P539020856703560100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (2 : ℚ) ^ ((n : ℤ) - (3 * k : ℤ) : ℤ) * (Nat.factorial n : ℚ) / (3 ^ k * Nat.factorial ((n : ℤ) - (3 * k : ℤ)).toNat * Nat.factorial k : ℚ)

end

end A336614.P539020856703560100

/-!
# A336615: Numbers of the form p * m^2, where p is prime and m > 0 is not divisible by p.

The programs for A336615, the canonical program `A336615.P6387772609797160556` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336615 has offset 1).

The definition of A336615 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9899 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A336615.P6387772609797160556

`eq[2, A295878(1+n)]+1`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A336615

/-- `eq[2, A295878(1+n)]+1` -/
def P6387772609797160556.Spec : Prop :=
  ∀ n, (P6387772609797160556.a n : ℤ) = A336615 (n + 1)

theorem P6387772609797160556.correct : P6387772609797160556.Spec := by
  intro n
  simp only [A336615, Nat.add_sub_cancel]

end A336615

/-! ## A336615.P10007378695797283599

`filter[A119251(n+1), A358769(#)]`
-/

namespace A336615.P10007378695797283599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358769 (f1 j).toNat = 1) n)

end

end A336615.P10007378695797283599

namespace A336615

/-- `filter[A119251(n+1), A358769(#)]` -/
def P10007378695797283599.Spec : Prop :=
  ∀ n, P10007378695797283599.a n = A336615 (n + 1)

end A336615

/-! ## A336615.P2781198550967628727

`filter[A119251(n+1), A369253(#)]`
-/

namespace A336615.P2781198550967628727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369253 (f1 j).toNat = 1) n)

end

end A336615.P2781198550967628727

namespace A336615

/-- `filter[A119251(n+1), A369253(#)]` -/
def P2781198550967628727.Spec : Prop :=
  ∀ n, P2781198550967628727.a n = A336615 (n + 1)

end A336615

/-! ## A336615.P2692660164724263969

`∩[A119251(n+1), A182358(n+1)]`
-/

namespace A336615.P2692660164724263969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182358 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336615.P2692660164724263969

namespace A336615

/-- `∩[A119251(n+1), A182358(n+1)]` -/
def P2692660164724263969.Spec : Prop :=
  ∀ n, (P2692660164724263969.a n : ℤ) = A336615 (n + 1)

end A336615

/-! ## A336615.P9372294148160207241

`eq[1, A351573(n+1)]+1`
-/

namespace A336615.P9372294148160207241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351573 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A336615.P9372294148160207241

namespace A336615

/-- `eq[1, A351573(n+1)]+1` -/
def P9372294148160207241.Spec : Prop :=
  ∀ n, (P9372294148160207241.a n : ℤ) = A336615 (n + 1)

end A336615

/-! ## A336615.P4044761087399920993

`filter[A335275(n+1), A358769(#)]`
-/

namespace A336615.P4044761087399920993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335275 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358769 (f1 j).toNat = 1) n)

end

end A336615.P4044761087399920993

namespace A336615

/-- `filter[A335275(n+1), A358769(#)]` -/
def P4044761087399920993.Spec : Prop :=
  ∀ n, P4044761087399920993.a n = A336615 (n + 1)

end A336615

/-! ## A336615.P12442108666622884769

`∩[A119251(n+1), A335275(n+1)]`
-/

namespace A336615.P12442108666622884769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335275 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336615.P12442108666622884769

namespace A336615

/-- `∩[A119251(n+1), A335275(n+1)]` -/
def P12442108666622884769.Spec : Prop :=
  ∀ n, (P12442108666622884769.a n : ℤ) = A336615 (n + 1)

end A336615

/-! ## A336615.P16285005332804862231

`∩[A229125(n+1), A335275(n+1)]`
-/

namespace A336615.P16285005332804862231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229125 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335275 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336615.P16285005332804862231

namespace A336615

/-- `∩[A229125(n+1), A335275(n+1)]` -/
def P16285005332804862231.Spec : Prop :=
  ∀ n, (P16285005332804862231.a n : ℤ) = A336615 (n + 1)

end A336615

/-! ## A336615.P1941627045930906669

`filter[A337052(n+1), A358769(#)]`
-/

namespace A336615.P1941627045930906669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337052 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358769 (f1 j).toNat = 1) n)

end

end A336615.P1941627045930906669

namespace A336615

/-- `filter[A337052(n+1), A358769(#)]` -/
def P1941627045930906669.Spec : Prop :=
  ∀ n, P1941627045930906669.a n = A336615 (n + 1)

end A336615

/-! ## A336615.P5833149578562720750

`∩[A229125(n+1), A337052(n+1)]`
-/

namespace A336615.P5833149578562720750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229125 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337052 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336615.P5833149578562720750

namespace A336615

/-- `∩[A229125(n+1), A337052(n+1)]` -/
def P5833149578562720750.Spec : Prop :=
  ∀ n, (P5833149578562720750.a n : ℤ) = A336615 (n + 1)

end A336615

/-! ## A336615.P9076858778190768483

`filter[A052485(n+1), A358769(#)]`
-/

namespace A336615.P9076858778190768483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358769 (f1 j).toNat = 1) n)

end

end A336615.P9076858778190768483

namespace A336615

/-- `filter[A052485(n+1), A358769(#)]` -/
def P9076858778190768483.Spec : Prop :=
  ∀ n, P9076858778190768483.a n = A336615 (n + 1)

end A336615

/-! ## A336615.P5303328051385525662

`filter[A052485(n+1), A369253(#)]`
-/

namespace A336615.P5303328051385525662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369253 (f1 j).toNat = 1) n)

end

end A336615.P5303328051385525662

namespace A336615

/-- `filter[A052485(n+1), A369253(#)]` -/
def P5303328051385525662.Spec : Prop :=
  ∀ n, P5303328051385525662.a n = A336615 (n + 1)

end A336615

/-! ## A336615.P3892496154539955398

`∩[A052485(n+1), A182358(n+1)]`
-/

namespace A336615.P3892496154539955398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182358 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336615.P3892496154539955398

namespace A336615

/-- `∩[A052485(n+1), A182358(n+1)]` -/
def P3892496154539955398.Spec : Prop :=
  ∀ n, (P3892496154539955398.a n : ℤ) = A336615 (n + 1)

end A336615

/-! ## A336615.P7299271792415837373

`∩[A052485(n+1), A229125(n+1)]`
-/

namespace A336615.P7299271792415837373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229125 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336615.P7299271792415837373

namespace A336615

/-- `∩[A052485(n+1), A229125(n+1)]` -/
def P7299271792415837373.Spec : Prop :=
  ∀ n, (P7299271792415837373.a n : ℤ) = A336615 (n + 1)

end A336615

/-! ## A336615.P17197490037670860863

`∩[A052485(n+1), A265640(n+1)]`
-/

namespace A336615.P17197490037670860863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336615.P17197490037670860863

namespace A336615

/-- `∩[A052485(n+1), A265640(n+1)]` -/
def P17197490037670860863.Spec : Prop :=
  ∀ n, (P17197490037670860863.a n : ℤ) = A336615 (n + 1)

end A336615

/-! ## A336615.P12626874971813548375

`eq[1, A350387(1+n)]+1`
-/

namespace A336615.P12626874971813548375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350387 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A336615.P12626874971813548375

namespace A336615

/-- `eq[1, A350387(1+n)]+1` -/
def P12626874971813548375.Spec : Prop :=
  ∀ n, (P12626874971813548375.a n : ℤ) = A336615 (n + 1)

end A336615

/-! ## A336615.P14507117781388961473

`eq[2, A363825(n+1)]+1`
-/

namespace A336615.P14507117781388961473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363825 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A336615.P14507117781388961473

namespace A336615

/-- `eq[2, A363825(n+1)]+1` -/
def P14507117781388961473.Spec : Prop :=
  ∀ n, (P14507117781388961473.a n : ℤ) = A336615 (n + 1)

end A336615

/-! ## A336615.P17300977382031226362

`eq[2, A365402(n+1)]+1`
-/

namespace A336615.P17300977382031226362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365402 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A336615.P17300977382031226362

namespace A336615

/-- `eq[2, A365402(n+1)]+1` -/
def P17300977382031226362.Spec : Prop :=
  ∀ n, (P17300977382031226362.a n : ℤ) = A336615 (n + 1)

end A336615

/-! ## A336615.P10529810129930832244

`eq[2, A368470(n+1)]+1`
-/

namespace A336615.P10529810129930832244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368470 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A336615.P10529810129930832244

namespace A336615

/-- `eq[2, A368470(n+1)]+1` -/
def P10529810129930832244.Spec : Prop :=
  ∀ n, (P10529810129930832244.a n : ℤ) = A336615 (n + 1)

end A336615

/-! ## A336615.P16250311638670610810

`eq[2, A295878(A028310(n))]`
-/

namespace A336615.P16250311638670610810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295878 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A336615.P16250311638670610810

namespace A336615

/-- `eq[2, A295878(A028310(n))]` -/
def P16250311638670610810.Spec : Prop :=
  ∀ n, (P16250311638670610810.a n : ℤ) = A336615 (n + 1)

end A336615

/-!
# A336616: Maximum divisor of n! with distinct prime multiplicities.

The programs for A336616, there is no canonical definition to state claims against.
-/

/-! ## A336616.P11387050159707773973

`A327498(n!)`
-/

namespace A336616.P11387050159707773973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327498 (Nat.factorial n)

end

end A336616.P11387050159707773973

/-! ## A336616.P7473899913755974124

`∏{d}[floor(2^(n-1)), A000005(#)]/A336617(n)`
-/

namespace A336616.P7473899913755974124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ d ∈ Nat.divisors (f1 n).natAbs, A000005 d : ℤ) : ℚ) / (A336617 n : ℚ)

end

end A336616.P7473899913755974124

/-! ## A336616.P11722177815802180833

`A083872(A027423(n))/A336617(n)`
-/

namespace A336616.P11722177815802180833
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083872 (A027423 n).toNat : ℚ) / (A336617 n : ℚ)

end

end A336616.P11722177815802180833

/-! ## A336616.P11187174844113288661

`A006530(A003418(n))*A182922(n)`
-/

namespace A336616.P11187174844113288661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A003418 n).toNat * A182922 n

end

end A336616.P11187174844113288661

/-! ## A336616.P14593579068435088377

`A182922(n)*A319626(A034386(n))`
-/

namespace A336616.P14593579068435088377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182922 n * A319626 (A034386 n).toNat

end

end A336616.P14593579068435088377

/-!
# A336617: a(n) = n!/d where d = A336616(n) is the maximum divisor of n! with distinct prime multiplicities.

The programs for A336617, there is no canonical definition to state claims against.
-/

/-! ## A336617.P17497166823719806467

`A104150(A077342(n+1))/A336616(n)`
-/

namespace A336617.P17497166823719806467
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104150 (A077342 (n + 1)).toNat : ℚ) / (A336616 n : ℚ)

end

end A336617.P17497166823719806467

/-! ## A336617.P18352259321481213910

`∏{d}[floor(2^(n-1)), A000005(#)]/A336616(n)`
-/

namespace A336617.P18352259321481213910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ d ∈ Nat.divisors (f1 n).natAbs, A000005 d : ℤ) : ℚ) / (A336616 n : ℚ)

end

end A336617.P18352259321481213910

/-!
# A336618: Maximum divisor of n! with equal prime multiplicities.

The programs for A336618, there is no canonical definition to state claims against.
-/

/-! ## A336618.P3617158165494569936

`A327526(n!)`
-/

namespace A336618.P3617158165494569936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327526 (Nat.factorial n)

end

end A336618.P3617158165494569936

/-! ## A336618.P2665327666910295552

`n!/A336619(n)`
-/

namespace A336618.P2665327666910295552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (A336619 n : ℚ)

end

end A336618.P2665327666910295552

/-! ## A336618.P8475260786703859846

`A000142(n)/A336619(n)`
-/

namespace A336618.P8475260786703859846
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 n : ℚ) / (A336619 n : ℚ)

end

end A336618.P8475260786703859846

/-! ## A336618.P5451328961238646459

`Δ[A003422(n)]/A336619(n)`
-/

namespace A336618.P5451328961238646459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A336619 n : ℚ)

end

end A336618.P5451328961238646459

/-! ## A336618.P7200268135424462878

`A227550(A000217(n))/A336619(n)`
-/

namespace A336618.P7200268135424462878
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A227550 (A000217 n).toNat : ℚ) / (A336619 n : ℚ)

end

end A336618.P7200268135424462878

/-!
# A336619: a(n) = n!/d where d is the maximum divisor of n! with equal prime exponents.

The programs for A336619, there is no canonical definition to state claims against.
-/

/-! ## A336619.P12870962933877463096

`n!/A336618(n)`
-/

namespace A336619.P12870962933877463096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (A336618 n : ℚ)

end

end A336619.P12870962933877463096

/-! ## A336619.P2388414839389838914

`A000142(n)/A336618(n)`
-/

namespace A336619.P2388414839389838914
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 n : ℚ) / (A336618 n : ℚ)

end

end A336619.P2388414839389838914

/-! ## A336619.P17442534019180761544

`Δ[A003422(n)]/A336618(n)`
-/

namespace A336619.P17442534019180761544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A336618 n : ℚ)

end

end A336619.P17442534019180761544

/-! ## A336619.P13221469360214025856

`A227550(A000217(n))/A336618(n)`
-/

namespace A336619.P13221469360214025856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A227550 (A000217 n).toNat : ℚ) / (A336618 n : ℚ)

end

end A336619.P13221469360214025856

/-! ## A336619.P5487565347263832409

`A083872(A027423(n))/A336618(n)`
-/

namespace A336619.P5487565347263832409
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083872 (A027423 n).toNat : ℚ) / (A336618 n : ℚ)

end

end A336619.P5487565347263832409

/-!
# A336620: Numbers that are not a product of elements of A304711.

The programs for A336620, there is no canonical definition to state claims against.
-/

/-! ## A336620.P9421776046255716973

`lt[A327512(n+1), ∏{p}[2*(n+1), #]/2]+1`
-/

namespace A336620.P9421776046255716973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327512 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n + 1

end

end A336620.P9421776046255716973

/-! ## A336620.P10073426259637149324

`comp[∪[A304711(1+n), A008359(n)]-1]+1`
-/

namespace A336620.P10073426259637149324
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304711 (1 + n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008359 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A336620.P10073426259637149324

/-! ## A336620.P13467412687461879714

`comp[A336735(n+1)-1]+1`
-/

namespace A336620.P13467412687461879714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336735 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A336620.P13467412687461879714

/-! ## A336620.P7163814710873301819

`eq[char[A336735(n+1)], A151933(n)]`
-/

namespace A336620.P7163814710873301819
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336735 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A336620.P7163814710873301819

/-! ## A336620.P268101590907121313

`lt[A305079(n+1), A304464(n+1)]+1`
-/

namespace A336620.P268101590907121313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305079 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304464 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A336620.P268101590907121313

/-!
# A336623: First member of the Diophantine pair (m, k) that satisfies 8*(m^2 + m) = k^2 + k; a(n) = m.

The programs for A336623, the canonical program `A336623.P10701759574936609316` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336623 has offset 0).

The definition of A336623 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336623.P747305194749544959

`ogf((5x+6x^2+5x^3)/(1-x-34x^2+34x^3+x^4-x^5))`
-/

namespace A336623.P747305194749544959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, 6, 5] [1, -1, -34, 34, 1, -1] n

end

end A336623.P747305194749544959

namespace A336623

/-- `ogf((5x+6x^2+5x^3)/(1-x-34x^2+34x^3+x^4-x^5))` -/
def P747305194749544959.Spec : Prop :=
  ∀ n, P747305194749544959.a n = A336623 n

/-- Found by the tactic `generating_function`. -/
theorem P747305194749544959.correct : P747305194749544959.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A336623, Nat.add_sub_cancel, A336623.P747305194749544959.a, A336623.P10701759574936609316.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A336623

/-! ## A336623.P10701759574936609316

`34*a(n-2)-a(n-4)+16` with `a(0)=0, a(1)=5, a(2)=11, a(3)=186`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A336623

/-- `34*a(n-2)-a(n-4)+16` -/
def P10701759574936609316.Spec : Prop :=
  ∀ n, P10701759574936609316.a n = A336623 n

theorem P10701759574936609316.correct : P10701759574936609316.Spec := by
  intro n
  simp only [A336623]

end A336623

/-! ## A336623.P626026208549151522

`∑[A001109(n)*A010686(n)]`
-/

namespace A336623.P626026208549151522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001109 n * A010686 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A336623.P626026208549151522

namespace A336623

/-- `∑[A001109(n)*A010686(n)]` -/
def P626026208549151522.Spec : Prop :=
  ∀ n, P626026208549151522.a n = A336623 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P626026208549151522.correct : P626026208549151522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336623] [A336623.P626026208549151522.f1, A336623.P626026208549151522.a, A336623.P10701759574936609316.a] [A001109, A001109.P14455961844001046772.a, A010686, A010686.P2703131676559570526.a]

end A336623

/-! ## A336623.P8447139750432659374

`floor(A006452(A338062(n+1))/2)`
-/

namespace A336623.P8447139750432659374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006452 (A338062 (n + 1)).toNat : ℚ) / 2⌋

end

end A336623.P8447139750432659374

namespace A336623

/-- `floor(A006452(A338062(n+1))/2)` -/
def P8447139750432659374.Spec : Prop :=
  ∀ n, P8447139750432659374.a n = A336623 n

end A336623

/-! ## A336623.P6834774270422509674

`A001109(A110654(n))*A077446(n+1)`
-/

namespace A336623.P6834774270422509674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001109 (A110654 n).toNat * A077446 (n + 1)

end

end A336623.P6834774270422509674

namespace A336623

/-- `A001109(A110654(n))*A077446(n+1)` -/
def P6834774270422509674.Spec : Prop :=
  ∀ n, P6834774270422509674.a n = A336623 n

end A336623

/-! ## A336623.P12677505929953703171

`(A006451(n)-A216134(n))*A077446(n+1)`
-/

namespace A336623.P12677505929953703171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006451 n - A216134 n) * A077446 (n + 1)

end

end A336623.P12677505929953703171

namespace A336623

/-- `(A006451(n)-A216134(n))*A077446(n+1)` -/
def P12677505929953703171.Spec : Prop :=
  ∀ n, P12677505929953703171.a n = A336623 n

end A336623

/-! ## A336623.P9164475505452658816

`(A276599(n+1)-A077442(n))*A077446(n+1)`
-/

namespace A336623.P9164475505452658816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A276599 (n + 1) - A077442 n) * A077446 (n + 1)

end

end A336623.P9164475505452658816

namespace A336623

/-- `(A276599(n+1)-A077442(n))*A077446(n+1)` -/
def P9164475505452658816.Spec : Prop :=
  ∀ n, P9164475505452658816.a n = A336623 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9164475505452658816.correct : P9164475505452658816.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336623] [A336623.P9164475505452658816.a, A336623.P10701759574936609316.a] [A077442, A077442.P5365725196135431376.a, A077446, A077446.P13420193364077376453.a, A276599, A276599.P10298511495582318171.a]

end A336623

/-! ## A336623.P15793285383515094104

`(A276601(n+1)-A077446(n+1))*A077446(n+1)`
-/

namespace A336623.P15793285383515094104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A276601 (n + 1) - A077446 (n + 1)) * A077446 (n + 1)

end

end A336623.P15793285383515094104

namespace A336623

/-- `(A276601(n+1)-A077446(n+1))*A077446(n+1)` -/
def P15793285383515094104.Spec : Prop :=
  ∀ n, P15793285383515094104.a n = A336623 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15793285383515094104.correct : P15793285383515094104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336623] [A336623.P15793285383515094104.a, A336623.P10701759574936609316.a] [A077446, A077446.P13420193364077376453.a, A276601, A276601.P10375617308700922939.a]

end A336623

/-!
# A336624: Triangular numbers that are one-eighth of other triangular numbers; T(t) such that 8*T(t)=T(u) for some u where T(k) is the k-th triangular number.

The programs for A336624, there is no canonical definition to state claims against.
-/

/-! ## A336624.P2723839489741271295

`C(A336623(n)+1, 2)`
-/

namespace A336624.P2723839489741271295
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A336623 n + 1).toNat 2

end

end A336624.P2723839489741271295

/-! ## A336624.P17978847905626516436

`A336626(1+n)/8`
-/

namespace A336624.P17978847905626516436
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A336626 (1 + n) : ℚ) / 8

end

end A336624.P17978847905626516436

/-! ## A336624.P16004920939021007744

`A006454(comp[or(2, n)-1])/8`
-/

namespace A336624.P16004920939021007744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 n : ℤ) - 1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006454 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) : ℚ) / 8

end

end A336624.P16004920939021007744

/-! ## A336624.P5664844131118159612

`A006454(A014601(n))/8`
-/

namespace A336624.P5664844131118159612
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006454 (A014601 n).toNat : ℚ) / 8

end

end A336624.P5664844131118159612

/-! ## A336624.P10127690905153245816

`A217278(A047522(n+1))/8`
-/

namespace A336624.P10127690905153245816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A217278 (A047522 (n + 1)).toNat : ℚ) / 8

end

end A336624.P10127690905153245816

/-!
# A336625: Indices of triangular numbers that are eight times other triangular numbers.

The programs for A336625, the canonical program `A336625.P18368351927948254718` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336625 has offset 1).

The definition of A336625 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336625.P408148023891196874

`ogf((15x+17x^2-15x^3-x^4)/(1-x-34x^2+34x^3+x^4-x^5))`
-/

namespace A336625.P408148023891196874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 15, 17, -15, -1] [1, -1, -34, 34, 1, -1] n

end

end A336625.P408148023891196874

namespace A336625

/-- `ogf((15x+17x^2-15x^3-x^4)/(1-x-34x^2+34x^3+x^4-x^5))` -/
def P408148023891196874.Spec : Prop :=
  ∀ n, P408148023891196874.a n = A336625 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P408148023891196874.correct : P408148023891196874.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A336625, Nat.add_sub_cancel, A336625.P408148023891196874.a, A336625.P18368351927948254718.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A336625

/-! ## A336625.P18368351927948254718

`34*a(n-2)-a(n-4)+16` with `a(0)=0, a(1)=15, a(2)=32, a(3)=527`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A336625

/-- `34*a(n-2)-a(n-4)+16` -/
def P18368351927948254718.Spec : Prop :=
  ∀ n, P18368351927948254718.a n = A336625 (n + 1)

theorem P18368351927948254718.correct : P18368351927948254718.Spec := by
  intro n
  simp only [A336625, Nat.add_sub_cancel]

end A336625

/-! ## A336625.P7775267995332241048

`A006451(comp[or(2, n)-1])`
-/

namespace A336625.P7775267995332241048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006451 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A336625.P7775267995332241048

namespace A336625

/-- `A006451(comp[or(2, n)-1])` -/
def P7775267995332241048.Spec : Prop :=
  ∀ n, P7775267995332241048.a n = A336625 (n + 1)

end A336625

/-!
# A336626: Triangular numbers that are eight times another triangular number.

The programs for A336626, there is no canonical definition to state claims against.
-/

/-! ## A336626.P5935468543426003915

`8*A336624(n)`
-/

namespace A336626.P5935468543426003915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A336624 n

end

end A336626.P5935468543426003915

/-! ## A336626.P847139565384221118

`C(1+A336625(n+1), 2)`
-/

namespace A336626.P847139565384221118
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + A336625 (n + 1)).toNat 2

end

end A336626.P847139565384221118

/-! ## A336626.P1275964138063464402

`8*C(A336623(n)+1, 2)`
-/

namespace A336626.P1275964138063464402
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * Nat.choose (A336623 n + 1).toNat 2

end

end A336626.P1275964138063464402

/-! ## A336626.P274590539410957791

`A006454(A014601(n))`
-/

namespace A336626.P274590539410957791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006454 (A014601 n).toNat

end

end A336626.P274590539410957791

/-! ## A336626.P11709134592069009998

`A217278(A047522(n+1))`
-/

namespace A336626.P11709134592069009998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217278 (A047522 (n + 1)).toNat

end

end A336626.P11709134592069009998

/-! ## A336626.P919651349501797546

`A006452(A338062(n+1))²-1`
-/

namespace A336626.P919651349501797546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006452 (A338062 (n + 1)).toNat ^ 2 - 1

end

end A336626.P919651349501797546

/-!
# A336627: Coordination sequence for the Manhattan lattice.

The programs for A336627, the canonical program `A336627.P4206441055155205716` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336627 has offset 0).

The definition of A336627 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336627.P4206441055155205716

`ogf((1+x^2+2x^3-x^4+2x^5-x^6)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A336627

/-- `ogf((1+x^2+2x^3-x^4+2x^5-x^6)/(1-2x+x^2))` -/
def P4206441055155205716.Spec : Prop :=
  ∀ n, P4206441055155205716.a n = A336627 n

theorem P4206441055155205716.correct : P4206441055155205716.Spec := by
  intro n
  simp only [A336627]

end A336627

/-!
# A336628: Numbers k that have 3 divisors d1, d2, d3 such that d1 < d2 < d3 < 2*d1 and are pairwise coprime and d1*d2*d3 = k.

The programs for A336628, there is no canonical definition to state claims against.
-/

/-! ## A336628.P3706969261032068640

`A336442(A277599(n+1)%A019061(2*n+5))`
-/

namespace A336628.P3706969261032068640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336442 (Int.tmod (A277599 (n + 1)) (A019061 (2 * n + 5))).toNat

end

end A336628.P3706969261032068640

/-!
# A336630: a(n) = 2*F(2*n+1) + 4*F(n+1)*F(n-1) for n > 0, with a(0) = 0 and F(n) = A000045(n).

The programs for A336630, the canonical program `A336630.P2578296160054186430` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336630 has offset 0).

The definition of A336630 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336630.P2578296160054186430

`ogf((4x+10x^2-6x^3)/(1-2x-2x^2+x^3))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A336630

/-- `ogf((4x+10x^2-6x^3)/(1-2x-2x^2+x^3))` -/
def P2578296160054186430.Spec : Prop :=
  ∀ n, P2578296160054186430.a n = A336630 n

theorem P2578296160054186430.correct : P2578296160054186430.Spec := by
  intro n
  simp only [A336630]

end A336630

/-!
# A336631: a(n) = 1 + Max_{0<=i<=j<=k; i+j+k=n-1} a(i)*a(j)*a(k) for n>0, with a(0) = 1.

The programs for A336631, there is no canonical definition to state claims against.
-/

/-! ## A336631.P16892408640598237830

`A347406(A104722(n))`
-/

namespace A336631.P16892408640598237830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347406 (A104722 n).toNat

end

end A336631.P16892408640598237830

/-! ## A336631.P6386445031160309430

`A112995(A096184(n+1)+1)`
-/

namespace A336631.P6386445031160309430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112995 (A096184 (n + 1) + 1).toNat

end

end A336631.P6386445031160309430

/-! ## A336631.P1185088069598696864

`eq[A055944(n), A344208(n+1)]`
-/

namespace A336631.P1185088069598696864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055944 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344208 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A336631.P1185088069598696864

/-! ## A336631.P577398517236039962

`A180160(A291487(n))+A000045(n+2)`
-/

namespace A336631.P577398517236039962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180160 (A291487 n).toNat + A000045 (n + 2)

end

end A336631.P577398517236039962

/-! ## A336631.P4815043258200073130

`A060775(A000045(2*(n+2)))-A382424(n+1)`
-/

namespace A336631.P4815043258200073130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060775 (A000045 (2 * (n + 2))).toNat - A382424 (n + 1)

end

end A336631.P4815043258200073130

/-!
# A336632: Number of prime parts, counted without multiplicity, in all compositions of n.

The programs for A336632, there is no canonical definition to state claims against.
-/

/-! ## A336632.P17573751978078350753

`A340763(A173380(n)-n²)`
-/

namespace A336632.P17573751978078350753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340763 (A173380 n - (n ^ 2 : ℤ)).toNat

end

end A336632.P17573751978078350753

/-! ## A336632.P9915916590996740131

`round(log(A175773(A175773(3*n+4))))`
-/

namespace A336632.P9915916590996740131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (A175773 (A175773 (3 * n + 4)).toNat : ℝ))

end

end A336632.P9915916590996740131

/-! ## A336632.P10316408132638733615

`A257639(A150580(n))-A008621(n)`
-/

namespace A336632.P10316408132638733615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257639 (A150580 n).toNat - A008621 n

end

end A336632.P10316408132638733615

/-! ## A336632.P1534896420892249453

`A172471(A326244(n))-A001383(A005041(n))`
-/

namespace A336632.P1534896420892249453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A326244 n).toNat - A001383 (A005041 n).toNat

end

end A336632.P1534896420892249453

/-!
# A336634: Sum_{n>=0} a(n) * x^n / (n!)^2 = exp(-x) * BesselI(0,2*sqrt(x))^2.

The programs for A336634, the canonical program `A336634.P14887095956973503721` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336634 has offset 0).

The definition of A336634 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336634.P14887095956973503721

`∑{#}[n, (-1)^(n-#)*C(n, #)²*C(2*#, #)*(n-#)!]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A336634

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)²*C(2*#, #)*(n-#)!]` -/
def P14887095956973503721.Spec : Prop :=
  ∀ n, P14887095956973503721.a n = (A336634 n : ℚ)

end A336634

/-!
# A336635: Sum_{n>=0} a(n) * x^n / (n!)^2 = exp(BesselI(0,2*sqrt(x))^2 - 1).

The programs for A336635, there is no canonical definition to state claims against.
-/

/-! ## A336635.P12966940092850269414

`A071542(record[∑[A009074(n)]])`
-/

namespace A336635.P12966940092850269414
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009074 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071542 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A336635.P12966940092850269414

/-!
# A336636: Sum_{n>=0} a(n) * x^n / (n!)^2 = exp(BesselI(0,2*sqrt(x))^3 - 1).

The programs for A336636, there is no canonical definition to state claims against.
-/

/-! ## A336636.P4826008912252467227

`A164336(A006290(n+4))+A137359(3*n)`
-/

namespace A336636.P4826008912252467227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164336 (A006290 (n + 4)).toNat + A137359 (3 * n)

end

end A336636.P4826008912252467227

/-!
# A336638: Sum_{n>=0} a(n) * x^n / (n!)^2 = 1 / BesselJ(0,2*sqrt(x))^3.

The programs for A336638, there is no canonical definition to state claims against.
-/

/-! ## A336638.P17886390753497323171

`A340986(∑[n+3]+n+3)`
-/

namespace A336638.P17886390753497323171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340986 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A336638.P17886390753497323171

/-! ## A336638.P16607985175131399834

`record[A340986(abs(A046691(n)))]`
-/

namespace A336638.P16607985175131399834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340986 |A046691 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336638.P16607985175131399834

/-! ## A336638.P204755952113291029

`record[A340986(n*A243148(n))]`
-/

namespace A336638.P204755952113291029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340986 ((n : ℤ) * A243148 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336638.P204755952113291029

/-! ## A336638.P8773044321857960388

`record[A340986(lcm(n, A243148(n)))]`
-/

namespace A336638.P8773044321857960388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340986 (Int.lcm (n : ℤ) (A243148 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336638.P8773044321857960388

/-!
# A336639: Sum_{n>=0} a(n) * x^n / (n!)^2 = 1 / BesselJ(0,2*sqrt(x))^4.

The programs for A336639, there is no canonical definition to state claims against.
-/

/-! ## A336639.P2490670380775356608

`record[A340986(A052905(n))]`
-/

namespace A336639.P2490670380775356608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340986 (A052905 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336639.P2490670380775356608

/-! ## A336639.P12601152308077299929

`A340986(A052905(n+2))`
-/

namespace A336639.P12601152308077299929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340986 (A052905 (n + 2)).toNat

end

end A336639.P12601152308077299929

/-!
# A336640: a(n) is the minimal value of Sum x_i when Sum binomial(x_i, 2) = n.

The programs for A336640, there is no canonical definition to state claims against.
-/

/-! ## A336640.P3861286748618357305

`A056239(A359681(n)%A229241(n+1))`
-/

namespace A336640.P3861286748618357305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (Int.tmod (A359681 n) (A229241 (n + 1))).toNat

end

end A336640.P3861286748618357305

/-! ## A336640.P8510950685077419807

`A056239(A359681(n))%A229862(n+1)`
-/

namespace A336640.P8510950685077419807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056239 (A359681 n).toNat) (A229862 (n + 1))

end

end A336640.P8510950685077419807

/-! ## A336640.P7436303526041948705

`A056239(A359681(n)%A117458(n+1))`
-/

namespace A336640.P7436303526041948705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (Int.tmod (A359681 n) (A117458 (n + 1))).toNat

end

end A336640.P7436303526041948705

/-! ## A336640.P10023235623321284079

`A196050(A359681(n))%A274770(n+1)`
-/

namespace A336640.P10023235623321284079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A196050 (A359681 n).toNat) (A274770 (n + 1))

end

end A336640.P10023235623321284079

/-! ## A336640.P7228962456308267800

`A137813(A359681(n))`
-/

namespace A336640.P7228962456308267800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137813 (A359681 n).toNat

end

end A336640.P7228962456308267800

/-!
# A336642: One less than the largest square dividing n: a(n) = A008833(n)-1.

The programs for A336642, the canonical program `A336642.P17825345798901579858` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336642 has offset 1).

The definition of A336642 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A008833(n+1)-1` (program `A336642.P17825345798901579858`, by `A336642.P17825345798901579858.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A336642.P17825345798901579858

`A008833(n+1)-1`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A336642

/-- `A008833(n+1)-1` -/
def P17825345798901579858.Spec : Prop :=
  ∀ n, P17825345798901579858.a n = A336642 (n + 1)

theorem P17825345798901579858.correct : P17825345798901579858.Spec := by
  intro n
  simp only [A336642, Nat.add_sub_cancel]

end A336642

/-! ## A336642.P9732092507729193024

`(n+1)/A007913(n+1)-1`
-/

namespace A336642.P9732092507729193024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A007913 (n + 1) : ℚ) - 1

end

end A336642.P9732092507729193024

namespace A336642

/-- `(n+1)/A007913(n+1)-1` -/
def P9732092507729193024.Spec : Prop :=
  ∀ n, P9732092507729193024.a n = (A336642 (n + 1) : ℚ)

end A336642

/-! ## A336642.P12021848050065145021

`∏{p}[n+1, #^val(n+1, #²)]²-1`
-/

namespace A336642.P12021848050065145021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2 : ℕ) : ℤ) - 1

end

end A336642.P12021848050065145021

namespace A336642

/-- `∏{p}[n+1, #^val(n+1, #²)]²-1` -/
def P12021848050065145021.Spec : Prop :=
  ∀ n, P12021848050065145021.a n = A336642 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12021848050065145021.correct : P12021848050065145021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336642] [A336642.P12021848050065145021.f1, A336642.P12021848050065145021.a, A336642.P17825345798901579858.a] [A008833, A008833.P11016767941717339701.f1, A008833.P11016767941717339701.a]

end A336642

/-! ## A336642.P12686181076893302499

`n%∏{p}[n+1, #^val(n+1, #²)]²`
-/

namespace A336642.P12686181076893302499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % (∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2

end

end A336642.P12686181076893302499

namespace A336642

/-- `n%∏{p}[n+1, #^val(n+1, #²)]²` -/
def P12686181076893302499.Spec : Prop :=
  ∀ n, (P12686181076893302499.a n : ℤ) = A336642 (n + 1)

end A336642

/-! ## A336642.P14165808480755350640

`row(C(∏{p}[n+1, #^val(n+1, #²)]², 2))`
-/

namespace A336642.P14165808480755350640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2) 2)

end

end A336642.P14165808480755350640

namespace A336642

/-- `row(C(∏{p}[n+1, #^val(n+1, #²)]², 2))` -/
def P14165808480755350640.Spec : Prop :=
  ∀ n, (P14165808480755350640.a n : ℤ) = A336642 (n + 1)

end A336642

/-! ## A336642.P9589393531380809702

`n-A326055(n+1)`
-/

namespace A336642.P9589393531380809702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A326055 (n + 1)

end

end A336642.P9589393531380809702

namespace A336642

/-- `n-A326055(n+1)` -/
def P9589393531380809702.Spec : Prop :=
  ∀ n, P9589393531380809702.a n = A336642 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9589393531380809702.correct : P9589393531380809702.Spec := by
  intro n
  simp only [A336642, Nat.add_sub_cancel, A336642.P9589393531380809702.a, A336642.P17825345798901579858.a, A008833, A008833.P11016767941717339701.f1, A008833.P11016767941717339701.a, A326055, A326055.P11347868664017450431.a, A033879, A033879.P5965131822542929609.a, A326054, A326054.P11521875358712095530.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A326053, A326053.P16383788461503311404.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A336642

/-! ## A336642.P7558244378939373646

`n%A358272(n+1)`
-/

namespace A336642.P7558244378939373646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A358272 (n + 1))

end

end A336642.P7558244378939373646

namespace A336642

/-- `n%A358272(n+1)` -/
def P7558244378939373646.Spec : Prop :=
  ∀ n, P7558244378939373646.a n = A336642 (n + 1)

end A336642

/-! ## A336642.P16708118238516747442

`floor(n/Δ[A069891(n)])`
-/

namespace A336642.P16708118238516747442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069891 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (f1 (n + 1) - f1 n : ℚ)⌋

end

end A336642.P16708118238516747442

namespace A336642

/-- `floor(n/Δ[A069891(n)])` -/
def P16708118238516747442.Spec : Prop :=
  ∀ n, P16708118238516747442.a n = A336642 (n + 1)

end A336642

/-! ## A336642.P2441006879791856325

`A000188(n+1)²-1`
-/

namespace A336642.P2441006879791856325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (n + 1) ^ 2 - 1

end

end A336642.P2441006879791856325

namespace A336642

/-- `A000188(n+1)²-1` -/
def P2441006879791856325.Spec : Prop :=
  ∀ n, P2441006879791856325.a n = A336642 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2441006879791856325.correct : P2441006879791856325.Spec := by
  intro n
  simp only [A336642, Nat.add_sub_cancel, A336642.P2441006879791856325.a, A336642.P17825345798901579858.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A008833, A008833.P11016767941717339701.f1, A008833.P11016767941717339701.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A336642

/-! ## A336642.P4797762159039934868

`floor(n/A007913(n+1))`
-/

namespace A336642.P4797762159039934868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (A007913 (n + 1) : ℚ)⌋

end

end A336642.P4797762159039934868

namespace A336642

/-- `floor(n/A007913(n+1))` -/
def P4797762159039934868.Spec : Prop :=
  ∀ n, P4797762159039934868.a n = A336642 (n + 1)

end A336642

/-! ## A336642.P3708833065968524456

`(A057918(n+1)+1)²-1`
-/

namespace A336642.P3708833065968524456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057918 (n + 1) + 1) ^ 2 - 1

end

end A336642.P3708833065968524456

namespace A336642

/-- `(A057918(n+1)+1)²-1` -/
def P3708833065968524456.Spec : Prop :=
  ∀ n, P3708833065968524456.a n = A336642 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3708833065968524456.correct : P3708833065968524456.Spec := by
  intro n
  simp only [A336642, Nat.add_sub_cancel, A336642.P3708833065968524456.a, A336642.P17825345798901579858.a, A008833, A008833.P11016767941717339701.f1, A008833.P11016767941717339701.a, A057918, A057918.P8779601029509101892.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A336642

/-! ## A336642.P18409700963395289049

`A337101(2*(n+1))²-1`
-/

namespace A336642.P18409700963395289049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337101 (2 * (n + 1)) ^ 2 - 1

end

end A336642.P18409700963395289049

namespace A336642

/-- `A337101(2*(n+1))²-1` -/
def P18409700963395289049.Spec : Prop :=
  ∀ n, P18409700963395289049.a n = A336642 (n + 1)

end A336642

/-! ## A336642.P9135777382535520441

`floor(n/(n+1-A326128(n+1)))`
-/

namespace A336642.P9135777382535520441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / ((n + 1 : ℤ) - A326128 (n + 1) : ℚ)⌋

end

end A336642.P9135777382535520441

namespace A336642

/-- `floor(n/(n+1-A326128(n+1)))` -/
def P9135777382535520441.Spec : Prop :=
  ∀ n, P9135777382535520441.a n = A336642 (n + 1)

end A336642

/-! ## A336642.P2827304930357430259

`A005563(A057918(n+1))`
-/

namespace A336642.P2827304930357430259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 (A057918 (n + 1)).toNat

end

end A336642.P2827304930357430259

namespace A336642

/-- `A005563(A057918(n+1))` -/
def P2827304930357430259.Spec : Prop :=
  ∀ n, P2827304930357430259.a n = A336642 (n + 1)

end A336642

/-! ## A336642.P1748701244957381387

`A255131(A008833(n+1))`
-/

namespace A336642.P1748701244957381387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255131 (A008833 (n + 1)).toNat

end

end A336642.P1748701244957381387

namespace A336642

/-- `A255131(A008833(n+1))` -/
def P1748701244957381387.Spec : Prop :=
  ∀ n, P1748701244957381387.a n = A336642 (n + 1)

end A336642

/-! ## A336642.P3696688339726861665

`A326128(A000188(n+1)²)`
-/

namespace A336642.P3696688339726861665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326128 (A000188 (n + 1) ^ 2).toNat

end

end A336642.P3696688339726861665

namespace A336642

/-- `A326128(A000188(n+1)²)` -/
def P3696688339726861665.Spec : Prop :=
  ∀ n, P3696688339726861665.a n = A336642 (n + 1)

end A336642

/-! ## A336642.P2955880122268236614

`A053143(A003557(n+1))-1`
-/

namespace A336642.P2955880122268236614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053143 (A003557 (n + 1)).toNat - 1

end

end A336642.P2955880122268236614

namespace A336642

/-- `A053143(A003557(n+1))-1` -/
def P2955880122268236614.Spec : Prop :=
  ∀ n, P2955880122268236614.a n = A336642 (n + 1)

end A336642

/-! ## A336642.P10769664613941546220

`A162400(A235872(n+1))-1`
-/

namespace A336642.P10769664613941546220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162400 (A235872 (n + 1)).toNat - 1

end

end A336642.P10769664613941546220

namespace A336642

/-- `A162400(A235872(n+1))-1` -/
def P10769664613941546220.Spec : Prop :=
  ∀ n, P10769664613941546220.a n = A336642 (n + 1)

end A336642

/-! ## A336642.P846824309139677959

`A235872(A214682(n+1))-1`
-/

namespace A336642.P846824309139677959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235872 (A214682 (n + 1)).toNat - 1

end

end A336642.P846824309139677959

namespace A336642

/-- `A235872(A214682(n+1))-1` -/
def P846824309139677959.Spec : Prop :=
  ∀ n, P846824309139677959.a n = A336642 (n + 1)

end A336642

/-! ## A336642.P16405622283283402068

`A000578(n)%A008833(n+1)`
-/

namespace A336642.P16405622283283402068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000578 n) (A008833 (n + 1))

end

end A336642.P16405622283283402068

namespace A336642

/-- `A000578(n)%A008833(n+1)` -/
def P16405622283283402068.Spec : Prop :=
  ∀ n, P16405622283283402068.a n = A336642 (n + 1)

end A336642

/-!
# A336643: Squarefree kernel of n divided by the squarefree part of n: a(n) = rad(n) / core(n).

The programs for A336643, the canonical program `A336643.P7928680159681903247` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336643 has offset 1).

The definition of A336643 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336643.P9510015614627968796

`(n+1)/A350390(n+1)`
-/

namespace A336643.P9510015614627968796
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A350390 (n + 1) : ℚ)

end

end A336643.P9510015614627968796

namespace A336643

/-- `(n+1)/A350390(n+1)` -/
def P9510015614627968796.Spec : Prop :=
  ∀ n, P9510015614627968796.a n = (A336643 (n + 1) : ℚ)

end A336643

/-! ## A336643.P14031780254390958644

`A356191(n+1)/(n+1)`
-/

namespace A336643.P14031780254390958644
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A356191 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A336643.P14031780254390958644

namespace A336643

/-- `A356191(n+1)/(n+1)` -/
def P14031780254390958644.Spec : Prop :=
  ∀ n, P14031780254390958644.a n = (A336643 (n + 1) : ℚ)

end A336643

/-! ## A336643.P7928680159681903247

`A007947(n+1)/A007913(n+1)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A336643

/-- `A007947(n+1)/A007913(n+1)` -/
def P7928680159681903247.Spec : Prop :=
  ∀ n, P7928680159681903247.a n = (A336643 (n + 1) : ℚ)

end A336643

/-! ## A336643.P1406365193500731875

`∏{p}[n+1, #^val(n+1, #²)]²*∏{p}[n+1, #]/(n+1)`
-/

namespace A336643.P1406365193500731875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2 * (∏ p ∈ Nat.primeFactors (f2 n), p) : ℕ) : ℚ) / (n + 1 : ℚ)

end

end A336643.P1406365193500731875

namespace A336643

/-- `∏{p}[n+1, #^val(n+1, #²)]²*∏{p}[n+1, #]/(n+1)` -/
def P1406365193500731875.Spec : Prop :=
  ∀ n, P1406365193500731875.a n = (A336643 (n + 1) : ℚ)

end A336643

/-! ## A336643.P1002261350426763466

`∏{p}[n+1, #^val(n+1, #²)]²/floor((n+1)/∏{p}[n+1, #])`
-/

namespace A336643.P1002261350426763466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2 : ℕ) : ℚ) / (⌊(n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)⌋ : ℚ)

end

end A336643.P1002261350426763466

namespace A336643

/-- `∏{p}[n+1, #^val(n+1, #²)]²/floor((n+1)/∏{p}[n+1, #])` -/
def P1002261350426763466.Spec : Prop :=
  ∀ n, P1002261350426763466.a n = (A336643 (n + 1) : ℚ)

end A336643

/-! ## A336643.P692885826097736000

`∏{p}[n+1, #^val(n+1, #²)]²/ceil((n+1)/∏{p}[n+1, #])`
-/

namespace A336643.P692885826097736000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2 : ℕ) : ℚ) / (⌈(n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)⌉ : ℚ)

end

end A336643.P692885826097736000

namespace A336643

/-- `∏{p}[n+1, #^val(n+1, #²)]²/ceil((n+1)/∏{p}[n+1, #])` -/
def P692885826097736000.Spec : Prop :=
  ∀ n, P692885826097736000.a n = (A336643 (n + 1) : ℚ)

end A336643

/-! ## A336643.P18275030964005409392

`∏{p}[n+1, #^val(n+1, #²)]²/round((n+1)/∏{p}[n+1, #])`
-/

namespace A336643.P18275030964005409392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2 : ℕ) : ℚ) / (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)) : ℚ)

end

end A336643.P18275030964005409392

namespace A336643

/-- `∏{p}[n+1, #^val(n+1, #²)]²/round((n+1)/∏{p}[n+1, #])` -/
def P18275030964005409392.Spec : Prop :=
  ∀ n, P18275030964005409392.a n = (A336643 (n + 1) : ℚ)

end A336643

/-! ## A336643.P10399913225630400434

`∏{p}[A071974(n+1), #]`
-/

namespace A336643.P10399913225630400434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071974 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A336643.P10399913225630400434

namespace A336643

/-- `∏{p}[A071974(n+1), #]` -/
def P10399913225630400434.Spec : Prop :=
  ∀ n, (P10399913225630400434.a n : ℤ) = A336643 (n + 1)

end A336643

/-! ## A336643.P9059869700287838824

`∏{p}[A331738(n+1), #]`
-/

namespace A336643.P9059869700287838824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331738 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A336643.P9059869700287838824

namespace A336643

/-- `∏{p}[A331738(n+1), #]` -/
def P9059869700287838824.Spec : Prop :=
  ∀ n, (P9059869700287838824.a n : ℤ) = A336643 (n + 1)

end A336643

/-! ## A336643.P5726659944226183129

`∏{p}[A350388(n+1), #]`
-/

namespace A336643.P5726659944226183129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350388 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A336643.P5726659944226183129

namespace A336643

/-- `∏{p}[A350388(n+1), #]` -/
def P5726659944226183129.Spec : Prop :=
  ∀ n, (P5726659944226183129.a n : ℤ) = A336643 (n + 1)

end A336643

/-! ## A336643.P15598694895402363769

`A007913((n+1)/∏{p}[n+1, #])`
-/

namespace A336643.P15598694895402363769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat

end

end A336643.P15598694895402363769

namespace A336643

/-- `A007913((n+1)/∏{p}[n+1, #])` -/
def P15598694895402363769.Spec : Prop :=
  ∀ n, P15598694895402363769.a n = A336643 (n + 1)

end A336643

/-! ## A336643.P4301590000358765218

`(n+1)/gcd(n+1, A011262(n+1))`
-/

namespace A336643.P4301590000358765218
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (A011262 (n + 1)) : ℚ)

end

end A336643.P4301590000358765218

namespace A336643

/-- `(n+1)/gcd(n+1, A011262(n+1))` -/
def P4301590000358765218.Spec : Prop :=
  ∀ n, P4301590000358765218.a n = (A336643 (n + 1) : ℚ)

end A336643

/-! ## A336643.P16185078759835631020

`(n+1)/∏{p}[n+1, #]-A326128((n+1)/∏{p}[n+1, #])`
-/

namespace A336643.P16185078759835631020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) - (A326128 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ))).toNat : ℚ)

end

end A336643.P16185078759835631020

namespace A336643

/-- `(n+1)/∏{p}[n+1, #]-A326128((n+1)/∏{p}[n+1, #])` -/
def P16185078759835631020.Spec : Prop :=
  ∀ n, P16185078759835631020.a n = (A336643 (n + 1) : ℚ)

end A336643

/-! ## A336643.P8689519506289896060

`A000188(A066990(n+1))`
-/

namespace A336643.P8689519506289896060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (A066990 (n + 1)).toNat

end

end A336643.P8689519506289896060

namespace A336643

/-- `A000188(A066990(n+1))` -/
def P8689519506289896060.Spec : Prop :=
  ∀ n, P8689519506289896060.a n = A336643 (n + 1)

end A336643

/-! ## A336643.P10916655588445730807

`A007947(A071974(n+1))`
-/

namespace A336643.P10916655588445730807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A071974 (n + 1)).toNat

end

end A336643.P10916655588445730807

namespace A336643

/-- `A007947(A071974(n+1))` -/
def P10916655588445730807.Spec : Prop :=
  ∀ n, P10916655588445730807.a n = A336643 (n + 1)

end A336643

/-! ## A336643.P8022869023468972698

`A080883(A336644(n+1))`
-/

namespace A336643.P8022869023468972698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080883 (A336644 (n + 1)).toNat

end

end A336643.P8022869023468972698

namespace A336643

/-- `A080883(A336644(n+1))` -/
def P8022869023468972698.Spec : Prop :=
  ∀ n, P8022869023468972698.a n = A336643 (n + 1)

end A336643

/-! ## A336643.P10262919991215929031

`A365298(A057521(n+1))`
-/

namespace A336643.P10262919991215929031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365298 (A057521 (n + 1)).toNat

end

end A336643.P10262919991215929031

namespace A336643

/-- `A365298(A057521(n+1))` -/
def P10262919991215929031.Spec : Prop :=
  ∀ n, P10262919991215929031.a n = A336643 (n + 1)

end A336643

/-! ## A336643.P4488279912541599680

`A397412(A350388(n+1))`
-/

namespace A336643.P4488279912541599680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397412 (A350388 (n + 1)).toNat

end

end A336643.P4488279912541599680

namespace A336643

/-- `A397412(A350388(n+1))` -/
def P4488279912541599680.Spec : Prop :=
  ∀ n, P4488279912541599680.a n = A336643 (n + 1)

end A336643

/-! ## A336643.P18353469156834143860

`A008833(n+1)-A336644(n+1)`
-/

namespace A336643.P18353469156834143860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (n + 1) - A336644 (n + 1)

end

end A336643.P18353469156834143860

namespace A336643

/-- `A008833(n+1)-A336644(n+1)` -/
def P18353469156834143860.Spec : Prop :=
  ∀ n, P18353469156834143860.a n = A336643 (n + 1)

end A336643

/-! ## A336643.P5853150195753036099

`A008833(n+1)/A003557(n+1)`
-/

namespace A336643.P5853150195753036099
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008833 (n + 1) : ℚ) / (A003557 (n + 1) : ℚ)

end

end A336643.P5853150195753036099

namespace A336643

/-- `A008833(n+1)/A003557(n+1)` -/
def P5853150195753036099.Spec : Prop :=
  ∀ n, P5853150195753036099.a n = (A336643 (n + 1) : ℚ)

end A336643

/-!
# A336644: a(n) = (n-rad(n)) / core(n), where rad(n) and core(n) give the squarefree kernel and squarefree part of n, respectively.

The programs for A336644, the canonical program `A336644.P17715944373754840888` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336644 has offset 1).

The definition of A336644 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336644.P13897252798630532071

`A008833(n+1)-A336643(n+1)`
-/

namespace A336644.P13897252798630532071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (n + 1) - A336643 (n + 1)

end

end A336644.P13897252798630532071

namespace A336644

/-- `A008833(n+1)-A336643(n+1)` -/
def P13897252798630532071.Spec : Prop :=
  ∀ n, P13897252798630532071.a n = A336644 (n + 1)

end A336644

/-! ## A336644.P17715944373754840888

`A066503(n+1)/A007913(n+1)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A336644

/-- `A066503(n+1)/A007913(n+1)` -/
def P17715944373754840888.Spec : Prop :=
  ∀ n, P17715944373754840888.a n = (A336644 (n + 1) : ℚ)

end A336644

/-! ## A336644.P15761502510530051950

`(n+1-A007947(n+1))/A007913(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A336644.P15761502510530051950
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - A007947 (n + 1) : ℚ) / (A007913 (n + 1) : ℚ)

end

end A336644.P15761502510530051950

namespace A336644

/-- `(n+1-A007947(n+1))/A007913(n+1)` -/
def P15761502510530051950.Spec : Prop :=
  ∀ n, P15761502510530051950.a n = (A336644 (n + 1) : ℚ)

end A336644

/-! ## A336644.P2857476636596314181

`(n+1-∏{p}[n+1, #])/A007913(n+1)`
-/

namespace A336644.P2857476636596314181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) : ℚ) / (A007913 (n + 1) : ℚ)

end

end A336644.P2857476636596314181

namespace A336644

/-- `(n+1-∏{p}[n+1, #])/A007913(n+1)` -/
def P2857476636596314181.Spec : Prop :=
  ∀ n, P2857476636596314181.a n = (A336644 (n + 1) : ℚ)

end A336644

/-! ## A336644.P17330090059727114706

`∏{p}[n+1, #^val(n+1, #²)]²-A336643(n+1)`
-/

namespace A336644.P17330090059727114706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2 : ℕ) : ℤ) - A336643 (n + 1)

end

end A336644.P17330090059727114706

namespace A336644

/-- `∏{p}[n+1, #^val(n+1, #²)]²-A336643(n+1)` -/
def P17330090059727114706.Spec : Prop :=
  ∀ n, P17330090059727114706.a n = A336644 (n + 1)

end A336644

/-! ## A336644.P10221359892910777287

`floor(n/∏{p}[n+1, #])*A007913((n+1)/∏{p}[n+1, #])`
-/

namespace A336644.P10221359892910777287
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ)⌋ * A007913 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ))).toNat

end

end A336644.P10221359892910777287

namespace A336644

/-- `floor(n/∏{p}[n+1, #])*A007913((n+1)/∏{p}[n+1, #])` -/
def P10221359892910777287.Spec : Prop :=
  ∀ n, P10221359892910777287.a n = A336644 (n + 1)

end A336644

/-! ## A336644.P12559128254541270646

`A336551(n+1)*A336643(n+1)`
-/

namespace A336644.P12559128254541270646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336551 (n + 1) * A336643 (n + 1)

end

end A336644.P12559128254541270646

namespace A336644

/-- `A336551(n+1)*A336643(n+1)` -/
def P12559128254541270646.Spec : Prop :=
  ∀ n, P12559128254541270646.a n = A336644 (n + 1)

end A336644

/-! ## A336644.P4128326177227347065

`A066503(n+1)/A056135(n+1)`
-/

namespace A336644.P4128326177227347065
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066503 (n + 1) : ℚ) / (A056135 (n + 1) : ℚ)

end

end A336644.P4128326177227347065

namespace A336644

/-- `A066503(n+1)/A056135(n+1)` -/
def P4128326177227347065.Spec : Prop :=
  ∀ n, P4128326177227347065.a n = (A336644 (n + 1) : ℚ)

end A336644

/-! ## A336644.P1552274642068545255

`A000188(n+1)²-A336643(n+1)`
-/

namespace A336644.P1552274642068545255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (n + 1) ^ 2 - A336643 (n + 1)

end

end A336644.P1552274642068545255

namespace A336644

/-- `A000188(n+1)²-A336643(n+1)` -/
def P1552274642068545255.Spec : Prop :=
  ∀ n, P1552274642068545255.a n = A336644 (n + 1)

end A336644

/-! ## A336644.P8250223014767612688

`A336642(n+1)+1-A336643(n+1)`
-/

namespace A336644.P8250223014767612688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336642 (n + 1) + (1 - A336643 (n + 1))

end

end A336644.P8250223014767612688

namespace A336644

/-- `A336642(n+1)+1-A336643(n+1)` -/
def P8250223014767612688.Spec : Prop :=
  ∀ n, P8250223014767612688.a n = A336644 (n + 1)

end A336644

/-! ## A336644.P805786576587185420

`(A003557(n+1)-1)*A336643(n+1)`
-/

namespace A336644.P805786576587185420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A003557 (n + 1) - 1) * A336643 (n + 1)

end

end A336644.P805786576587185420

namespace A336644

/-- `(A003557(n+1)-1)*A336643(n+1)` -/
def P805786576587185420.Spec : Prop :=
  ∀ n, P805786576587185420.a n = A336644 (n + 1)

end A336644

/-! ## A336644.P768320731614037490

`A008833(n+1)-A007913(A003557(n+1))`
-/

namespace A336644.P768320731614037490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (n + 1) - A007913 (A003557 (n + 1)).toNat

end

end A336644.P768320731614037490

namespace A336644

/-- `A008833(n+1)-A007913(A003557(n+1))` -/
def P768320731614037490.Spec : Prop :=
  ∀ n, P768320731614037490.a n = A336644 (n + 1)

end A336644

/-! ## A336644.P10117438525139236923

`A008833(n+1)-A071773(A350388(n+1))`
-/

namespace A336644.P10117438525139236923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (n + 1) - A071773 (A350388 (n + 1)).toNat

end

end A336644.P10117438525139236923

namespace A336644

/-- `A008833(n+1)-A071773(A350388(n+1))` -/
def P10117438525139236923.Spec : Prop :=
  ∀ n, P10117438525139236923.a n = A336644 (n + 1)

end A336644

/-! ## A336644.P18318206782770028304

`A007913(A003557(n+1))*A336551(n+1)`
-/

namespace A336644.P18318206782770028304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A003557 (n + 1)).toNat * A336551 (n + 1)

end

end A336644.P18318206782770028304

namespace A336644

/-- `A007913(A003557(n+1))*A336551(n+1)` -/
def P18318206782770028304.Spec : Prop :=
  ∀ n, P18318206782770028304.a n = A336644 (n + 1)

end A336644

/-! ## A336644.P5210865329551373460

`A000188(n+1)²-A007913(A003557(n+1))`
-/

namespace A336644.P5210865329551373460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (n + 1) ^ 2 - A007913 (A003557 (n + 1)).toNat

end

end A336644.P5210865329551373460

namespace A336644

/-- `A000188(n+1)²-A007913(A003557(n+1))` -/
def P5210865329551373460.Spec : Prop :=
  ∀ n, P5210865329551373460.a n = A336644 (n + 1)

end A336644

/-! ## A336644.P6925390290412203358

`A000188(n+1)²-A000188(A066990(n+1))`
-/

namespace A336644.P6925390290412203358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (n + 1) ^ 2 - A000188 (A066990 (n + 1)).toNat

end

end A336644.P6925390290412203358

namespace A336644

/-- `A000188(n+1)²-A000188(A066990(n+1))` -/
def P6925390290412203358.Spec : Prop :=
  ∀ n, P6925390290412203358.a n = A336644 (n + 1)

end A336644

/-! ## A336644.P17538959794798726034

`A007913(A336551(n+1)+1)*A336551(n+1)`
-/

namespace A336644.P17538959794798726034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A336551 (n + 1) + 1).toNat * A336551 (n + 1)

end

end A336644.P17538959794798726034

namespace A336644

/-- `A007913(A336551(n+1)+1)*A336551(n+1)` -/
def P17538959794798726034.Spec : Prop :=
  ∀ n, P17538959794798726034.a n = A336644 (n + 1)

end A336644

/-! ## A336644.P12789583856369672637

`(A003557(n+1)-1)*A003557(A066990(n+1))`
-/

namespace A336644.P12789583856369672637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A003557 (n + 1) - 1) * A003557 (A066990 (n + 1)).toNat

end

end A336644.P12789583856369672637

namespace A336644

/-- `(A003557(n+1)-1)*A003557(A066990(n+1))` -/
def P12789583856369672637.Spec : Prop :=
  ∀ n, P12789583856369672637.a n = A336644 (n + 1)

end A336644

/-! ## A336644.P10161784976484993212

`A008833(n+1)-A011264(n+1)/A008833(n+1)`
-/

namespace A336644.P10161784976484993212
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008833 (n + 1) : ℚ) - (A011264 (n + 1) : ℚ) / (A008833 (n + 1) : ℚ)

end

end A336644.P10161784976484993212

namespace A336644

/-- `A008833(n+1)-A011264(n+1)/A008833(n+1)` -/
def P10161784976484993212.Spec : Prop :=
  ∀ n, P10161784976484993212.a n = (A336644 (n + 1) : ℚ)

end A336644

/-! ## A336644.P4024459814707366346

`A008833(n+1)-A071773(n+1)/A055229(n+1)`
-/

namespace A336644.P4024459814707366346
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008833 (n + 1) : ℚ) - (A071773 (n + 1) : ℚ) / (A055229 (n + 1) : ℚ)

end

end A336644.P4024459814707366346

namespace A336644

/-- `A008833(n+1)-A071773(n+1)/A055229(n+1)` -/
def P4024459814707366346.Spec : Prop :=
  ∀ n, P4024459814707366346.a n = (A336644 (n + 1) : ℚ)

end A336644

/-!
# A336645: a(n) = n - A326129(n).

The programs for A336645, the canonical program `A336645.P7716507073345907638` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336645 has offset 1).

The definition of A336645 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+1-A326129(n+1)` (program `A336645.P7716507073345907638`, by `A336645.P7716507073345907638.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A336645.P7716507073345907638

`n+1-A326129(n+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A336645

/-- `n+1-A326129(n+1)` -/
def P7716507073345907638.Spec : Prop :=
  ∀ n, P7716507073345907638.a n = A336645 (n + 1)

theorem P7716507073345907638.correct : P7716507073345907638.Spec := by
  intro n
  simp only [A336645, Nat.add_sub_cancel]

end A336645

/-! ## A336645.P7444696597570994337

`n+1-gcd(A326127(n+1), A326128(n+1))`
-/

namespace A336645.P7444696597570994337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (Int.gcd (A326127 (n + 1)) (A326128 (n + 1)) : ℤ)

end

end A336645.P7444696597570994337

namespace A336645

/-- `n+1-gcd(A326127(n+1), A326128(n+1))` -/
def P7444696597570994337.Spec : Prop :=
  ∀ n, P7444696597570994337.a n = A336645 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7444696597570994337.correct : P7444696597570994337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336645] [A336645.P7444696597570994337.a, A336645.P7716507073345907638.a] [A326127, A326127.P6827603046472699184.a, A326128, A326128.P4962900157914824511.a, A326129, A326129.P16648833890386583116.a, A007913, A007913.P8131970495124731496.a, A326126, A326126.P126110095243043684.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A336645

/-! ## A336645.P2645320589663956498

`n+1-gcd(2*(n+1)-∑{d}[n+1, #], (((n+1)/∏{p}[n+1, #^val(n+1, #²)])²+1+n)%(n+2))`
-/

namespace A336645.P2645320589663956498
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (Int.gcd ((2 * (n + 1) : ℤ) - ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)) (Int.tmod (SequenceMachineLib.roundAway (((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2) : ℕ) : ℚ)) ^ 2 + 1 + (n : ℚ))) (n + 2 : ℤ)) : ℤ)

end

end A336645.P2645320589663956498

namespace A336645

/-- `n+1-gcd(2*(n+1)-∑{d}[n+1, #], (((n+1)/∏{p}[n+1, #^val(n+1, #²)])²+1+n)%(n+2))` -/
def P2645320589663956498.Spec : Prop :=
  ∀ n, P2645320589663956498.a n = A336645 (n + 1)

end A336645

/-! ## A336645.P14758899081627921314

`1-A326129(n+1)+n`
-/

namespace A336645.P14758899081627921314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A326129 (n + 1) + (n : ℤ)

end

end A336645.P14758899081627921314

namespace A336645

/-- `1-A326129(n+1)+n` -/
def P14758899081627921314.Spec : Prop :=
  ∀ n, P14758899081627921314.a n = A336645 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P14758899081627921314.correct : P14758899081627921314.Spec := by
  intro n
  simp only [A336645, Nat.add_sub_cancel, A336645.P14758899081627921314.a, A336645.P7716507073345907638.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A336645

/-! ## A336645.P12377446184940922547

`A024000(A326129(1+n))+n`
-/

namespace A336645.P12377446184940922547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (A326129 (1 + n)).toNat + (n : ℤ)

end

end A336645.P12377446184940922547

namespace A336645

/-- `A024000(A326129(1+n))+n` -/
def P12377446184940922547.Spec : Prop :=
  ∀ n, P12377446184940922547.a n = A336645 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12377446184940922547.correct : P12377446184940922547.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336645] [A336645.P12377446184940922547.a, A336645.P7716507073345907638.a] [A024000, A024000.P8748414335487061084.a, A326129, A326129.P16648833890386583116.a, A326127, A326127.P6827603046472699184.a, A326128, A326128.P4962900157914824511.a, A007913, A007913.P8131970495124731496.a, A326126, A326126.P126110095243043684.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A336645

/-! ## A336645.P12240486918443328395

`-(A326129(n+1)+A001478(n+1))`
-/

namespace A336645.P12240486918443328395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A326129 (n + 1) + A001478 (n + 1))

end

end A336645.P12240486918443328395

namespace A336645

/-- `-(A326129(n+1)+A001478(n+1))` -/
def P12240486918443328395.Spec : Prop :=
  ∀ n, P12240486918443328395.a n = A336645 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12240486918443328395.correct : P12240486918443328395.Spec := by
  intro n
  simp only [A336645, Nat.add_sub_cancel, A336645.P12240486918443328395.a, A336645.P7716507073345907638.a, A001478, A001478.P11279598861711037921.a, A326129, A326129.P16648833890386583116.a, A326127, A326127.P6827603046472699184.a, A326128, A326128.P4962900157914824511.a, A007913, A007913.P8131970495124731496.a, A326126, A326126.P126110095243043684.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A336645

/-!
# A336646: a(n) = n - A326144(n).

The programs for A336646, the canonical program `A336646.P1396805071423227926` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336646 has offset 1).

The definition of A336646 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336646.P1396805071423227926

`n+1-A326144(n+1)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A336646

/-- `n+1-A326144(n+1)` -/
def P1396805071423227926.Spec : Prop :=
  ∀ n, P1396805071423227926.a n = A336646 (n + 1)

theorem P1396805071423227926.correct : P1396805071423227926.Spec := by
  intro n
  simp only [A336646, Nat.add_sub_cancel]

end A336646

/-! ## A336646.P9010930821162879437

`1-A326144(1+n)+n`
-/

namespace A336646.P9010930821162879437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A326144 (1 + n) + (n : ℤ)

end

end A336646.P9010930821162879437

namespace A336646

/-- `1-A326144(1+n)+n` -/
def P9010930821162879437.Spec : Prop :=
  ∀ n, P9010930821162879437.a n = A336646 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P9010930821162879437.correct : P9010930821162879437.Spec := by
  intro n
  simp only [A336646, Nat.add_sub_cancel, A336646.P9010930821162879437.a, A336646.P1396805071423227926.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A336646

/-! ## A336646.P8302961834455249800

`A024000(A326144(1+n))+n`
-/

namespace A336646.P8302961834455249800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (A326144 (1 + n)).toNat + (n : ℤ)

end

end A336646.P8302961834455249800

namespace A336646

/-- `A024000(A326144(1+n))+n` -/
def P8302961834455249800.Spec : Prop :=
  ∀ n, P8302961834455249800.a n = A336646 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8302961834455249800.correct : P8302961834455249800.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336646] [A336646.P8302961834455249800.a, A336646.P1396805071423227926.a] [A024000, A024000.P8748414335487061084.a, A326144, A326144.P8512876731767760408.a, A066503, A066503.P17588364347287804265.a, A326143, A326143.P176859411368788289.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A326142, A326142.P15415912859726343761.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A336646

/-! ## A336646.P15766183224649242893

`abs(A326144(n+1)+A001478(n+1))`
-/

namespace A336646.P15766183224649242893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A326144 (n + 1) + A001478 (n + 1)|

end

end A336646.P15766183224649242893

namespace A336646

/-- `abs(A326144(n+1)+A001478(n+1))` -/
def P15766183224649242893.Spec : Prop :=
  ∀ n, P15766183224649242893.a n = A336646 (n + 1)

end A336646

/-! ## A336646.P11894284547855372301

`1-gcd(A033879(n+1), A066503(n+1))+n`
-/

namespace A336646.P11894284547855372301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Int.gcd (A033879 (n + 1)) (A066503 (n + 1)) : ℤ) + (n : ℤ)

end

end A336646.P11894284547855372301

namespace A336646

/-- `1-gcd(A033879(n+1), A066503(n+1))+n` -/
def P11894284547855372301.Spec : Prop :=
  ∀ n, P11894284547855372301.a n = A336646 (n + 1)

end A336646

/-! ## A336646.P8349353976828487742

`A001489(A326144(n+1))+A000027(n+1)`
-/

namespace A336646.P8349353976828487742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (A326144 (n + 1)).toNat + A000027 (n + 1)

end

end A336646.P8349353976828487742

namespace A336646

/-- `A001489(A326144(n+1))+A000027(n+1)` -/
def P8349353976828487742.Spec : Prop :=
  ∀ n, P8349353976828487742.a n = A336646 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8349353976828487742.correct : P8349353976828487742.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336646] [A336646.P8349353976828487742.a, A336646.P1396805071423227926.a] [A000027, A000027.P10331202704469894836.a, A001489, A001489.P15233530513763566776.a, A326144, A326144.P8512876731767760408.a, A066503, A066503.P17588364347287804265.a, A326143, A326143.P176859411368788289.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A326142, A326142.P15415912859726343761.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A336646

/-! ## A336646.P15236907645736204555

`A025581(A326144(n+1)+A142463(n))`
-/

namespace A336646.P15236907645736204555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A326144 (n + 1) + A142463 n).toNat

end

end A336646.P15236907645736204555

namespace A336646

/-- `A025581(A326144(n+1)+A142463(n))` -/
def P15236907645736204555.Spec : Prop :=
  ∀ n, P15236907645736204555.a n = A336646 (n + 1)

end A336646

/-!
# A336647: a(n) = n - A336566(n).

The programs for A336647, the canonical program `A336647.P1661556818682037462` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336647 has offset 1).

The definition of A336647 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336647.P1661556818682037462

`n+1-A336566(n+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A336647

/-- `n+1-A336566(n+1)` -/
def P1661556818682037462.Spec : Prop :=
  ∀ n, P1661556818682037462.a n = A336647 (n + 1)

theorem P1661556818682037462.correct : P1661556818682037462.Spec := by
  intro n
  simp only [A336647, Nat.add_sub_cancel]

end A336647

/-! ## A336647.P1309098233459700887

`1-A336566(n+1)+n`
-/

namespace A336647.P1309098233459700887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A336566 (n + 1) + (n : ℤ)

end

end A336647.P1309098233459700887

namespace A336647

/-- `1-A336566(n+1)+n` -/
def P1309098233459700887.Spec : Prop :=
  ∀ n, P1309098233459700887.a n = A336647 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P1309098233459700887.correct : P1309098233459700887.Spec := by
  intro n
  simp only [A336647, Nat.add_sub_cancel, A336647.P1309098233459700887.a, A336647.P1661556818682037462.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A336647

/-! ## A336647.P14778073584326251845

`A024000(A336566(1+n))+n`
-/

namespace A336647.P14778073584326251845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (A336566 (1 + n)).toNat + (n : ℤ)

end

end A336647.P14778073584326251845

namespace A336647

/-- `A024000(A336566(1+n))+n` -/
def P14778073584326251845.Spec : Prop :=
  ∀ n, P14778073584326251845.a n = A336647 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14778073584326251845.correct : P14778073584326251845.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336647] [A336647.P14778073584326251845.a, A336647.P1661556818682037462.a] [A024000, A024000.P8748414335487061084.a, A336566, A336566.P17857455138638732471.a, A057723, A057723.P9092718560045484766.a, A308135, A308135.P17632068956087446165.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A336647

/-! ## A336647.P8168384313707065261

`-(A336566(n+1)+A001478(n+1))`
-/

namespace A336647.P8168384313707065261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A336566 (n + 1) + A001478 (n + 1))

end

end A336647.P8168384313707065261

namespace A336647

/-- `-(A336566(n+1)+A001478(n+1))` -/
def P8168384313707065261.Spec : Prop :=
  ∀ n, P8168384313707065261.a n = A336647 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8168384313707065261.correct : P8168384313707065261.Spec := by
  intro n
  simp only [A336647, Nat.add_sub_cancel, A336647.P8168384313707065261.a, A336647.P1661556818682037462.a, A001478, A001478.P11279598861711037921.a, A336566, A336566.P17857455138638732471.a, A057723, A057723.P9092718560045484766.a, A308135, A308135.P17632068956087446165.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A336647

/-! ## A336647.P166485792038656337

`1-gcd(A033879(n+1), A336563(n+1))+n`
-/

namespace A336647.P166485792038656337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Int.gcd (A033879 (n + 1)) (A336563 (n + 1)) : ℤ) + (n : ℤ)

end

end A336647.P166485792038656337

namespace A336647

/-- `1-gcd(A033879(n+1), A336563(n+1))+n` -/
def P166485792038656337.Spec : Prop :=
  ∀ n, P166485792038656337.a n = A336647 (n + 1)

end A336647

/-! ## A336647.P15687214488897796930

`A025581(A336566(n+1)+∑[n+1])`
-/

namespace A336647.P15687214488897796930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A336566 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A336647.P15687214488897796930

namespace A336647

/-- `A025581(A336566(n+1)+∑[n+1])` -/
def P15687214488897796930.Spec : Prop :=
  ∀ n, P15687214488897796930.a n = A336647 (n + 1)

end A336647

/-!
# A336648: Lexicographically earliest infinite sequence such that a(i) = a(j) => A336476(i) = A336476(j), for all i, j >= 1.

The programs for A336648, there is no canonical definition to state claims against.
-/

/-! ## A336648.P2064746427054247258

`A336476(n+1)%A037085(A161618(n+1))`
-/

namespace A336648.P2064746427054247258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A336476 (n + 1)) (A037085 (A161618 (n + 1)).toNat)

end

end A336648.P2064746427054247258

/-! ## A336648.P9299845104866102557

`dr(A336476(n+1)%A084161(n))`
-/

namespace A336648.P9299845104866102557
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (Int.tmod (A336476 (n + 1)) (A084161 n))

end

end A336648.P9299845104866102557

/-! ## A336648.P12152879406047041015

`dr(A336476(n+1)^A351034(A161618(n+5)))`
-/

namespace A336648.P12152879406047041015
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (SequenceMachineLib.roundAway ((A336476 (n + 1) : ℚ) ^ (A351034 (A161618 (n + 5)).toNat : ℤ)))

end

end A336648.P12152879406047041015

/-! ## A336648.P10712210374675753262

`gcd(A303736(A336476(3*(n+1))), A336476(n+1))`
-/

namespace A336648.P10712210374675753262
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A303736 (A336476 (3 * (n + 1))).toNat) (A336476 (n + 1))

end

end A336648.P10712210374675753262

/-!
# A336649: Sum of divisors of A336651(n) (odd part of n divided by its largest squarefree divisor).

The programs for A336649, the canonical program `A336649.P1375712288515144548` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336649 has offset 1).

The definition of A336649 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336649.P1375712288515144548

`A335341(A000265(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A336649

/-- `A335341(A000265(n+1))` -/
def P1375712288515144548.Spec : Prop :=
  ∀ n, P1375712288515144548.a n = A336649 (n + 1)

theorem P1375712288515144548.correct : P1375712288515144548.Spec := by
  intro n
  simp only [A336649, Nat.add_sub_cancel]

end A336649

/-! ## A336649.P10884115808408003306

`A000203(A336651(n+1))`
-/

namespace A336649.P10884115808408003306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A336651 (n + 1)).toNat

end

end A336649.P10884115808408003306

namespace A336649

/-- `A000203(A336651(n+1))` -/
def P10884115808408003306.Spec : Prop :=
  ∀ n, P10884115808408003306.a n = A336649 (n + 1)

end A336649

/-! ## A336649.P6630623823775363602

`A336652(n+1)/A204455(n+1)`
-/

namespace A336649.P6630623823775363602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A336652 (n + 1) : ℚ) / (A204455 (n + 1) : ℚ)

end

end A336649.P6630623823775363602

namespace A336649

/-- `A336652(n+1)/A204455(n+1)` -/
def P6630623823775363602.Spec : Prop :=
  ∀ n, P6630623823775363602.a n = (A336649 (n + 1) : ℚ)

end A336649

/-! ## A336649.P17607260424841159659

`∑{d}[(1+n)/∏{p}[n+1, #], #%2*#]`
-/

namespace A336649.P17607260424841159659
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d % 2 * d

end

end A336649.P17607260424841159659

namespace A336649

/-- `∑{d}[(1+n)/∏{p}[n+1, #], #%2*#]` -/
def P17607260424841159659.Spec : Prop :=
  ∀ n, (P17607260424841159659.a n : ℤ) = A336649 (n + 1)

end A336649

/-! ## A336649.P16094415201789579341

`∑{d}[(n+1)/∏{p}[n+1, #], #*and(1, #)]`
-/

namespace A336649.P16094415201789579341
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d * Nat.land 1 d

end

end A336649.P16094415201789579341

namespace A336649

/-- `∑{d}[(n+1)/∏{p}[n+1, #], #*and(1, #)]` -/
def P16094415201789579341.Spec : Prop :=
  ∀ n, (P16094415201789579341.a n : ℤ) = A336649 (n + 1)

end A336649

/-! ## A336649.P12658286903227277596

`∑{d}[A336651(n+1), #]`
-/

namespace A336649.P12658286903227277596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336651 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A336649.P12658286903227277596

namespace A336649

/-- `∑{d}[A336651(n+1), #]` -/
def P12658286903227277596.Spec : Prop :=
  ∀ n, (P12658286903227277596.a n : ℤ) = A336649 (n + 1)

end A336649

/-! ## A336649.P11533964041810692636

`A000593((n+1)/∏{p}[n+1, #])`
-/

namespace A336649.P11533964041810692636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat

end

end A336649.P11533964041810692636

namespace A336649

/-- `A000593((n+1)/∏{p}[n+1, #])` -/
def P11533964041810692636.Spec : Prop :=
  ∀ n, P11533964041810692636.a n = A336649 (n + 1)

end A336649

/-! ## A336649.P7977130459151983603

`A335341((n+1)/ceil(xor(n, n+1)/2))`
-/

namespace A336649.P7977130459151983603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335341 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (⌈(Nat.xor n (n + 1) : ℚ) / 2⌉ : ℚ))).toNat

end

end A336649.P7977130459151983603

namespace A336649

/-- `A335341((n+1)/ceil(xor(n, n+1)/2))` -/
def P7977130459151983603.Spec : Prop :=
  ∀ n, P7977130459151983603.a n = A336649 (n + 1)

end A336649

/-! ## A336649.P7720355895346073408

`A000203(gcd((n+1)/and(n+1, -(n+1)), (n+1)/∏{p}[n+1, #]))`
-/

namespace A336649.P7720355895346073408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (Int.gcd (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ))) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))))

end

end A336649.P7720355895346073408

namespace A336649

/-- `A000203(gcd((n+1)/and(n+1, -(n+1)), (n+1)/∏{p}[n+1, #]))` -/
def P7720355895346073408.Spec : Prop :=
  ∀ n, P7720355895346073408.a n = A336649 (n + 1)

end A336649

/-! ## A336649.P12575719913287830964

`A326135(2*A003557(n+1))`
-/

namespace A336649.P12575719913287830964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326135 (2 * A003557 (n + 1)).toNat

end

end A336649.P12575719913287830964

namespace A336649

/-- `A326135(2*A003557(n+1))` -/
def P12575719913287830964.Spec : Prop :=
  ∀ n, P12575719913287830964.a n = A336649 (n + 1)

end A336649

/-! ## A336649.P15896313504173674749

`A335341(n+1)/A140670(n+1)`
-/

namespace A336649.P15896313504173674749
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A335341 (n + 1) : ℚ) / (A140670 (n + 1) : ℚ)

end

end A336649.P15896313504173674749

namespace A336649

/-- `A335341(n+1)/A140670(n+1)` -/
def P15896313504173674749.Spec : Prop :=
  ∀ n, P15896313504173674749.a n = (A336649 (n + 1) : ℚ)

end A336649

/-! ## A336649.P17972616225755784561

`A003973(A064989(A003557(n+1)))`
-/

namespace A336649.P17972616225755784561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003973 (A064989 (A003557 (n + 1)).toNat).toNat

end

end A336649.P17972616225755784561

namespace A336649

/-- `A003973(A064989(A003557(n+1)))` -/
def P17972616225755784561.Spec : Prop :=
  ∀ n, P17972616225755784561.a n = A336649 (n + 1)

end A336649

/-! ## A336649.P6685412665010462242

`A336651(n+1)*A336652(n+1)/A000265(n+1)`
-/

namespace A336649.P6685412665010462242
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A336651 (n + 1) * A336652 (n + 1) : ℚ) / (A000265 (n + 1) : ℚ)

end

end A336649.P6685412665010462242

namespace A336649

/-- `A336651(n+1)*A336652(n+1)/A000265(n+1)` -/
def P6685412665010462242.Spec : Prop :=
  ∀ n, P6685412665010462242.a n = (A336649 (n + 1) : ℚ)

end A336649

/-! ## A336649.P15714410988347926940

`A360163(A102631(n+1))`
-/

namespace A336649.P15714410988347926940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360163 (A102631 (n + 1)).toNat

end

end A336649.P15714410988347926940

namespace A336649

/-- `A360163(A102631(n+1))` -/
def P15714410988347926940.Spec : Prop :=
  ∀ n, P15714410988347926940.a n = A336649 (n + 1)

end A336649

/-!
# A336650: a(n) = p^e, where p is the smallest odd prime factor of n, and e is its exponent, with a(n) = 1 when n is a power of two.

The programs for A336650, the canonical program `A336650.P1876153032871638253` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336650 has offset 1).

The definition of A336650 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336650.P1876153032871638253

`A028233(A000265(n+1))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A336650

/-- `A028233(A000265(n+1))` -/
def P1876153032871638253.Spec : Prop :=
  ∀ n, P1876153032871638253.a n = A336650 (n + 1)

theorem P1876153032871638253.correct : P1876153032871638253.Spec := by
  intro n
  simp only [A336650, Nat.add_sub_cancel]

end A336650

/-! ## A336650.P4902131302280715291

`A028233((n+1)/2^val(n+1, 2))`
-/

namespace A336650.P4902131302280715291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028233 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

end

end A336650.P4902131302280715291

namespace A336650

/-- `A028233((n+1)/2^val(n+1, 2))` -/
def P4902131302280715291.Spec : Prop :=
  ∀ n, P4902131302280715291.a n = A336650 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4902131302280715291.correct : P4902131302280715291.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336650] [A336650.P4902131302280715291.a, A336650.P1876153032871638253.a] [A000265, A000265.P16482698636471710744.a, A028233, A028233.P13002379639496575207.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A336650

/-! ## A336650.P13274154050730945213

`(n+1)*2^-val(n+1, 2)/A028234((n+1)*2^-val(n+1, 2))`
-/

namespace A336650.P13274154050730945213
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (2 : ℚ) ^ (-(SequenceMachineLib.valuation (n + 1) 2 : ℤ) : ℤ) / (A028234 (SequenceMachineLib.roundAway ((n + 1 : ℚ) * (2 : ℚ) ^ (-(SequenceMachineLib.valuation (n + 1) 2 : ℤ) : ℤ))).toNat : ℚ)

end

end A336650.P13274154050730945213

namespace A336650

/-- `(n+1)*2^-val(n+1, 2)/A028234((n+1)*2^-val(n+1, 2))` -/
def P13274154050730945213.Spec : Prop :=
  ∀ n, P13274154050730945213.a n = (A336650 (n + 1) : ℚ)

end A336650

/-! ## A336650.P3291932154180910880

`A000265(n+1)/A028234((n+1)/and(n+1, -(n+1)))`
-/

namespace A336650.P3291932154180910880
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000265 (n + 1) : ℚ) / (A028234 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ))).toNat : ℚ)

end

end A336650.P3291932154180910880

namespace A336650

/-- `A000265(n+1)/A028234((n+1)/and(n+1, -(n+1)))` -/
def P3291932154180910880.Spec : Prop :=
  ∀ n, P3291932154180910880.a n = (A336650 (n + 1) : ℚ)

end A336650

/-! ## A336650.P10943545122508996858

`(A153733(n)+1)/A028234((n+1)/and(n+1, -(n+1)))`
-/

namespace A336650.P10943545122508996858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153733 n + 1 : ℚ) / (A028234 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ))).toNat : ℚ)

end

end A336650.P10943545122508996858

namespace A336650

/-- `(A153733(n)+1)/A028234((n+1)/and(n+1, -(n+1)))` -/
def P10943545122508996858.Spec : Prop :=
  ∀ n, P10943545122508996858.a n = (A336650 (n + 1) : ℚ)

end A336650

/-! ## A336650.P14631337590008399264

`A000265(n+1)/A028234(2*(n+1)/(xor(n, n+1)+1))`
-/

namespace A336650.P14631337590008399264
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000265 (n + 1) : ℚ) / (A028234 (SequenceMachineLib.roundAway ((2 * (n + 1) : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ))).toNat : ℚ)

end

end A336650.P14631337590008399264

namespace A336650

/-- `A000265(n+1)/A028234(2*(n+1)/(xor(n, n+1)+1))` -/
def P14631337590008399264.Spec : Prop :=
  ∀ n, P14631337590008399264.a n = (A336650 (n + 1) : ℚ)

end A336650

/-! ## A336650.P17856028244864738509

`(A153733(n)+1)/A028234(2*(n+1)/(xor(n, n+1)+1))`
-/

namespace A336650.P17856028244864738509
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153733 n + 1 : ℚ) / (A028234 (SequenceMachineLib.roundAway ((2 * (n + 1) : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ))).toNat : ℚ)

end

end A336650.P17856028244864738509

namespace A336650

/-- `(A153733(n)+1)/A028234(2*(n+1)/(xor(n, n+1)+1))` -/
def P17856028244864738509.Spec : Prop :=
  ∀ n, P17856028244864738509.a n = (A336650 (n + 1) : ℚ)

end A336650

/-! ## A336650.P14479969965067298214

`A000265((n+1)/A028234(A000265(n+1)))`
-/

namespace A336650.P14479969965067298214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A028234 (A000265 (n + 1)).toNat : ℚ))).toNat

end

end A336650.P14479969965067298214

namespace A336650

/-- `A000265((n+1)/A028234(A000265(n+1)))` -/
def P14479969965067298214.Spec : Prop :=
  ∀ n, P14479969965067298214.a n = A336650 (n + 1)

end A336650

/-! ## A336650.P12717701725841495442

`(A153733(n)+1)/A028234((n+1)/A000010(xor(n, n+1)+1))`
-/

namespace A336650.P12717701725841495442
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153733 n + 1 : ℚ) / (A028234 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A000010 (Nat.xor n (n + 1) + 1) : ℚ))).toNat : ℚ)

end

end A336650.P12717701725841495442

namespace A336650

/-- `(A153733(n)+1)/A028234((n+1)/A000010(xor(n, n+1)+1))` -/
def P12717701725841495442.Spec : Prop :=
  ∀ n, P12717701725841495442.a n = (A336650 (n + 1) : ℚ)

end A336650

/-! ## A336650.P3439701232150515449

`A028234(2*(n+1))/A028234((n+1)/and(n+1, -(n+1)))`
-/

namespace A336650.P3439701232150515449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028234 (2 * (n + 1)) : ℚ) / (A028234 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ))).toNat : ℚ)

end

end A336650.P3439701232150515449

namespace A336650

/-- `A028234(2*(n+1))/A028234((n+1)/and(n+1, -(n+1)))` -/
def P3439701232150515449.Spec : Prop :=
  ∀ n, P3439701232150515449.a n = (A336650 (n + 1) : ℚ)

end A336650

/-!
# A336651: Odd part of n divided by its largest squarefree divisor.

The programs for A336651, the canonical program `A336651.P16001873672567347965` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336651 has offset 1).

The definition of A336651 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336651.P4853060310816730527

`A003557(A000265(n+1))`
-/

namespace A336651.P4853060310816730527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (A000265 (n + 1)).toNat

end

end A336651.P4853060310816730527

namespace A336651

/-- `A003557(A000265(n+1))` -/
def P4853060310816730527.Spec : Prop :=
  ∀ n, P4853060310816730527.a n = A336651 (n + 1)

end A336651

/-! ## A336651.P16001873672567347965

`A000265(n+1)/A204455(n+1)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A336651

/-- `A000265(n+1)/A204455(n+1)` -/
def P16001873672567347965.Spec : Prop :=
  ∀ n, P16001873672567347965.a n = (A336651 (n + 1) : ℚ)

end A336651

/-! ## A336651.P14923726202107916039

`floor((n+1)/∏{p}[n+1, #])/ceil(xor(1+n, n)/4)`
-/

namespace A336651.P14923726202107916039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ)⌋ : ℚ) / (⌈(Nat.xor (1 + n) n : ℚ) / 4⌉ : ℚ)

end

end A336651.P14923726202107916039

namespace A336651

/-- `floor((n+1)/∏{p}[n+1, #])/ceil(xor(1+n, n)/4)` -/
def P14923726202107916039.Spec : Prop :=
  ∀ n, P14923726202107916039.a n = (A336651 (n + 1) : ℚ)

end A336651

/-! ## A336651.P8639415420385574441

`ceil((n+1)/∏{p}[n+1, #])/ceil(xor(1+n, n)/4)`
-/

namespace A336651.P8639415420385574441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈(n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ)⌉ : ℚ) / (⌈(Nat.xor (1 + n) n : ℚ) / 4⌉ : ℚ)

end

end A336651.P8639415420385574441

namespace A336651

/-- `ceil((n+1)/∏{p}[n+1, #])/ceil(xor(1+n, n)/4)` -/
def P8639415420385574441.Spec : Prop :=
  ∀ n, P8639415420385574441.a n = (A336651 (n + 1) : ℚ)

end A336651

/-! ## A336651.P15460380248419796019

`gcd(a(floor(n/2))*n%2, (n+1)/∏{p}[n+1, #])` with `a(0)=1`
-/

namespace A336651.P15460380248419796019
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.gcd ((a ⌊(n : ℚ) / 2⌋.toNat * (n % 2) : ℕ) : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ)))

end

end A336651.P15460380248419796019

namespace A336651

/-- `gcd(a(floor(n/2))*n%2, (n+1)/∏{p}[n+1, #])` -/
def P15460380248419796019.Spec : Prop :=
  ∀ n, (P15460380248419796019.a n : ℤ) = A336651 (n + 1)

end A336651

/-! ## A336651.P11716853645018848827

`gcd((n+1)/2^val(n+1, 2), floor((n+1)/∏{p}[n+1, #]))`
-/

namespace A336651.P11716853645018848827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))) ⌊(n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ)⌋

end

end A336651.P11716853645018848827

namespace A336651

/-- `gcd((n+1)/2^val(n+1, 2), floor((n+1)/∏{p}[n+1, #]))` -/
def P11716853645018848827.Spec : Prop :=
  ∀ n, (P11716853645018848827.a n : ℤ) = A336651 (n + 1)

end A336651

/-! ## A336651.P4769599058074221523

`gcd((n+1)/and(n+1, -(n+1)), ∑{p}[n+1, (n+1)/#])`
-/

namespace A336651.P4769599058074221523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ))) (SequenceMachineLib.roundAway (∑ p ∈ Nat.primeFactors (f1 n), (n + 1 : ℚ) / (p : ℚ)))

end

end A336651.P4769599058074221523

namespace A336651

/-- `gcd((n+1)/and(n+1, -(n+1)), ∑{p}[n+1, (n+1)/#])` -/
def P4769599058074221523.Spec : Prop :=
  ∀ n, (P4769599058074221523.a n : ℤ) = A336651 (n + 1)

end A336651

/-! ## A336651.P16895824808108549503

`gcd((n+1)*∑{p}[n+1, 1/#], ((n+1)/2^val(n+1, 2))²)`
-/

namespace A336651.P16895824808108549503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((n + 1 : ℚ) * (∑ p ∈ Nat.primeFactors (f1 n), 1 / (p : ℚ)))) (SequenceMachineLib.roundAway (((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)) ^ 2))

end

end A336651.P16895824808108549503

namespace A336651

/-- `gcd((n+1)*∑{p}[n+1, 1/#], ((n+1)/2^val(n+1, 2))²)` -/
def P16895824808108549503.Spec : Prop :=
  ∀ n, (P16895824808108549503.a n : ℤ) = A336651 (n + 1)

end A336651

/-! ## A336651.P3026215470406892910

`A000265((n+1)/∏{p}[n+1, #])`
-/

namespace A336651.P3026215470406892910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat

end

end A336651.P3026215470406892910

namespace A336651

/-- `A000265((n+1)/∏{p}[n+1, #])` -/
def P3026215470406892910.Spec : Prop :=
  ∀ n, P3026215470406892910.a n = A336651 (n + 1)

end A336651

/-! ## A336651.P16577043900337170001

`A003557((n+1)/2^val(n+1, 2))`
-/

namespace A336651.P16577043900337170001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

end

end A336651.P16577043900337170001

namespace A336651

/-- `A003557((n+1)/2^val(n+1, 2))` -/
def P16577043900337170001.Spec : Prop :=
  ∀ n, P16577043900337170001.a n = A336651 (n + 1)

end A336651

/-! ## A336651.P2817134816851420104

`A000010((n+1)/and(n+1, -(n+1)))/∏{p}[n+1, #-1]`
-/

namespace A336651.P2817134816851420104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ))).toNat : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), ((p : ℤ) - 1) : ℤ) : ℚ)

end

end A336651.P2817134816851420104

namespace A336651

/-- `A000010((n+1)/and(n+1, -(n+1)))/∏{p}[n+1, #-1]` -/
def P2817134816851420104.Spec : Prop :=
  ∀ n, P2817134816851420104.a n = (A336651 (n + 1) : ℚ)

end A336651

/-! ## A336651.P5702572270031501589

`A028234(2*A003557(n+1))`
-/

namespace A336651.P5702572270031501589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028234 (2 * A003557 (n + 1)).toNat

end

end A336651.P5702572270031501589

namespace A336651

/-- `A028234(2*A003557(n+1))` -/
def P5702572270031501589.Spec : Prop :=
  ∀ n, P5702572270031501589.a n = A336651 (n + 1)

end A336651

/-! ## A336651.P11246496873587197369

`gcd(A301279(n), A357689(n+1))`
-/

namespace A336651.P11246496873587197369
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A301279 n) (A357689 (n + 1))

end

end A336651.P11246496873587197369

namespace A336651

/-- `gcd(A301279(n), A357689(n+1))` -/
def P11246496873587197369.Spec : Prop :=
  ∀ n, (P11246496873587197369.a n : ℤ) = A336651 (n + 1)

end A336651

/-! ## A336651.P2434916943771495632

`A003557(n+1)/A160467(n+1)`
-/

namespace A336651.P2434916943771495632
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003557 (n + 1) : ℚ) / (A160467 (n + 1) : ℚ)

end

end A336651.P2434916943771495632

namespace A336651

/-- `A003557(n+1)/A160467(n+1)` -/
def P2434916943771495632.Spec : Prop :=
  ∀ n, P2434916943771495632.a n = (A336651 (n + 1) : ℚ)

end A336651

/-! ## A336651.P15638320527129432766

`A259445(n+1)/A007947(n+1)`
-/

namespace A336651.P15638320527129432766
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259445 (n + 1) : ℚ) / (A007947 (n + 1) : ℚ)

end

end A336651.P15638320527129432766

namespace A336651

/-- `A259445(n+1)/A007947(n+1)` -/
def P15638320527129432766.Spec : Prop :=
  ∀ n, P15638320527129432766.a n = (A336651 (n + 1) : ℚ)

end A336651

/-! ## A336651.P9928306111664618217

`A357689((n+1)/A006519(n+1))`
-/

namespace A336651.P9928306111664618217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357689 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A006519 (n + 1) : ℚ))).toNat

end

end A336651.P9928306111664618217

namespace A336651

/-- `A357689((n+1)/A006519(n+1))` -/
def P9928306111664618217.Spec : Prop :=
  ∀ n, P9928306111664618217.a n = A336651 (n + 1)

end A336651

/-! ## A336651.P3525194407580325213

`A093803(n+1)/A381639(n+1)`
-/

namespace A336651.P3525194407580325213
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093803 (n + 1) : ℚ) / (A381639 (n + 1) : ℚ)

end

end A336651.P3525194407580325213

namespace A336651

/-- `A093803(n+1)/A381639(n+1)` -/
def P3525194407580325213.Spec : Prop :=
  ∀ n, P3525194407580325213.a n = (A336651 (n + 1) : ℚ)

end A336651

/-! ## A336651.P4577883482084669117

`A347385(n+1)/A206787(n+1)`
-/

namespace A336651.P4577883482084669117
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A347385 (n + 1) : ℚ) / (A206787 (n + 1) : ℚ)

end

end A336651.P4577883482084669117

namespace A336651

/-- `A347385(n+1)/A206787(n+1)` -/
def P4577883482084669117.Spec : Prop :=
  ∀ n, P4577883482084669117.a n = (A336651 (n + 1) : ℚ)

end A336651

/-! ## A336651.P4339295761496811333

`∑{d}[n+1, A087810(#)*A300717((n+1)/#)]`
-/

namespace A336651.P4339295761496811333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A087810 d * A300717 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A336651.P4339295761496811333

namespace A336651

/-- `∑{d}[n+1, A087810(#)*A300717((n+1)/#)]` -/
def P4339295761496811333.Spec : Prop :=
  ∀ n, P4339295761496811333.a n = A336651 (n + 1)

end A336651

/-! ## A336651.P4289223383293102513

`∑{d}[n+1, A104117(#)*A319993((n+1)/#)]`
-/

namespace A336651.P4289223383293102513
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A104117 d * A319993 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A336651.P4289223383293102513

namespace A336651

/-- `∑{d}[n+1, A104117(#)*A319993((n+1)/#)]` -/
def P4289223383293102513.Spec : Prop :=
  ∀ n, P4289223383293102513.a n = A336651 (n + 1)

end A336651

/-!
# A336652: Sum of positive divisors of odd part of n that are divisible by every (odd) prime dividing it: a(n) = A057723(A000265(n)).

The programs for A336652, the canonical program `A336652.P8676993965234657329` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336652 has offset 1).

The definition of A336652 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336652.P8676993965234657329

`A057723(A000265(n+1))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A336652

/-- `A057723(A000265(n+1))` -/
def P8676993965234657329.Spec : Prop :=
  ∀ n, P8676993965234657329.a n = A336652 (n + 1)

theorem P8676993965234657329.correct : P8676993965234657329.Spec := by
  intro n
  simp only [A336652, Nat.add_sub_cancel]

end A336652

/-! ## A336652.P17637309515524537469

`A204455(n+1)*A336649(n+1)`
-/

namespace A336652.P17637309515524537469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204455 (n + 1) * A336649 (n + 1)

end

end A336652.P17637309515524537469

namespace A336652

/-- `A204455(n+1)*A336649(n+1)` -/
def P17637309515524537469.Spec : Prop :=
  ∀ n, P17637309515524537469.a n = A336652 (n + 1)

end A336652

/-! ## A336652.P5419287937268481893

`A057723((n+1)/2^val(n+1, 2))`
-/

namespace A336652.P5419287937268481893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057723 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

end

end A336652.P5419287937268481893

namespace A336652

/-- `A057723((n+1)/2^val(n+1, 2))` -/
def P5419287937268481893.Spec : Prop :=
  ∀ n, P5419287937268481893.a n = A336652 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5419287937268481893.correct : P5419287937268481893.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336652] [A336652.P5419287937268481893.a, A336652.P8676993965234657329.a] [A000265, A000265.P16482698636471710744.a, A057723, A057723.P9092718560045484766.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A336652

/-! ## A336652.P14659287625458752897

`gcd(a(floor(n/2))*n%2, A057723(n+1))` with `a(0)=1`
-/

namespace A336652.P14659287625458752897
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.gcd ((a ⌊(n : ℚ) / 2⌋.toNat * (n % 2) : ℕ) : ℤ) (A057723 (n + 1))

end

end A336652.P14659287625458752897

namespace A336652

/-- `gcd(a(floor(n/2))*n%2, A057723(n+1))` -/
def P14659287625458752897.Spec : Prop :=
  ∀ n, (P14659287625458752897.a n : ℤ) = A336652 (n + 1)

end A336652

/-! ## A336652.P6995391886791005695

`A099985(n+1)/2*A336649(n+1)`
-/

namespace A336652.P6995391886791005695
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099985 (n + 1) : ℚ) / 2 * (A336649 (n + 1) : ℚ)

end

end A336652.P6995391886791005695

namespace A336652

/-- `A099985(n+1)/2*A336649(n+1)` -/
def P6995391886791005695.Spec : Prop :=
  ∀ n, P6995391886791005695.a n = (A336652 (n + 1) : ℚ)

end A336652

/-! ## A336652.P4371806912345210467

`A007947(2*(n+1))*A336649(n+1)/2`
-/

namespace A336652.P4371806912345210467
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007947 (2 * (n + 1)) * A336649 (n + 1) : ℚ) / 2

end

end A336652.P4371806912345210467

namespace A336652

/-- `A007947(2*(n+1))*A336649(n+1)/2` -/
def P4371806912345210467.Spec : Prop :=
  ∀ n, P4371806912345210467.a n = (A336652 (n + 1) : ℚ)

end A336652

/-! ## A336652.P13102293168581797414

`A007947(A000265(n+1))*A336649(n+1)`
-/

namespace A336652.P13102293168581797414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A000265 (n + 1)).toNat * A336649 (n + 1)

end

end A336652.P13102293168581797414

namespace A336652

/-- `A007947(A000265(n+1))*A336649(n+1)` -/
def P13102293168581797414.Spec : Prop :=
  ∀ n, P13102293168581797414.a n = A336652 (n + 1)

end A336652

/-! ## A336652.P14096963089907832946

`A000265(A099985(n+1))*A336649(n+1)`
-/

namespace A336652.P14096963089907832946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A099985 (n + 1)).toNat * A336649 (n + 1)

end

end A336652.P14096963089907832946

namespace A336652

/-- `A000265(A099985(n+1))*A336649(n+1)` -/
def P14096963089907832946.Spec : Prop :=
  ∀ n, P14096963089907832946.a n = A336652 (n + 1)

end A336652

/-! ## A336652.P16655151115115215430

`A106609(A007947(n+1))*A336649(n+1)`
-/

namespace A336652.P16655151115115215430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106609 (A007947 (n + 1)).toNat * A336649 (n + 1)

end

end A336652.P16655151115115215430

namespace A336652

/-- `A106609(A007947(n+1))*A336649(n+1)` -/
def P16655151115115215430.Spec : Prop :=
  ∀ n, P16655151115115215430.a n = A336652 (n + 1)

end A336652

/-! ## A336652.P988760373942861302

`A204455(n+1)*A335341(A000265(n+1))`
-/

namespace A336652.P988760373942861302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204455 (n + 1) * A335341 (A000265 (n + 1)).toNat

end

end A336652.P988760373942861302

namespace A336652

/-- `A204455(n+1)*A335341(A000265(n+1))` -/
def P988760373942861302.Spec : Prop :=
  ∀ n, P988760373942861302.a n = A336652 (n + 1)

end A336652

/-! ## A336652.P8602770289797289443

`A000203(A336651(n+1))*A204455(n+1)`
-/

namespace A336652.P8602770289797289443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A336651 (n + 1)).toNat * A204455 (n + 1)

end

end A336652.P8602770289797289443

namespace A336652

/-- `A000203(A336651(n+1))*A204455(n+1)` -/
def P8602770289797289443.Spec : Prop :=
  ∀ n, P8602770289797289443.a n = A336652 (n + 1)

end A336652

/-! ## A336652.P9296975338535093941

`A057723(n+1)/A057723(A006519(n+1))`
-/

namespace A336652.P9296975338535093941
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057723 (n + 1) : ℚ) / (A057723 (A006519 (n + 1)).toNat : ℚ)

end

end A336652.P9296975338535093941

namespace A336652

/-- `A057723(n+1)/A057723(A006519(n+1))` -/
def P9296975338535093941.Spec : Prop :=
  ∀ n, P9296975338535093941.a n = (A336652 (n + 1) : ℚ)

end A336652

/-! ## A336652.P7890034425381777249

`A000593(2*A336651(n+1))*A204455(n+1)`
-/

namespace A336652.P7890034425381777249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (2 * A336651 (n + 1)).toNat * A204455 (n + 1)

end

end A336652.P7890034425381777249

namespace A336652

/-- `A000593(2*A336651(n+1))*A204455(n+1)` -/
def P7890034425381777249.Spec : Prop :=
  ∀ n, P7890034425381777249.a n = A336652 (n + 1)

end A336652

/-! ## A336652.P7835259438016380506

`A099985(n+1)/2*A000593(A336651(n+1))`
-/

namespace A336652.P7835259438016380506
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099985 (n + 1) : ℚ) / 2 * (A000593 (A336651 (n + 1)).toNat : ℚ)

end

end A336652.P7835259438016380506

namespace A336652

/-- `A099985(n+1)/2*A000593(A336651(n+1))` -/
def P7835259438016380506.Spec : Prop :=
  ∀ n, P7835259438016380506.a n = (A336652 (n + 1) : ℚ)

end A336652

/-! ## A336652.P12593010865286974393

`A000265(n+1)/A062570(n+1)*A384056(n+1)`
-/

namespace A336652.P12593010865286974393
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000265 (n + 1) : ℚ) / (A062570 (n + 1) : ℚ) * (A384056 (n + 1) : ℚ)

end

end A336652.P12593010865286974393

namespace A336652

/-- `A000265(n+1)/A062570(n+1)*A384056(n+1)` -/
def P12593010865286974393.Spec : Prop :=
  ∀ n, P12593010865286974393.a n = (A336652 (n + 1) : ℚ)

end A336652

/-! ## A336652.P8526354887135577774

`A000265(n+1)*A336649(n+1)/A336651(n+1)`
-/

namespace A336652.P8526354887135577774
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000265 (n + 1) * A336649 (n + 1) : ℚ) / (A336651 (n + 1) : ℚ)

end

end A336652.P8526354887135577774

namespace A336652

/-- `A000265(n+1)*A336649(n+1)/A336651(n+1)` -/
def P8526354887135577774.Spec : Prop :=
  ∀ n, P8526354887135577774.a n = (A336652 (n + 1) : ℚ)

end A336652

/-!
# A336653: First differences of A271215.

The programs for A336653, there is no canonical definition to state claims against.
-/

/-! ## A336653.P3038535647362588622

`A271215(n+1)-A271215(n)`
-/

namespace A336653.P3038535647362588622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271215 (n + 1) - A271215 n

end

end A336653.P3038535647362588622

/-! ## A336653.P687936521423515609

`Δ[A271215(n)]`
-/

namespace A336653.P687936521423515609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271215 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A336653.P687936521423515609

/-! ## A336653.P10307256294641158161

`Δ[(A278990(n)+A271218(n))/2]`
-/

namespace A336653.P10307256294641158161
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A278990 n + A271218 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A336653.P10307256294641158161

/-!
# A336654: Numbers k such that lambda(k) is squarefree, where lambda is the Carmichael lambda function (A002322).

The programs for A336654, there is no canonical definition to state claims against.
-/

/-! ## A336654.P16291345869640751819

`eq[0, A056170(A002322(n+1))]+1`
-/

namespace A336654.P16291345869640751819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (A002322 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A336654.P16291345869640751819

/-! ## A336654.P12119175634907128664

`eq[1, A003557(A002322(1+n))]+1`
-/

namespace A336654.P12119175634907128664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (A002322 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A336654.P12119175634907128664

/-! ## A336654.P8433344493853765210

`eq[1, A005361(A263027(n+1)-1)]+1`
-/

namespace A336654.P8433344493853765210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (A263027 (n + 1) - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A336654.P8433344493853765210

/-! ## A336654.P10920873901191755616

`eq[1, A162510(A263027(n+1)-1)]+1`
-/

namespace A336654.P10920873901191755616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162510 (A263027 (n + 1) - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A336654.P10920873901191755616

/-! ## A336654.P17541453270725344354

`eq[A002322(n+1), A080400(n+1)]+1`
-/

namespace A336654.P17541453270725344354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002322 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080400 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A336654.P17541453270725344354

/-! ## A336654.P12891644438268516829

`eq[A002322(n+1), A007947(A011773(n+1))]+1`
-/

namespace A336654.P12891644438268516829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002322 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A011773 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A336654.P12891644438268516829

/-! ## A336654.P9415463043056536155

`eq[A003557(A000010(n+1)), A034380(n+1)]+1`
-/

namespace A336654.P9415463043056536155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (A000010 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034380 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A336654.P9415463043056536155

/-! ## A336654.P15739800639693352928

`record[(n+1)/A239062(A134198(n+1)-A051903(n+1))]`
-/

namespace A336654.P15739800639693352928
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A239062 (A134198 (n + 1) - A051903 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336654.P15739800639693352928

/-!
# A336655: Odd numbers k such that the multiplicative order of 2 modulo k is squarefree.

The programs for A336655, there is no canonical definition to state claims against.
-/

/-! ## A336655.P1111500168817025056

`record[lcm(2*n+1, A008683(A055388(n+1)))]`
-/

namespace A336655.P1111500168817025056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 * n + 1 : ℤ) (A008683 (A055388 (n + 1)).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336655.P1111500168817025056

/-! ## A336655.P1769024583749710242

`A005408(eq[1, A078461(A053447(n))])`
-/

namespace A336655.P1769024583749710242
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078461 (A053447 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A336655.P1769024583749710242

/-! ## A336655.P1950951923400497383

`record[A005408(n)/A072411(A002326(n))]`
-/

namespace A336655.P1950951923400497383
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005408 n : ℚ) / (A072411 (A002326 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336655.P1950951923400497383

/-! ## A336655.P17943187568613241814

`record[A000265(n+1)*A008966(A007733(n+1))]`
-/

namespace A336655.P17943187568613241814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (n + 1) * A008966 (A007733 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336655.P17943187568613241814

/-! ## A336655.P14209877487829095524

`record[A008966(A054703(n+1))*A132740(n+1)]`
-/

namespace A336655.P14209877487829095524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (A054703 (n + 1)).toNat * A132740 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336655.P14209877487829095524

/-! ## A336655.P10897104599557312027

`record[A000265(n+1)/A003557(A054703(n+1))]`
-/

namespace A336655.P10897104599557312027
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000265 (n + 1) : ℚ) / (A003557 (A054703 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336655.P10897104599557312027

/-! ## A336655.P15545095025823533713

`record[A132740(n+1)/A000188(A007733(n+1))]`
-/

namespace A336655.P15545095025823533713
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132740 (n + 1) : ℚ) / (A000188 (A007733 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336655.P15545095025823533713

/-!
# A336656: Numbers k not divisible by 3 such that the multiplicative order of 3 modulo k is squarefree.

The programs for A336656, there is no canonical definition to state claims against.
-/

/-! ## A336656.P3113000953974682953

`record[A001651(n+1)/A003557(A053446(n+1))]`
-/

namespace A336656.P3113000953974682953
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001651 (n + 1) : ℚ) / (A003557 (A053446 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336656.P3113000953974682953

/-! ## A336656.P11732017179435876499

`record[A008966(A007734(n+1))*A038502(n+1)]`
-/

namespace A336656.P11732017179435876499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (A007734 (n + 1)).toNat * A038502 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336656.P11732017179435876499

/-! ## A336656.P16439461559267972140

`lt[A026465(A157210(n)), A088424(n+1)]`
-/

namespace A336656.P16439461559267972140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026465 (A157210 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088424 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A336656.P16439461559267972140

/-!
# A336657: Numbers k such that 2^k - 1 is divisible by the sum of the distinct primes dividing k (A008472).

The programs for A336657, there is no canonical definition to state claims against.
-/

/-! ## A336657.P5490707456716899017

`eq[4, A005811(ceil(3*(n/2)²))]`
-/

namespace A336657.P5490707456716899017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 ⌈3 * ((n : ℚ) / 2) ^ 2⌉.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A336657.P5490707456716899017

/-! ## A336657.P913736403182735113

`eq[5, A088748((n%2+3)*(n/2)²)]`
-/

namespace A336657.P913736403182735113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088748 (SequenceMachineLib.roundAway (((n % 2 + 3 : ℕ) : ℚ) * ((n : ℚ) / 2) ^ 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A336657.P913736403182735113

/-! ## A336657.P4600039870541978096

`eq[5, A276273(A061925(n))]`
-/

namespace A336657.P4600039870541978096
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276273 (A061925 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A336657.P4600039870541978096

/-! ## A336657.P14164190751369330079

`eq[A005811(A077043(n)), A010702(2*n+3)]`
-/

namespace A336657.P14164190751369330079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (A077043 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010702 (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A336657.P14164190751369330079

/-!
# A336658: Numbers k such that k and k+1 both have the prime signature (2,1,1,1) (A189982).

The programs for A336658, there is no canonical definition to state claims against.
-/

/-! ## A336658.P10514667852853948661

`∩[A140078(n+1), A274362(n+1)]`
-/

namespace A336658.P10514667852853948661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140078 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274362 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336658.P10514667852853948661

/-! ## A336658.P4893762672400384606

`∩[A274362(n+1), A321504(n+1)]`
-/

namespace A336658.P4893762672400384606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274362 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321504 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336658.P4893762672400384606

/-!
# A336659: a(n) is the maximal number of 1 X 1 squares in an arrangement of n squares, from 1 X 1 to n X n, where the squares are inside the n X n square.

The programs for A336659, there is no canonical definition to state claims against.
-/

/-! ## A336659.P6475550861190704800

`A238865(n)+A000120(A000588(n))`
-/

namespace A336659.P6475550861190704800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238865 n + A000120 (A000588 n).toNat

end

end A336659.P6475550861190704800

/-!
# A336660: a(n) is the maximal number of 1 X 1 squares in an arrangement of n squares, from 1 X 1 to n X n.

The programs for A336660, there is no canonical definition to state claims against.
-/

/-! ## A336660.P5695076739484997367

`A262502(n)+A029239(n)`
-/

namespace A336660.P5695076739484997367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262502 n + A029239 n

end

end A336660.P5695076739484997367

/-! ## A336660.P5388736986976974432

`∑[xor(A018819(n), A287170(n+1))]`
-/

namespace A336660.P5388736986976974432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A018819 n) (A287170 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A336660.P5388736986976974432

/-! ## A336660.P16535519059218253405

`∑[xor(A018819(n), A086597(2*n+1))]`
-/

namespace A336660.P16535519059218253405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A018819 n) (A086597 (2 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A336660.P16535519059218253405

/-! ## A336660.P16314869905541986420

`∑[xor(A018819(n), A400000(2*n+1))]`
-/

namespace A336660.P16314869905541986420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A018819 n) (A400000 (2 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A336660.P16314869905541986420

/-! ## A336660.P13099793241854964359

`A280799(A377436(3*n+2))+A049809(3*n+1)`
-/

namespace A336660.P13099793241854964359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280799 (A377436 (3 * n + 2)).toNat + A049809 (3 * n + 1)

end

end A336660.P13099793241854964359

/-!
# A336662: Number of n-step self-avoiding walks on the Manhattan lattice with no non-contiguous adjacencies.

The programs for A336662, there is no canonical definition to state claims against.
-/

/-! ## A336662.P11642097070244877368

`A322419(1+n)/2`
-/

namespace A336662.P11642097070244877368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322419 (1 + n) : ℚ) / 2

end

end A336662.P11642097070244877368

/-! ## A336662.P15762836540728131907

`Δ[∑[A322419(n)]/2]`
-/

namespace A336662.P15762836540728131907
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322419 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A336662.P15762836540728131907

/-! ## A336662.P18227532687229917007

`record[A322419(abs(1-n))/2]`
-/

namespace A336662.P18227532687229917007
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322419 |1 - (n : ℤ)|.toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336662.P18227532687229917007

/-! ## A336662.P10750881541388884549

`A040000(n)*A189722(A233583(n+2))`
-/

namespace A336662.P10750881541388884549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A189722 (A233583 (n + 2)).toNat

end

end A336662.P10750881541388884549

/-! ## A336662.P13665937474418449455

`A337353(n+1)/4`
-/

namespace A336662.P13665937474418449455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A337353 (n + 1) : ℚ) / 4

end

end A336662.P13665937474418449455

/-!
# A336663: 2-Carmichael numbers: composite numbers n such that A^{n*(n-1)*(n+1)} = I for every matrix A from the group GL(2,Z/nZ).

The programs for A336663, there is no canonical definition to state claims against.
-/

/-! ## A336663.P7498475006226008115

`A130916(A285953(n+1)+A066016(2*n+5))`
-/

namespace A336663.P7498475006226008115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130916 (A285953 (n + 1) + A066016 (2 * n + 5)).toNat

end

end A336663.P7498475006226008115

/-! ## A336663.P5644285324189364470

`A219556(n+1)-A288858(A219557(n))`
-/

namespace A336663.P5644285324189364470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219556 (n + 1) - A288858 (A219557 n).toNat

end

end A336663.P5644285324189364470

/-! ## A336663.P7358005391092632450

`A326692(lt[A326670(n+1), A326730(n)])`
-/

namespace A336663.P7358005391092632450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326670 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326730 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326692 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A336663.P7358005391092632450

/-! ## A336663.P1342791485357064930

`eq[A069584(n+1), A104521(A243071(n+1))]`
-/

namespace A336663.P1342791485357064930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069584 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104521 (A243071 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A336663.P1342791485357064930

/-!
# A336664: Number of distinct divisors d of n with the property that d = (the number of nonnegative bases m < n such that m^k == m (mod n))/(the number of nonnegative bases m < n such that -m^k == m (mod n)) for some nonnegative k.

The programs for A336664, there is no canonical definition to state claims against.
-/

/-! ## A336664.P13056984397984924556

`A001221(A331188(n+1)*A334101(n+1))`
-/

namespace A336664.P13056984397984924556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A331188 (n + 1) * A334101 (n + 1)).toNat

end

end A336664.P13056984397984924556

/-! ## A336664.P4537446541664143494

`A331596(A241909(2*(n+1)))+floor(atan(n))`
-/

namespace A336664.P4537446541664143494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331596 (A241909 (2 * (n + 1))).toNat + ⌊Real.arctan (n : ℝ)⌋

end

end A336664.P4537446541664143494

/-! ## A336664.P1617743299567173756

`A014673(A122111(n+1)*A288469(n+1))`
-/

namespace A336664.P1617743299567173756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 (A122111 (n + 1) * A288469 (n + 1)).toNat

end

end A336664.P1617743299567173756

/-!
# A336665: a(n) = (n!)^2 * [x^n] 1 / BesselJ(0,2*sqrt(x))^n.

The programs for A336665, there is no canonical definition to state claims against.
-/

/-! ## A336665.P13464711878643781388

`A340986(∑[4*n])`
-/

namespace A336665.P13464711878643781388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340986 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A336665.P13464711878643781388

/-!
# A336668: Numbers with decimal expansion d_1, ..., d_w such that d_k = d*_{k + d_k} for k = 1..w where d* is the w-periodic sequence with initial terms d_1, ..., d_w.

The programs for A336668, there is no canonical definition to state claims against.
-/

/-! ## A336668.P9279631330396173702

`eq[n, A348179(n)]`
-/

namespace A336668.P9279631330396173702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348179 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A336668.P9279631330396173702

/-! ## A336668.P2858601874895499796

`eq[n, A349422(n)]`
-/

namespace A336668.P2858601874895499796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349422 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A336668.P2858601874895499796

/-! ## A336668.P10573862011752802084

`lt[A226158(A065031(n)), A321538(n)]`
-/

namespace A336668.P10573862011752802084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226158 (A065031 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321538 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A336668.P10573862011752802084

/-! ## A336668.P11250863506791367560

`eq[1, A031182(A103181(n)*A139337(n))]`
-/

namespace A336668.P11250863506791367560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031182 (A103181 n * A139337 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A336668.P11250863506791367560

/-! ## A336668.P11428671516793326090

`eq[A122458(n), A122458(A329200(n))]`
-/

namespace A336668.P11428671516793326090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122458 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122458 (A329200 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A336668.P11428671516793326090

/-!
# A336671: Unitary barely 3-abundant: numbers m such that 3 < usigma(m)/m < usigma(k)/k for all numbers k < m, where usigma is the sum of unitary divisors function (A034448).

The programs for A336671, there is no canonical definition to state claims against.
-/

/-! ## A336671.P8387092388468665728

`2*A335052(n+1)`
-/

namespace A336671.P8387092388468665728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A335052 (n + 1)

end

end A336671.P8387092388468665728

/-! ## A336671.P3581972924209204008

`lcm(2, A335052(A000027(n+1)))`
-/

namespace A336671.P3581972924209204008
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A335052 (A000027 (n + 1)).toNat)

end

end A336671.P3581972924209204008

/-! ## A336671.P13291952482285548567

`lcm(A010696(n), A335052(n+1))`
-/

namespace A336671.P13291952482285548567
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010696 n) (A335052 (n + 1))

end

end A336671.P13291952482285548567

/-! ## A336671.P12235693965712288555

`A335052(n+1)+A335052(Δ[n²]-n)`
-/

namespace A336671.P12235693965712288555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335052 (n + 1) + A335052 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat

end

end A336671.P12235693965712288555

/-! ## A336671.P2199465879942815132

`A335052(A000027(n+1))+A000027(A335052(n+1))`
-/

namespace A336671.P2199465879942815132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335052 (A000027 (n + 1)).toNat + A000027 (A335052 (n + 1)).toNat

end

end A336671.P2199465879942815132

/-!
# A336672: Unitary barely 3-deficient numbers: numbers m such that usigma(k)/k < usigma(m)/m < 3 for all numbers k < m, where usigma is the sum of unitary divisors function (A034448).

The programs for A336672, there is no canonical definition to state claims against.
-/

/-! ## A336672.P16250289180617166829

`∏{p}[A331665(n+1)*A331680(2*n+1), #]`
-/

namespace A336672.P16250289180617166829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331665 (n + 1) * A331680 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A336672.P16250289180617166829

/-! ## A336672.P155027569890249771

`A114629(A088518(n))+A002110(n)`
-/

namespace A336672.P155027569890249771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114629 (A088518 n).toNat + A002110 n

end

end A336672.P155027569890249771

/-!
# A336674: Number of positive terms of the Okounkov-Olshanski formula for the number of standard tableaux of skew shape (n+3,n+2,...,1)/(n-1,n-2,...,1).

The programs for A336674, there is no canonical definition to state claims against.
-/

/-! ## A336674.P15107032830603020364

`A102487(floor((2*n)^n/4)+2)`
-/

namespace A336674.P15107032830603020364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102487 (⌊((2 * n) ^ n : ℚ) / 4⌋ + 2).toNat

end

end A336674.P15107032830603020364

/-!
# A336675: Number of paths of length n starting at initial node of the path graph P_10.

The programs for A336675, the canonical program `A336675.P15240596404034707535` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336675 has offset 0).

The definition of A336675 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336675.P1437368345075686675

`ogf((1-3x^2+x^4)/(1-x-4x^2+3x^3+3x^4-x^5))`
-/

namespace A336675.P1437368345075686675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -3, 0, 1] [1, -1, -4, 3, 3, -1] n

end

end A336675.P1437368345075686675

namespace A336675

/-- `ogf((1-3x^2+x^4)/(1-x-4x^2+3x^3+3x^4-x^5))` -/
def P1437368345075686675.Spec : Prop :=
  ∀ n, P1437368345075686675.a n = A336675 n

/-- Found by the tactic `generating_function`. -/
theorem P1437368345075686675.correct : P1437368345075686675.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A336675, Nat.add_sub_cancel, A336675.P1437368345075686675.a, A336675.P15240596404034707535.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A336675

/-! ## A336675.P15240596404034707535

`a(n-1)+4*a(n-2)-3*a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=6`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A336675

/-- `a(n-1)+4*a(n-2)-3*a(n-3)-3*a(n-4)+a(n-5)` -/
def P15240596404034707535.Spec : Prop :=
  ∀ n, P15240596404034707535.a n = A336675 n

theorem P15240596404034707535.correct : P15240596404034707535.Spec := by
  intro n
  simp only [A336675]

end A336675

/-! ## A336675.P7368230603034576009

`2*A122608(n+2)-A122608(n+4)`
-/

namespace A336675.P7368230603034576009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A122608 (n + 2) - A122608 (n + 4)

end

end A336675.P7368230603034576009

namespace A336675

/-- `2*A122608(n+2)-A122608(n+4)` -/
def P7368230603034576009.Spec : Prop :=
  ∀ n, P7368230603034576009.a n = A336675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7368230603034576009.correct : P7368230603034576009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336675] [A336675.P7368230603034576009.a, A336675.P15240596404034707535.a] [A122608, A122608.P17699599595434395322.a]

end A336675

/-! ## A336675.P18262704463464029564

`A153360(n+1)-A090994(n+1)`
-/

namespace A336675.P18262704463464029564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153360 (n + 1) - A090994 (n + 1)

end

end A336675.P18262704463464029564

namespace A336675

/-- `A153360(n+1)-A090994(n+1)` -/
def P18262704463464029564.Spec : Prop :=
  ∀ n, P18262704463464029564.a n = A336675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18262704463464029564.correct : P18262704463464029564.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336675] [A336675.P18262704463464029564.a, A336675.P15240596404034707535.a] [A090994, A090994.P2804514858316128109.a, A153360, A153360.P9513654755468399864.a]

end A336675

/-! ## A336675.P11257371032307952896

`A068914(A167499(n+8)+4)`
-/

namespace A336675.P11257371032307952896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068914 (A167499 (n + 8) + 4).toNat

end

end A336675.P11257371032307952896

namespace A336675

/-- `A068914(A167499(n+8)+4)` -/
def P11257371032307952896.Spec : Prop :=
  ∀ n, P11257371032307952896.a n = A336675 n

end A336675

/-! ## A336675.P2899088795987375684

`A223968(floor(n²/2)+n)`
-/

namespace A336675.P2899088795987375684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223968 (⌊(n ^ 2 : ℚ) / 2⌋ + (n : ℤ)).toNat

end

end A336675.P2899088795987375684

namespace A336675

/-- `A223968(floor(n²/2)+n)` -/
def P2899088795987375684.Spec : Prop :=
  ∀ n, P2899088795987375684.a n = A336675 n

end A336675

/-!
# A336676: Irregular triangle read by rows: T(n, k) is the number of self-conjugate partitions of n into exactly k parts, for n >= 0 and 2*k - 1 <= n <= k^2.

The programs for A336676, there is no canonical definition to state claims against.
-/

/-! ## A336676.P13122421610230642814

`A080764(A077169(n)+A049598(n))`
-/

namespace A336676.P13122421610230642814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080764 (A077169 n + A049598 n).toNat

end

end A336676.P13122421610230642814

/-! ## A336676.P16932516844815701734

`A079559(A079559(2*n+3)*A196641(n+2))`
-/

namespace A336676.P16932516844815701734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079559 (A079559 (2 * n + 3) * A196641 (n + 2)).toNat

end

end A336676.P16932516844815701734

/-! ## A336676.P207476424810030411

`A344880(2*A095728(n+1)²)`
-/

namespace A336676.P207476424810030411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344880 (2 * A095728 (n + 1) ^ 2).toNat

end

end A336676.P207476424810030411

/-! ## A336676.P2288792872918332155

`A326815(A291941(n+1))`
-/

namespace A336676.P2288792872918332155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326815 (A291941 (n + 1)).toNat

end

end A336676.P2288792872918332155

/-! ## A336676.P6298994868853813107

`A286064(A299427(n))`
-/

namespace A336676.P6298994868853813107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286064 (A299427 n).toNat

end

end A336676.P6298994868853813107

/-!
# A336678: Number of paths of length n starting at initial node of the path graph P_11.

The programs for A336678, the canonical program `A336678.P4291911260104477670` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336678 has offset 0).

The definition of A336678 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336678.P4291911260104477670

`ogf((1+x-4x^2-3x^3+3x^4+x^5)/(1-6x^2+9x^4-2x^6))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A336678

/-- `ogf((1+x-4x^2-3x^3+3x^4+x^5)/(1-6x^2+9x^4-2x^6))` -/
def P4291911260104477670.Spec : Prop :=
  ∀ n, P4291911260104477670.a n = A336678 n

theorem P4291911260104477670.correct : P4291911260104477670.Spec := by
  intro n
  simp only [A336678]

end A336678

/-! ## A336678.P4383231659580529622

`A087944(A110654(n))/A000034(n)`
-/

namespace A336678.P4383231659580529622
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087944 (A110654 n).toNat : ℚ) / (A000034 n : ℚ)

end

end A336678.P4383231659580529622

namespace A336678

/-- `A087944(A110654(n))/A000034(n)` -/
def P4383231659580529622.Spec : Prop :=
  ∀ n, P4383231659580529622.a n = (A336678 n : ℚ)

end A336678

/-! ## A336678.P15565902041148357449

`A153368(n+1)-A153368(n+2)/2`
-/

namespace A336678.P15565902041148357449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153368 (n + 1) : ℚ) - (A153368 (n + 2) : ℚ) / 2

end

end A336678.P15565902041148357449

namespace A336678

/-- `A153368(n+1)-A153368(n+2)/2` -/
def P15565902041148357449.Spec : Prop :=
  ∀ n, P15565902041148357449.a n = (A336678 n : ℚ)

end A336678

/-! ## A336678.P15132528575631122408

`A214846(A194274(n))`
-/

namespace A336678.P15132528575631122408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214846 (A194274 n).toNat

end

end A336678.P15132528575631122408

namespace A336678

/-- `A214846(A194274(n))` -/
def P15132528575631122408.Spec : Prop :=
  ∀ n, P15132528575631122408.a n = A336678 n

end A336678

/-! ## A336678.P4138248615651351792

`A068914(A000096(n+9)+11)`
-/

namespace A336678.P4138248615651351792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068914 (A000096 (n + 9) + 11).toNat

end

end A336678.P4138248615651351792

namespace A336678

/-- `A068914(A000096(n+9)+11)` -/
def P4138248615651351792.Spec : Prop :=
  ∀ n, P4138248615651351792.a n = A336678 n

end A336678

/-!
# A336679: Odd exponential abundant numbers whose exponential abundancy is closer to 2 than that of any smaller odd exponential abundant number.

The programs for A336679, there is no canonical definition to state claims against.
-/

/-! ## A336679.P11029862886455039113

`A335052(A043317(n+1))²`
-/

namespace A336679.P11029862886455039113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335052 (A043317 (n + 1)).toNat ^ 2

end

end A336679.P11029862886455039113

/-! ## A336679.P4146709271206635624

`A335052(A044914(n+1))²`
-/

namespace A336679.P4146709271206635624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335052 (A044914 (n + 1)).toNat ^ 2

end

end A336679.P4146709271206635624

/-! ## A336679.P10092802073715413149

`record[A335052(A289236(n+1))²]`
-/

namespace A336679.P10092802073715413149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335052 (A289236 (n + 1)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336679.P10092802073715413149

/-! ## A336679.P5824752926277577502

`record[A335052(A032436(n+3))²]`
-/

namespace A336679.P5824752926277577502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335052 (A032436 (n + 3)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336679.P5824752926277577502

/-! ## A336679.P17657777931248373137

`((A336671(n+1)/2)%A234671(n+1))²`
-/

namespace A336679.P17657777931248373137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A336671 (n + 1) : ℚ) / 2)) (A234671 (n + 1)) ^ 2

end

end A336679.P17657777931248373137

/-!
# A336680: Exponential admirable numbers: numbers k such that there is a proper exponential divisor d of k such that esigma(k) - 2*d = 2*k, where esigma is the sum of exponential divisors function (A051377).

The programs for A336680, there is no canonical definition to state claims against.
-/

/-! ## A336680.P4067597143214722494

`A129575(A188372(n+1)+A029576(n))`
-/

namespace A336680.P4067597143214722494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129575 (A188372 (n + 1) + A029576 n).toNat

end

end A336680.P4067597143214722494

/-!
# A336682: a(n) is the number of iterations needed to reach a fixed point starting with n and repeatedly applying f(x) = x - (the product of the digits of x).

The programs for A336682, there is no canonical definition to state claims against.
-/

/-! ## A336682.P16351298186554294982

`A055640(A079475(n)%A141214(n))`
-/

namespace A336682.P16351298186554294982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055640 (Int.tmod (A079475 n) (A141214 n)).toNat

end

end A336682.P16351298186554294982

/-! ## A336682.P13237644925515254436

`A327127((n-∑{digits}[n, #])^∏{digits}[n, ceil(#/9)])`
-/

namespace A336682.P13237644925515254436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327127 (SequenceMachineLib.roundAway (((n : ℤ) - ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum : ℕ) : ℤ) : ℚ) ^ (((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => ⌈(x : ℚ) / 9⌉).prod : ℤ))).toNat

end

end A336682.P13237644925515254436

/-! ## A336682.P13960936052350589789

`A004426(A136400(n)^A132272(n))`
-/

namespace A336682.P13960936052350589789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004426 (SequenceMachineLib.roundAway ((A136400 n : ℚ) ^ (A132272 n : ℤ))).toNat

end

end A336682.P13960936052350589789

/-!
# A336683: Sum of 2^k for all residues k found in the Fibonacci sequence mod n.

The programs for A336683, there is no canonical definition to state claims against.
-/

/-! ## A336683.P1152596614153028844

`2^(n+1)-A327564(A292236(n))`
-/

namespace A336683.P1152596614153028844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A327564 (A292236 (n + 10)).toNat

end

end A336683.P1152596614153028844

/-! ## A336683.P6179053419982169812

`2^(n+1)-A327564(A292235(n+9))`
-/

namespace A336683.P6179053419982169812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A327564 (A292235 (n + 9)).toNat

end

end A336683.P6179053419982169812

/-! ## A336683.P15235172072921130167

`A000079(n+1)-A368329(A099152(n))`
-/

namespace A336683.P15235172072921130167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) - A368329 (A099152 n).toNat

end

end A336683.P15235172072921130167

/-! ## A336683.P15716767082858550163

`or(A000041(2*n), A080098(A115086(n)))`
-/

namespace A336683.P15716767082858550163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000041 (2 * n)) (A080098 (A115086 n).toNat)

end

end A336683.P15716767082858550163

/-!
# A336684: Irregular triangle in which row n lists residues k found in the sequence Lucas(i) mod n.

The programs for A336684, there is no canonical definition to state claims against.
-/

/-! ## A336684.P6909510153428848417

`A002262(lt[A291302(n+1), A324653(n+2)])`
-/

namespace A336684.P6909510153428848417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291302 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324653 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A336684.P6909510153428848417

/-! ## A336684.P14261267881323121646

`col(comp[A119715(A002808(n+1))])`
-/

namespace A336684.P14261267881323121646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119715 (A002808 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A336684.P14261267881323121646

/-! ## A336684.P6738943123956083816

`col(comp[A238206(A278785(n+1))])`
-/

namespace A336684.P6738943123956083816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238206 (A278785 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A336684.P6738943123956083816

/-! ## A336684.P12934334204465455609

`col(comp[A245355(A038492(n+1))])`
-/

namespace A336684.P12934334204465455609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245355 (A038492 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A336684.P12934334204465455609

/-! ## A336684.P15072499015512803935

`col(comp[A349905(A286781(3*n+4))])`
-/

namespace A336684.P15072499015512803935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349905 (A286781 (3 * n + 4)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A336684.P15072499015512803935

/-!
# A336685: Sum of 2^k for residue k in among Lucas numbers mod n.

The programs for A336685, there is no canonical definition to state claims against.
-/

/-! ## A336685.P4096742645594188757

`A000079(n+1)-A174726(A099070(n+1))`
-/

namespace A336685.P4096742645594188757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) - A174726 (A099070 (n + 1)).toNat

end

end A336685.P4096742645594188757

/-! ## A336685.P5460912567918188443

`∑[2^n]-A096196(A096206(n))`
-/

namespace A336685.P5460912567918188443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A096196 (A096206 n).toNat

end

end A336685.P5460912567918188443

/-! ## A336685.P5501558878138549432

`A265705(A071797(2*n+5)+4^n)`
-/

namespace A336685.P5501558878138549432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265705 (A071797 (2 * n + 5) + (4 ^ n : ℤ)).toNat

end

end A336685.P5501558878138549432

/-!
# A336687: Numbers m such that tau(sigma(m)) and sigma(tau(m)) both divide m, where tau(m) is the number of divisors function (A000005) and sigma(m) is the sum of divisors function (A000203).

The programs for A336687, there is no canonical definition to state claims against.
-/

/-! ## A336687.P8293738303697409828

`∩[A336612(n+1), A336613(n+1)]`
-/

namespace A336687.P8293738303697409828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336612 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336613 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336687.P8293738303697409828

/-! ## A336687.P15792346877987703970

`∩[eq[0, (n+1)%A062069(n+1)]+1, A336613(n+1)]`
-/

namespace A336687.P15792346877987703970
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A062069 (n + 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336613 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A336687.P15792346877987703970

/-!
# A336688: Primes p such that the Wendt determinant A048954(p) has prime factors less than p.

The programs for A336688, there is no canonical definition to state claims against.
-/

/-! ## A336688.P18430683132960071445

`record[A039634(A004136(n+2))]`
-/

namespace A336688.P18430683132960071445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039634 (A004136 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A336688.P18430683132960071445

/-! ## A336688.P4961964527297205307

`∩[A215809(n+1), A003424(n+1)]`
-/

namespace A336688.P4961964527297205307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215809 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003424 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336688.P4961964527297205307

/-!
# A336689: Composite numbers k such that the decimal expansion of ((1/2^((k-1)/2))+1)/k or ((1/2^((k-1)/2))-1)/k is finite.

The programs for A336689, there is no canonical definition to state claims against.
-/

/-! ## A336689.P13093796049513264724

`∩[A063213(n+1), A334834(n+1)]`
-/

namespace A336689.P13093796049513264724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063213 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334834 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336689.P13093796049513264724

/-! ## A336689.P13304318612060912505

`∩[A187715(n+1), A334834(n+1)]`
-/

namespace A336689.P13304318612060912505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187715 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334834 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336689.P13304318612060912505

/-! ## A336689.P9099640935273720643

`∩[A305409(n+1), A334834(n+1)]`
-/

namespace A336689.P9099640935273720643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305409 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334834 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A336689.P9099640935273720643

/-!
# A336691: Number of distinct prime factors of 1+sigma(n).

The programs for A336691, the canonical program `A336691.P11129231366609036283` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336691 has offset 1).

The definition of A336691 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336691.P11129231366609036283

`A001221(A088580(n+1))`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A336691

/-- `A001221(A088580(n+1))` -/
def P11129231366609036283.Spec : Prop :=
  ∀ n, P11129231366609036283.a n = A336691 (n + 1)

theorem P11129231366609036283.correct : P11129231366609036283.Spec := by
  intro n
  simp only [A336691, Nat.add_sub_cancel]

end A336691

/-! ## A336691.P6796184293910107301

`A001221(1+A000203(n+1))`
-/

namespace A336691.P6796184293910107301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (1 + A000203 (n + 1)).toNat

end

end A336691.P6796184293910107301

namespace A336691

/-- `A001221(1+A000203(n+1))` -/
def P6796184293910107301.Spec : Prop :=
  ∀ n, P6796184293910107301.a n = A336691 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6796184293910107301.correct : P6796184293910107301.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336691] [A336691.P6796184293910107301.a, A336691.P11129231366609036283.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A088580, A088580.P3089093194242277422.a]

end A336691

/-! ## A336691.P11841636969606856109

`∑{e}[∏{p}[1+∑{d}[1+n, #], #], #]`
-/

namespace A336691.P11841636969606856109
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A336691.P11841636969606856109

namespace A336691

/-- `∑{e}[∏{p}[1+∑{d}[1+n, #], #], #]` -/
def P11841636969606856109.Spec : Prop :=
  ∀ n, (P11841636969606856109.a n : ℤ) = A336691 (n + 1)

end A336691

/-! ## A336691.P5198562840255767795

`∑{p}[1+∑{d}[n+1, #], ceil(1/#)]`
-/

namespace A336691.P5198562840255767795
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (p : ℚ)⌉

end

end A336691.P5198562840255767795

namespace A336691

/-- `∑{p}[1+∑{d}[n+1, #], ceil(1/#)]` -/
def P5198562840255767795.Spec : Prop :=
  ∀ n, P5198562840255767795.a n = A336691 (n + 1)

end A336691

/-! ## A336691.P14334657481780977211

`A001221(1+∑{d}[1+n, #])`
-/

namespace A336691.P14334657481780977211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (1 + ∑ d ∈ Nat.divisors (f1 n), d)

end

end A336691.P14334657481780977211

namespace A336691

/-- `A001221(1+∑{d}[1+n, #])` -/
def P14334657481780977211.Spec : Prop :=
  ∀ n, P14334657481780977211.a n = A336691 (n + 1)

end A336691

/-! ## A336691.P4511617110039939913

`∑{e}[∏{p}[A088580(n+1), #], #]`
-/

namespace A336691.P4511617110039939913
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A336691.P4511617110039939913

namespace A336691

/-- `∑{e}[∏{p}[A088580(n+1), #], #]` -/
def P4511617110039939913.Spec : Prop :=
  ∀ n, (P4511617110039939913.a n : ℤ) = A336691 (n + 1)

end A336691

/-! ## A336691.P12711477394933127543

`∑{e}[∏{p}[1+Δ[A160664(n)], #], #]`
-/

namespace A336691.P12711477394933127543
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (f3 (n + 1) - f3 n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A336691.P12711477394933127543

namespace A336691

/-- `∑{e}[∏{p}[1+Δ[A160664(n)], #], #]` -/
def P12711477394933127543.Spec : Prop :=
  ∀ n, (P12711477394933127543.a n : ℤ) = A336691 (n + 1)

end A336691

/-! ## A336691.P14394579821107613974

`∑{d}[1+∑{d}[1+n, #], A010051(#)]`
-/

namespace A336691.P14394579821107613974
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010051 d

end

end A336691.P14394579821107613974

namespace A336691

/-- `∑{d}[1+∑{d}[1+n, #], A010051(#)]` -/
def P14394579821107613974.Spec : Prop :=
  ∀ n, P14394579821107613974.a n = A336691 (n + 1)

end A336691

/-! ## A336691.P11708229283747422764

`A001222(∏{p}[1+∑{d}[n+1, #], #])`
-/

namespace A336691.P11708229283747422764
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A336691.P11708229283747422764

namespace A336691

/-- `A001222(∏{p}[1+∑{d}[n+1, #], #])` -/
def P11708229283747422764.Spec : Prop :=
  ∀ n, P11708229283747422764.a n = A336691 (n + 1)

end A336691

/-! ## A336691.P17448513360494132647

`∑{p}[A000203(n+1)+1, ceil(1/#)]`
-/

namespace A336691.P17448513360494132647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, ⌈1 / (p : ℚ)⌉

end

end A336691.P17448513360494132647

namespace A336691

/-- `∑{p}[A000203(n+1)+1, ceil(1/#)]` -/
def P17448513360494132647.Spec : Prop :=
  ∀ n, P17448513360494132647.a n = A336691 (n + 1)

end A336691

/-! ## A336691.P187433236799770815

`∑{p}[A088580(n+1), A001222(#)]`
-/

namespace A336691.P187433236799770815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 p

end

end A336691.P187433236799770815

namespace A336691

/-- `∑{p}[A088580(n+1), A001222(#)]` -/
def P187433236799770815.Spec : Prop :=
  ∀ n, P187433236799770815.a n = A336691 (n + 1)

end A336691

/-! ## A336691.P15866833858129267845

`∑{e}[A000203(n+1)+1, A318886(#)!]`
-/

namespace A336691.P15866833858129267845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorial (A318886 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A336691.P15866833858129267845

namespace A336691

/-- `∑{e}[A000203(n+1)+1, A318886(#)!]` -/
def P15866833858129267845.Spec : Prop :=
  ∀ n, (P15866833858129267845.a n : ℤ) = A336691 (n + 1)

end A336691

/-! ## A336691.P8451832267933787711

`A087802(A000203(n+1)+1)`
-/

namespace A336691.P8451832267933787711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087802 (A000203 (n + 1) + 1).toNat

end

end A336691.P8451832267933787711

namespace A336691

/-- `A087802(A000203(n+1)+1)` -/
def P8451832267933787711.Spec : Prop :=
  ∀ n, P8451832267933787711.a n = A336691 (n + 1)

end A336691

/-!
# A336692: Binary weight of 1+sigma(n).

The programs for A336692, the canonical program `A336692.P11287356934966048330` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336692 has offset 1).

The definition of A336692 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336692.P11287356934966048330

`A000120(A088580(n+1))`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A336692

/-- `A000120(A088580(n+1))` -/
def P11287356934966048330.Spec : Prop :=
  ∀ n, P11287356934966048330.a n = A336692 (n + 1)

theorem P11287356934966048330.correct : P11287356934966048330.Spec := by
  intro n
  simp only [A336692, Nat.add_sub_cancel]

end A336692

/-! ## A336692.P2596026595725902581

`A000120(A332459(n+1))`
-/

namespace A336692.P2596026595725902581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A332459 (n + 1)).toNat

end

end A336692.P2596026595725902581

namespace A336692

/-- `A000120(A332459(n+1))` -/
def P2596026595725902581.Spec : Prop :=
  ∀ n, P2596026595725902581.a n = A336692 (n + 1)

end A336692

/-! ## A336692.P16086571186466282704

`A000120(1+A000203(n+1))`
-/

namespace A336692.P16086571186466282704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (1 + A000203 (n + 1)).toNat

end

end A336692.P16086571186466282704

namespace A336692

/-- `A000120(1+A000203(n+1))` -/
def P16086571186466282704.Spec : Prop :=
  ∀ n, P16086571186466282704.a n = A336692 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16086571186466282704.correct : P16086571186466282704.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336692] [A336692.P16086571186466282704.a, A336692.P11287356934966048330.a] [A000120, A000120.P2816527436160941581.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A088580, A088580.P3089093194242277422.a, A005187, A005187.P3874015513960485494.a]

end A336692

/-! ## A336692.P2372677521846089098

`val(A001316(1+∑{d}[n+1, #]), 2)`
-/

namespace A336692.P2372677521846089098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A001316 (1 + ∑ d ∈ Nat.divisors (f1 n), d)).toNat 2

end

end A336692.P2372677521846089098

namespace A336692

/-- `val(A001316(1+∑{d}[n+1, #]), 2)` -/
def P2372677521846089098.Spec : Prop :=
  ∀ n, (P2372677521846089098.a n : ℤ) = A336692 (n + 1)

end A336692

/-! ## A336692.P15147226400578813702

`A001222(A001316(A000203(n+1)+1))`
-/

namespace A336692.P15147226400578813702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A001316 (A000203 (n + 1) + 1).toNat).toNat

end

end A336692.P15147226400578813702

namespace A336692

/-- `A001222(A001316(A000203(n+1)+1))` -/
def P15147226400578813702.Spec : Prop :=
  ∀ n, P15147226400578813702.a n = A336692 (n + 1)

end A336692

/-! ## A336692.P2273089569351579022

`A000120(1+∑{d}[1+n, #])`
-/

namespace A336692.P2273089569351579022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (1 + ∑ d ∈ Nat.divisors (f1 n), d)

end

end A336692.P2273089569351579022

namespace A336692

/-- `A000120(1+∑{d}[1+n, #])` -/
def P2273089569351579022.Spec : Prop :=
  ∀ n, P2273089569351579022.a n = A336692 (n + 1)

end A336692

/-! ## A336692.P6029884862941095554

`A048881(∑{d}[n+1, #])+1`
-/

namespace A336692.P6029884862941095554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (∑ d ∈ Nat.divisors (f1 n), d) + 1

end

end A336692.P6029884862941095554

namespace A336692

/-- `A048881(∑{d}[n+1, #])+1` -/
def P6029884862941095554.Spec : Prop :=
  ∀ n, P6029884862941095554.a n = A336692 (n + 1)

end A336692

/-! ## A336692.P15077823284817051286

`val(A246037(1+∑{d}[n+1, #]), 2)`
-/

namespace A336692.P15077823284817051286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A246037 (1 + ∑ d ∈ Nat.divisors (f1 n), d)).toNat 2

end

end A336692.P15077823284817051286

namespace A336692

/-- `val(A246037(1+∑{d}[n+1, #]), 2)` -/
def P15077823284817051286.Spec : Prop :=
  ∀ n, (P15077823284817051286.a n : ℤ) = A336692 (n + 1)

end A336692

/-! ## A336692.P3262140708474584705

`1+∑{d}[n+1, #]-A011371(1+∑{d}[n+1, #])`
-/

namespace A336692.P3262140708474584705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + ∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A011371 (1 + ∑ d ∈ Nat.divisors (f2 n), d)

end

end A336692.P3262140708474584705

namespace A336692

/-- `1+∑{d}[n+1, #]-A011371(1+∑{d}[n+1, #])` -/
def P3262140708474584705.Spec : Prop :=
  ∀ n, P3262140708474584705.a n = A336692 (n + 1)

end A336692

/-! ## A336692.P12292260032752428068

`A063787(A000203(n+1)+2)-1`
-/

namespace A336692.P12292260032752428068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063787 (A000203 (n + 1) + 2).toNat - 1

end

end A336692.P12292260032752428068

namespace A336692

/-- `A063787(A000203(n+1)+2)-1` -/
def P12292260032752428068.Spec : Prop :=
  ∀ n, P12292260032752428068.a n = A336692 (n + 1)

end A336692

/-! ## A336692.P7124748348663492266

`A000005(A048896(A000203(n+1)))`
-/

namespace A336692.P7124748348663492266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A048896 (A000203 (n + 1)).toNat).toNat

end

end A336692.P7124748348663492266

namespace A336692

/-- `A000005(A048896(A000203(n+1)))` -/
def P7124748348663492266.Spec : Prop :=
  ∀ n, P7124748348663492266.a n = A336692 (n + 1)

end A336692

/-!
# A336693: Period of binary representation of 1/(1+sigma(n)).

The programs for A336693, there is no canonical definition to state claims against.
-/

/-! ## A336693.P9404304840235232276

`A007733(A088580(n+1))`
-/

namespace A336693.P9404304840235232276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (A088580 (n + 1)).toNat

end

end A336693.P9404304840235232276

/-! ## A336693.P10187985868516268339

`A007733(A332459(n+1))`
-/

namespace A336693.P10187985868516268339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (A332459 (n + 1)).toNat

end

end A336693.P10187985868516268339

/-! ## A336693.P11655450125939459328

`A007733(1+A000203(n+1))`
-/

namespace A336693.P11655450125939459328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (1 + A000203 (n + 1)).toNat

end

end A336693.P11655450125939459328

/-! ## A336693.P7874120596848325204

`A007733(1+∑{d}[1+n, #])`
-/

namespace A336693.P7874120596848325204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (1 + ∑ d ∈ Nat.divisors (f1 n), d)

end

end A336693.P7874120596848325204

/-!
# A336694: a(n) = A329697(1+sigma(n)), where A329697 is totally additive with a(2) = 0 and a(p) = 1 + a(p-1) for odd primes.

The programs for A336694, the canonical program `A336694.P7841874870777716447` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336694 has offset 1).

The definition of A336694 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A329697, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A336694.P3622531014274562142

`A329697(A088580(n+1))`
-/

namespace A336694.P3622531014274562142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329697 (A088580 (n + 1)).toNat

end

end A336694.P3622531014274562142

namespace A336694

/-- `A329697(A088580(n+1))` -/
def P3622531014274562142.Spec : Prop :=
  ∀ n, P3622531014274562142.a n = A336694 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P3622531014274562142.correct : P3622531014274562142.Spec := by
  sequence_tactic Tactics.offset_window_closers [A336694] [A336694.P3622531014274562142.a, A336694.P7841874870777716447.a] []

end A336694

/-! ## A336694.P4441704176219419147

`A329697(A332459(n+1))`
-/

namespace A336694.P4441704176219419147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329697 (A332459 (n + 1)).toNat

end

end A336694.P4441704176219419147

namespace A336694

/-- `A329697(A332459(n+1))` -/
def P4441704176219419147.Spec : Prop :=
  ∀ n, P4441704176219419147.a n = A336694 (n + 1)

end A336694

/-! ## A336694.P7841874870777716447

`A329697(1+A000203(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A336694

/-- `A329697(1+A000203(n+1))` -/
def P7841874870777716447.Spec : Prop :=
  ∀ n, P7841874870777716447.a n = A336694 (n + 1)

theorem P7841874870777716447.correct : P7841874870777716447.Spec := by
  intro n
  simp only [A336694, Nat.add_sub_cancel]

end A336694

/-! ## A336694.P4105555730835707593

`A329697(1+∑{d}[1+n, #])`
-/

namespace A336694.P4105555730835707593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329697 (1 + ∑ d ∈ Nat.divisors (f1 n), d)

end

end A336694.P4105555730835707593

namespace A336694

/-- `A329697(1+∑{d}[1+n, #])` -/
def P4105555730835707593.Spec : Prop :=
  ∀ n, P4105555730835707593.a n = A336694 (n + 1)

end A336694

/-! ## A336694.P5482253642248854868

`A276806(A350851(n))`
-/

namespace A336694.P5482253642248854868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276806 (A350851 n).toNat

end

end A336694.P5482253642248854868

namespace A336694

/-- `A276806(A350851(n))` -/
def P5482253642248854868.Spec : Prop :=
  ∀ n, P5482253642248854868.a n = A336694 (n + 1)

end A336694

/-!
# A336695: a(n) = A331410(1+sigma(n)), where A331410 is totally additive with a(2) = 0 and a(p) = 1 + a(p+1) for odd primes.

The programs for A336695, the canonical program `A336695.P1370634628440282469` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336695 has offset 1).

The definition of A336695 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336695.P13256628629462124910

`A331410(A088580(n+1))`
-/

namespace A336695.P13256628629462124910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331410 (A088580 (n + 1)).toNat

end

end A336695.P13256628629462124910

namespace A336695

/-- `A331410(A088580(n+1))` -/
def P13256628629462124910.Spec : Prop :=
  ∀ n, P13256628629462124910.a n = A336695 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13256628629462124910.correct : P13256628629462124910.Spec := by
  sequence_tactic Tactics.offset_window_closers [A336695] [A336695.P13256628629462124910.a, A336695.P1370634628440282469.a] []

end A336695

/-! ## A336695.P17359012754272562698

`A331410(A332459(n+1))`
-/

namespace A336695.P17359012754272562698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331410 (A332459 (n + 1)).toNat

end

end A336695.P17359012754272562698

namespace A336695

/-- `A331410(A332459(n+1))` -/
def P17359012754272562698.Spec : Prop :=
  ∀ n, P17359012754272562698.a n = A336695 (n + 1)

end A336695

/-! ## A336695.P1370634628440282469

`A331410(1+A000203(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A336695

/-- `A331410(1+A000203(n+1))` -/
def P1370634628440282469.Spec : Prop :=
  ∀ n, P1370634628440282469.a n = A336695 (n + 1)

theorem P1370634628440282469.correct : P1370634628440282469.Spec := by
  intro n
  simp only [A336695, Nat.add_sub_cancel]

end A336695

/-! ## A336695.P10516239032922746417

`A331410(∑{d}[n+1, #]+1)`
-/

namespace A336695.P10516239032922746417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331410 (∑ d ∈ Nat.divisors (f1 n), d + 1)

end

end A336695.P10516239032922746417

namespace A336695

/-- `A331410(∑{d}[n+1, #]+1)` -/
def P10516239032922746417.Spec : Prop :=
  ∀ n, P10516239032922746417.a n = A336695 (n + 1)

end A336695

/-!
# A336696: Sum of odd divisors of 1+sigma(n).

The programs for A336696, the canonical program `A336696.P16809553901230215827` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336696 has offset 1).

The definition of A336696 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A336696.P16809553901230215827

`A000593(A088580(n+1))`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A336696

/-- `A000593(A088580(n+1))` -/
def P16809553901230215827.Spec : Prop :=
  ∀ n, P16809553901230215827.a n = A336696 (n + 1)

theorem P16809553901230215827.correct : P16809553901230215827.Spec := by
  intro n
  simp only [A336696, Nat.add_sub_cancel]

end A336696

/-! ## A336696.P12666221066337692527

`A000593(A332459(n+1))`
-/

namespace A336696.P12666221066337692527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (A332459 (n + 1)).toNat

end

end A336696.P12666221066337692527

namespace A336696

/-- `A000593(A332459(n+1))` -/
def P12666221066337692527.Spec : Prop :=
  ∀ n, P12666221066337692527.a n = A336696 (n + 1)

end A336696

/-! ## A336696.P3792074119261147386

`A000593(1+A000203(n+1))`
-/

namespace A336696.P3792074119261147386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (1 + A000203 (n + 1)).toNat

end

end A336696.P3792074119261147386

namespace A336696

/-- `A000593(1+A000203(n+1))` -/
def P3792074119261147386.Spec : Prop :=
  ∀ n, P3792074119261147386.a n = A336696 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3792074119261147386.correct : P3792074119261147386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336696] [A336696.P3792074119261147386.a, A336696.P16809553901230215827.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000593, A000593.P10331878810394225172.f1, A000593.P10331878810394225172.a, A088580, A088580.P3089093194242277422.a]

end A336696

/-! ## A336696.P10928005897446847438

`∑{d}[A332459(1+n), #]`
-/

namespace A336696.P10928005897446847438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332459 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A336696.P10928005897446847438

namespace A336696

/-- `∑{d}[A332459(1+n), #]` -/
def P10928005897446847438.Spec : Prop :=
  ∀ n, (P10928005897446847438.a n : ℤ) = A336696 (n + 1)

end A336696

/-! ## A336696.P17954108606681103791

`A000203(A332459(n+1))`
-/

namespace A336696.P17954108606681103791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A332459 (n + 1)).toNat

end

end A336696.P17954108606681103791

namespace A336696

/-- `A000203(A332459(n+1))` -/
def P17954108606681103791.Spec : Prop :=
  ∀ n, P17954108606681103791.a n = A336696 (n + 1)

end A336696

/-! ## A336696.P6027361674119790623

`∑{d}[A000265(A000203(n+1)+1), #]`
-/

namespace A336696.P6027361674119790623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A000203 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A336696.P6027361674119790623

namespace A336696

/-- `∑{d}[A000265(A000203(n+1)+1), #]` -/
def P6027361674119790623.Spec : Prop :=
  ∀ n, (P6027361674119790623.a n : ℤ) = A336696 (n + 1)

end A336696

/-! ## A336696.P5608555171221103615

`A000593(1+∑{d}[1+n, #])`
-/

namespace A336696.P5608555171221103615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (1 + ∑ d ∈ Nat.divisors (f1 n), d)

end

end A336696.P5608555171221103615

namespace A336696

/-- `A000593(1+∑{d}[1+n, #])` -/
def P5608555171221103615.Spec : Prop :=
  ∀ n, P5608555171221103615.a n = A336696 (n + 1)

end A336696

/-! ## A336696.P11931281863124202794

`A326990(A000203(n+1)+1)+1`
-/

namespace A336696.P11931281863124202794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326990 (A000203 (n + 1) + 1).toNat + 1

end

end A336696.P11931281863124202794

namespace A336696

/-- `A326990(A000203(n+1)+1)+1` -/
def P11931281863124202794.Spec : Prop :=
  ∀ n, P11931281863124202794.a n = A336696 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11931281863124202794.correct : P11931281863124202794.Spec := by
  intro n
  simp only [A336696, Nat.add_sub_cancel, A336696.P11931281863124202794.a, A336696.P16809553901230215827.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000593, A000593.P10331878810394225172.f1, A000593.P10331878810394225172.a, A088580, A088580.P3089093194242277422.a, A326990, A326990.P6670757131686068120.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A336696

/-! ## A336696.P3207369880031283391

`∑{d}[A000203(n+1)+1, A193356(#)]`
-/

namespace A336696.P3207369880031283391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A193356 d

end

end A336696.P3207369880031283391

namespace A336696

/-- `∑{d}[A000203(n+1)+1, A193356(#)]` -/
def P3207369880031283391.Spec : Prop :=
  ∀ n, P3207369880031283391.a n = A336696 (n + 1)

end A336696

/-! ## A336696.P10746030005359525806

`A091570(A074400(n+1)+2)`
-/

namespace A336696.P10746030005359525806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091570 (A074400 (n + 1) + 2).toNat

end

end A336696.P10746030005359525806

namespace A336696

/-- `A091570(A074400(n+1)+2)` -/
def P10746030005359525806.Spec : Prop :=
  ∀ n, P10746030005359525806.a n = A336696 (n + 1)

end A336696

/-!
# A336697: a(n) = gcd((s+1)/2, 1+sigma(s)), where s is the n-th odd square, (2n-1)^2.

The programs for A336697, the canonical program `A336697.P535187774030085875` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336697 has offset 1).

The definition of A336697 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A336697.P535187774030085875

`A337337(A064216(1+n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A336697

/-- `A337337(A064216(1+n))` -/
def P535187774030085875.Spec : Prop :=
  ∀ n, P535187774030085875.a n = A336697 (n + 1)

theorem P535187774030085875.correct : P535187774030085875.Spec := by
  intro n
  simp only [A336697, Nat.add_sub_cancel]

end A336697

/-! ## A336697.P7688532417292703045

`A337335(∑{d}[2*n+1, A348045(#)]²)`
-/

namespace A336697.P7688532417292703045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337335 ((∑ d ∈ Nat.divisors (f1 n), A348045 d) ^ 2).toNat

end

end A336697.P7688532417292703045

namespace A336697

/-- `A337335(∑{d}[2*n+1, A348045(#)]²)` -/
def P7688532417292703045.Spec : Prop :=
  ∀ n, P7688532417292703045.a n = A336697 (n + 1)

end A336697

/-! ## A336697.P9665443903824399605

`gcd(A047251(A352830(n+1)), A155121(n))`
-/

namespace A336697.P9665443903824399605
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A047251 (A352830 (n + 1)).toNat) (A155121 n)

end

end A336697.P9665443903824399605

namespace A336697

/-- `gcd(A047251(A352830(n+1)), A155121(n))` -/
def P9665443903824399605.Spec : Prop :=
  ∀ n, (P9665443903824399605.a n : ℤ) = A336697 (n + 1)

end A336697

/-! ## A336697.P15838409381416583536

`gcd(A000203(A331595(n+1)), A001844(n))`
-/

namespace A336697.P15838409381416583536
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (A331595 (n + 1)).toNat) (A001844 n)

end

end A336697.P15838409381416583536

namespace A336697

/-- `gcd(A000203(A331595(n+1)), A001844(n))` -/
def P15838409381416583536.Spec : Prop :=
  ∀ n, (P15838409381416583536.a n : ℤ) = A336697 (n + 1)

end A336697

/-! ## A336697.P13050072228680440859

`gcd(A001844(A218788(2*(n+1))), A136116(n+2))`
-/

namespace A336697.P13050072228680440859
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001844 (A218788 (2 * (n + 1))).toNat) (A136116 (n + 2))

end

end A336697.P13050072228680440859

namespace A336697

/-- `gcd(A001844(A218788(2*(n+1))), A136116(n+2))` -/
def P13050072228680440859.Spec : Prop :=
  ∀ n, (P13050072228680440859.a n : ℤ) = A336697 (n + 1)

end A336697

/-! ## A336697.P2438570567774935222

`gcd(A094473(n+1), A099522(n+1))`
-/

namespace A336697.P2438570567774935222
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A094473 (n + 1)) (A099522 (n + 1))

end

end A336697.P2438570567774935222

namespace A336697

/-- `gcd(A094473(n+1), A099522(n+1))` -/
def P2438570567774935222.Spec : Prop :=
  ∀ n, (P2438570567774935222.a n : ℤ) = A336697 (n + 1)

end A336697

/-! ## A336697.P13449811487470325709

`gcd(A017173(n), A336128(n))`
-/

namespace A336697.P13449811487470325709
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A017173 n) (A336128 n)

end

end A336697.P13449811487470325709

namespace A336697

/-- `gcd(A017173(n), A336128(n))` -/
def P13449811487470325709.Spec : Prop :=
  ∀ n, (P13449811487470325709.a n : ℤ) = A336697 (n + 1)

end A336697

/-!
# A336698: a(n) = A000265(1+A000265(sigma(n))), where A000265(k) gives the odd part of k.

The programs for A336698, the canonical program `A336698.P8308488466792626664` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336698 has offset 1).

The definition of A336698 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000265(1+A000265(A000203(n+1)))` (program `A336698.P8308488466792626664`, by `A336698.P8308488466792626664.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A336698.P6191405676715329148

`A000265(1+A161942(n+1))`
-/

namespace A336698.P6191405676715329148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (1 + A161942 (n + 1)).toNat

end

end A336698.P6191405676715329148

namespace A336698

/-- `A000265(1+A161942(n+1))` -/
def P6191405676715329148.Spec : Prop :=
  ∀ n, P6191405676715329148.a n = A336698 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6191405676715329148.correct : P6191405676715329148.Spec := by
  intro n
  simp only [A336698, Nat.add_sub_cancel, A336698.P6191405676715329148.a, A336698.P8308488466792626664.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000265, A000265.P16482698636471710744.a, A161942, A161942.P13275340347351870099.a, A337194, A337194.P4155582429332426889.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A336698

/-! ## A336698.P8308488466792626664

`A000265(1+A000265(A000203(n+1)))`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A336698

/-- `A000265(1+A000265(A000203(n+1)))` -/
def P8308488466792626664.Spec : Prop :=
  ∀ n, P8308488466792626664.a n = A336698 (n + 1)

theorem P8308488466792626664.correct : P8308488466792626664.Spec := by
  intro n
  simp only [A336698, Nat.add_sub_cancel]

end A336698

/-! ## A336698.P17767557957663813885

`A000265(A337194(n+1))`
-/

namespace A336698.P17767557957663813885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A337194 (n + 1)).toNat

end

end A336698.P17767557957663813885

namespace A336698

/-- `A000265(A337194(n+1))` -/
def P17767557957663813885.Spec : Prop :=
  ∀ n, P17767557957663813885.a n = A336698 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17767557957663813885.correct : P17767557957663813885.Spec := by
  sequence_tactic Tactics.offset_window_closers [A336698] [A336698.P17767557957663813885.a, A336698.P8308488466792626664.a] []

end A336698

/-! ## A336698.P9507956972747059888

`A171435(A161942(n+1)+1)`
-/

namespace A336698.P9507956972747059888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A161942 (n + 1) + 1).toNat

end

end A336698.P9507956972747059888

namespace A336698

/-- `A171435(A161942(n+1)+1)` -/
def P9507956972747059888.Spec : Prop :=
  ∀ n, P9507956972747059888.a n = A336698 (n + 1)

end A336698

/-! ## A336698.P14218333279576954259

`A302044(A161942(n+1)+1)`
-/

namespace A336698.P14218333279576954259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302044 (A161942 (n + 1) + 1).toNat

end

end A336698.P14218333279576954259

namespace A336698

/-- `A302044(A161942(n+1)+1)` -/
def P14218333279576954259.Spec : Prop :=
  ∀ n, P14218333279576954259.a n = A336698 (n + 1)

end A336698

/-! ## A336698.P13141074353647999296

`A161151(A161942(n+1))`
-/

namespace A336698.P13141074353647999296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161151 (A161942 (n + 1)).toNat

end

end A336698.P13141074353647999296

namespace A336698

/-- `A161151(A161942(n+1))` -/
def P13141074353647999296.Spec : Prop :=
  ∀ n, P13141074353647999296.a n = A336698 (n + 1)

end A336698

/-! ## A336698.P13258864808164261738

`A351565(A337194(n+1)-1)`
-/

namespace A336698.P13258864808164261738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351565 (A337194 (n + 1) - 1).toNat

end

end A336698.P13258864808164261738

namespace A336698

/-- `A351565(A337194(n+1)-1)` -/
def P13258864808164261738.Spec : Prop :=
  ∀ n, P13258864808164261738.a n = A336698 (n + 1)

end A336698

/-! ## A336698.P872700413355276267

`A351565(∑{d}[n+1, #])`
-/

namespace A336698.P872700413355276267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351565 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A336698.P872700413355276267

namespace A336698

/-- `A351565(∑{d}[n+1, #])` -/
def P872700413355276267.Spec : Prop :=
  ∀ n, P872700413355276267.a n = A336698 (n + 1)

end A336698

/-! ## A336698.P11532215547183388659

`A086767(A161942(n+1))`
-/

namespace A336698.P11532215547183388659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086767 (A161942 (n + 1)).toNat

end

end A336698.P11532215547183388659

namespace A336698

/-- `A086767(A161942(n+1))` -/
def P11532215547183388659.Spec : Prop :=
  ∀ n, P11532215547183388659.a n = A336698 (n + 1)

end A336698

/-! ## A336698.P9648205383382047529

`gcd(A046983(n), A337194(n+1))`
-/

namespace A336698.P9648205383382047529
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A046983 n) (A337194 (n + 1))

end

end A336698.P9648205383382047529

namespace A336698

/-- `gcd(A046983(n), A337194(n+1))` -/
def P9648205383382047529.Spec : Prop :=
  ∀ n, (P9648205383382047529.a n : ℤ) = A336698 (n + 1)

end A336698

/-!
# A336699: a(n) = A000265(1+A000265(sigma(A000265(n)))), where A000265(k) gives the odd part of k, and sigma is the sum of divisors function.

The programs for A336699, the canonical program `A336699.P12577519361684636191` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A336699 has offset 1).

The definition of A336699 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000265(1+A000265(A000203(A000265(n+1))))` (program `A336699.P12577519361684636191`, by `A336699.P12577519361684636191.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A336699.P8610837662558656072

`A336698(A000265(n+1))`
-/

namespace A336699.P8610837662558656072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336698 (A000265 (n + 1)).toNat

end

end A336699.P8610837662558656072

namespace A336699

/-- `A336698(A000265(n+1))` -/
def P8610837662558656072.Spec : Prop :=
  ∀ n, P8610837662558656072.a n = A336699 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8610837662558656072.correct : P8610837662558656072.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A336699] [A336699.P8610837662558656072.a, A336699.P12577519361684636191.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000265, A000265.P16482698636471710744.a, A336698, A336698.P8308488466792626664.a]

end A336699

/-! ## A336699.P9250624508816780238

`A336698(1+A322250(n+1))`
-/

namespace A336699.P9250624508816780238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336698 (1 + A322250 (n + 1)).toNat

end

end A336699.P9250624508816780238

namespace A336699

/-- `A336698(1+A322250(n+1))` -/
def P9250624508816780238.Spec : Prop :=
  ∀ n, P9250624508816780238.a n = A336699 (n + 1)

end A336699

/-! ## A336699.P3678840332909352677

`A000265(1+A000265(A000593(n+1)))`
-/

namespace A336699.P3678840332909352677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (1 + A000265 (A000593 (n + 1)).toNat).toNat

end

end A336699.P3678840332909352677

namespace A336699

/-- `A000265(1+A000265(A000593(n+1)))` -/
def P3678840332909352677.Spec : Prop :=
  ∀ n, P3678840332909352677.a n = A336699 (n + 1)

end A336699

/-! ## A336699.P10473880442274412506

`A000265(1+A000265(A002131(n+1)))`
-/

namespace A336699.P10473880442274412506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (1 + A000265 (A002131 (n + 1)).toNat).toNat

end

end A336699.P10473880442274412506

namespace A336699

/-- `A000265(1+A000265(A002131(n+1)))` -/
def P10473880442274412506.Spec : Prop :=
  ∀ n, P10473880442274412506.a n = A336699 (n + 1)

end A336699

/-! ## A336699.P3103725118367326142

`A000265(1+A161942(A000265(n+1)))`
-/

namespace A336699.P3103725118367326142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (1 + A161942 (A000265 (n + 1)).toNat).toNat

end

end A336699.P3103725118367326142

namespace A336699

/-- `A000265(1+A161942(A000265(n+1)))` -/
def P3103725118367326142.Spec : Prop :=
  ∀ n, P3103725118367326142.a n = A336699 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3103725118367326142.correct : P3103725118367326142.Spec := by
  intro n
  simp only [A336699, Nat.add_sub_cancel, A336699.P3103725118367326142.a, A336699.P12577519361684636191.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000265, A000265.P16482698636471710744.a, A161942, A161942.P13275340347351870099.a, A337194, A337194.P4155582429332426889.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A336699

/-! ## A336699.P18439730461786398350

`A171435(A000593(n+1)+A082903(n+1))`
-/

namespace A336699.P18439730461786398350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A000593 (n + 1) + A082903 (n + 1)).toNat

end

end A336699.P18439730461786398350

namespace A336699

/-- `A171435(A000593(n+1)+A082903(n+1))` -/
def P18439730461786398350.Spec : Prop :=
  ∀ n, P18439730461786398350.a n = A336699 (n + 1)

end A336699

/-! ## A336699.P12577519361684636191

`A000265(1+A000265(A000203(A000265(n+1))))`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A336699

/-- `A000265(1+A000265(A000203(A000265(n+1))))` -/
def P12577519361684636191.Spec : Prop :=
  ∀ n, P12577519361684636191.a n = A336699 (n + 1)

theorem P12577519361684636191.correct : P12577519361684636191.Spec := by
  intro n
  simp only [A336699, Nat.add_sub_cancel]

end A336699

/-! ## A336699.P17798349676236497408

`A351565(A000593(n+1))`
-/

namespace A336699.P17798349676236497408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351565 (A000593 (n + 1)).toNat

end

end A336699.P17798349676236497408

namespace A336699

/-- `A351565(A000593(n+1))` -/
def P17798349676236497408.Spec : Prop :=
  ∀ n, P17798349676236497408.a n = A336699 (n + 1)

end A336699

/-! ## A336699.P17021796666970469453

`A351565(A002131(n+1))`
-/

namespace A336699.P17021796666970469453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351565 (A002131 (n + 1)).toNat

end

end A336699.P17021796666970469453

namespace A336699

/-- `A351565(A002131(n+1))` -/
def P17021796666970469453.Spec : Prop :=
  ∀ n, P17021796666970469453.a n = A336699 (n + 1)

end A336699

/-! ## A336699.P7628773928851102995

`A336698((n+1)/xor(n, or(n, n+1)))`
-/

namespace A336699.P7628773928851102995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336698 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Nat.xor n (Nat.lor n (n + 1)) : ℚ))).toNat

end

end A336699.P7628773928851102995

namespace A336699

/-- `A336698((n+1)/xor(n, or(n, n+1)))` -/
def P7628773928851102995.Spec : Prop :=
  ∀ n, P7628773928851102995.a n = A336699 (n + 1)

end A336699

/-! ## A336699.P5824258998086737212

`A336844(A064989(n+1))`
-/

namespace A336699.P5824258998086737212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336844 (A064989 (n + 1)).toNat

end

end A336699.P5824258998086737212

namespace A336699

/-- `A336844(A064989(n+1))` -/
def P5824258998086737212.Spec : Prop :=
  ∀ n, P5824258998086737212.a n = A336699 (n + 1)

end A336699

/-! ## A336699.P3295564849706122072

`A000265(A000265(∑{d}[n+1, #]/xor(n, n+1))+1)`
-/

namespace A336699.P3295564849706122072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A000265 (SequenceMachineLib.roundAway (((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / (Nat.xor n (n + 1) : ℚ))).toNat + 1).toNat

end

end A336699.P3295564849706122072

namespace A336699

/-- `A000265(A000265(∑{d}[n+1, #]/xor(n, n+1))+1)` -/
def P3295564849706122072.Spec : Prop :=
  ∀ n, P3295564849706122072.a n = A336699 (n + 1)

end A336699

