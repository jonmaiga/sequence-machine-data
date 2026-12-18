import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C011
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B010.C000
import Seq.Opaque.C000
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
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A291400: p-INVERT of (1,1,0,0,0,0,...), where p(S) = 1 - S^2 - S^4.

The programs for A291400, the canonical program `A291400.P8223483444146882332` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291400 has offset 0).

The definition of A291400 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291400.P8223483444146882332

`ogf((x+2x^2+2x^3+4x^4+6x^5+4x^6+x^7)/(1-x^2-2x^3-2x^4-4x^5-6x^6-4x^7-x^8))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291400

/-- `ogf((x+2x^2+2x^3+4x^4+6x^5+4x^6+x^7)/(1-x^2-2x^3-2x^4-4x^5-6x^6-4x^7-x^8))` -/
def P8223483444146882332.Spec : Prop :=
  ∀ n, P8223483444146882332.a n = A291400 n

theorem P8223483444146882332.correct : P8223483444146882332.Spec := by
  intro n
  simp only [A291400]

end A291400

/-! ## A291400.P9472738516850192912

`∑{#}[n, (-1)^(n-#)*C(n, #)*A290899(#)]`
-/

namespace A291400.P9472738516850192912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A290899 k : ℚ)

end

end A291400.P9472738516850192912

namespace A291400

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A290899(#)]` -/
def P9472738516850192912.Spec : Prop :=
  ∀ n, P9472738516850192912.a n = (A291400 n : ℚ)

end A291400

/-!
# A291401: p-INVERT of (1,1,0,0,0,0,...), where p(S) = 1 - S - S^4.

The programs for A291401, the canonical program `A291401.P4244157546492356287` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291401 has offset 0).

The definition of A291401 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291401.P4244157546492356287

`ogf((1+x+x^3+4x^4+6x^5+4x^6+x^7)/(1-x-x^2-x^4-4x^5-6x^6-4x^7-x^8))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291401

/-- `ogf((1+x+x^3+4x^4+6x^5+4x^6+x^7)/(1-x-x^2-x^4-4x^5-6x^6-4x^7-x^8))` -/
def P4244157546492356287.Spec : Prop :=
  ∀ n, P4244157546492356287.a n = A291401 n

theorem P4244157546492356287.correct : P4244157546492356287.Spec := by
  intro n
  simp only [A291401]

end A291401

/-! ## A291401.P16114963780920319121

`∑{#}[n, (-1)^(n-#)*C(n, #)*A290898(#)]`
-/

namespace A291401.P16114963780920319121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A290898 k : ℚ)

end

end A291401.P16114963780920319121

namespace A291401

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A290898(#)]` -/
def P16114963780920319121.Spec : Prop :=
  ∀ n, P16114963780920319121.a n = (A291401 n : ℚ)

end A291401

/-! ## A291401.P9644867545492088659

`Δ[A001462(A345477(3^n))]`
-/

namespace A291401.P9644867545492088659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A345477 (3 ^ n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291401.P9644867545492088659

namespace A291401

/-- `Δ[A001462(A345477(3^n))]` -/
def P9644867545492088659.Spec : Prop :=
  ∀ n, P9644867545492088659.a n = A291401 n

end A291401

/-! ## A291401.P9387249931898998702

`A226390(A030267(n+1))-n`
-/

namespace A291401.P9387249931898998702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226390 (A030267 (n + 1)).toNat - (n : ℤ)

end

end A291401.P9387249931898998702

namespace A291401

/-- `A226390(A030267(n+1))-n` -/
def P9387249931898998702.Spec : Prop :=
  ∀ n, P9387249931898998702.a n = A291401 n

end A291401

/-!
# A291402: p-INVERT of (1,1,0,0,0,0,...), where p(S) = 1 - S^3 - S^4.

The programs for A291402, the canonical program `A291402.P7198600343446612213` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291402 has offset 0).

The definition of A291402 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291402.P7198600343446612213

`ogf((x^2+4x^3+7x^4+7x^5+4x^6+x^7)/(1-x^3-4x^4-7x^5-7x^6-4x^7-x^8))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291402

/-- `ogf((x^2+4x^3+7x^4+7x^5+4x^6+x^7)/(1-x^3-4x^4-7x^5-7x^6-4x^7-x^8))` -/
def P7198600343446612213.Spec : Prop :=
  ∀ n, P7198600343446612213.a n = A291402 n

theorem P7198600343446612213.correct : P7198600343446612213.Spec := by
  intro n
  simp only [A291402]

end A291402

/-! ## A291402.P1793952899445429598

`∑{#}[n, (-1)^(n-#)*C(n, #)*A290901(#)]`
-/

namespace A291402.P1793952899445429598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A290901 k : ℚ)

end

end A291402.P1793952899445429598

namespace A291402

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A290901(#)]` -/
def P1793952899445429598.Spec : Prop :=
  ∀ n, P1793952899445429598.a n = (A291402 n : ℚ)

end A291402

/-!
# A291403: p-INVERT of (1,1,0,0,0,0,...), where p(S) = 1 - 2 S^2 - S^4.

The programs for A291403, the canonical program `A291403.P1132652221222804386` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291403 has offset 0).

The definition of A291403 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291403.P1132652221222804386

`ogf((2x+4x^2+3x^3+4x^4+6x^5+4x^6+x^7)/(1-2x^2-4x^3-3x^4-4x^5-6x^6-4x^7-x^8))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291403

/-- `ogf((2x+4x^2+3x^3+4x^4+6x^5+4x^6+x^7)/(1-2x^2-4x^3-3x^4-4x^5-6x^6-4x^7-x^8))` -/
def P1132652221222804386.Spec : Prop :=
  ∀ n, P1132652221222804386.a n = A291403 n

theorem P1132652221222804386.correct : P1132652221222804386.Spec := by
  intro n
  simp only [A291403]

end A291403

/-!
# A291404: p-INVERT of (1,1,0,0,0,0,...), where p(S) = 1 - S^2 - 2 S^4.

The programs for A291404, the canonical program `A291404.P5860536783012121297` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291404 has offset 0).

The definition of A291404 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291404.P5860536783012121297

`ogf((x+2x^2+3x^3+8x^4+12x^5+8x^6+2x^7)/(1-x^2-2x^3-3x^4-8x^5-12x^6-8x^7-2x^8))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291404

/-- `ogf((x+2x^2+3x^3+8x^4+12x^5+8x^6+2x^7)/(1-x^2-2x^3-3x^4-8x^5-12x^6-8x^7-2x^8))` -/
def P5860536783012121297.Spec : Prop :=
  ∀ n, P5860536783012121297.a n = A291404 n

theorem P5860536783012121297.correct : P5860536783012121297.Spec := by
  intro n
  simp only [A291404]

end A291404

/-!
# A291405: p-INVERT of (1,1,0,0,0,0,...), where p(S) = 1 - 2 S^2 - 2 S^4.

The programs for A291405, the canonical program `A291405.P10892909249170506648` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291405 has offset 0).

The definition of A291405 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291405.P10892909249170506648

`ogf((2x+4x^2+4x^3+8x^4+12x^5+8x^6+2x^7)/(1-2x^2-4x^3-4x^4-8x^5-12x^6-8x^7-2x^8))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291405

/-- `ogf((2x+4x^2+4x^3+8x^4+12x^5+8x^6+2x^7)/(1-2x^2-4x^3-4x^4-8x^5-12x^6-8x^7-2x^8))` -/
def P10892909249170506648.Spec : Prop :=
  ∀ n, P10892909249170506648.a n = A291405 n

theorem P10892909249170506648.correct : P10892909249170506648.Spec := by
  intro n
  simp only [A291405]

end A291405

/-! ## A291405.P6102398244794884423

`2*A291406(n)`
-/

namespace A291405.P6102398244794884423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A291406 n

end

end A291405.P6102398244794884423

namespace A291405

/-- `2*A291406(n)` -/
def P6102398244794884423.Spec : Prop :=
  ∀ n, P6102398244794884423.a n = A291405 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6102398244794884423.correct : P6102398244794884423.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291405, Nat.add_sub_cancel, A291405.P6102398244794884423.a, A291405.P10892909249170506648.a, A291406, A291406.P1830007013687004289.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 2, 4, 4, 8, 12, 8, 2] [1, 0, -2, -4, -4, -8, -12, -8, -2] [1] [1, 0, -2, -4, -4, -8, -12, -8, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 2, 2, 4, 6, 4, 1] [1, 0, -2, -4, -4, -8, -12, -8, -2] [1] [1, 0, -2, -4, -4, -8, -12, -8, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A291405

/-! ## A291405.P658728084205006874

`A291406((n+n)/2)+A291406(n)`
-/

namespace A291405.P658728084205006874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291406 (SequenceMachineLib.roundAway ((n + n : ℚ) / 2)).toNat + A291406 n

end

end A291405.P658728084205006874

namespace A291405

/-- `A291406((n+n)/2)+A291406(n)` -/
def P658728084205006874.Spec : Prop :=
  ∀ n, P658728084205006874.a n = A291405 n

end A291405

/-! ## A291405.P3633454846574468339

`A291406(n)+A291406(n)%A291412(n)`
-/

namespace A291405.P3633454846574468339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291406 n + Int.tmod (A291406 n) (A291412 n)

end

end A291405.P3633454846574468339

namespace A291405

/-- `A291406(n)+A291406(n)%A291412(n)` -/
def P3633454846574468339.Spec : Prop :=
  ∀ n, P3633454846574468339.a n = A291405 n

end A291405

/-! ## A291405.P9936449646279305102

`A005843(A291406(n))`
-/

namespace A291405.P9936449646279305102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A291406 n).toNat

end

end A291405.P9936449646279305102

namespace A291405

/-- `A005843(A291406(n))` -/
def P9936449646279305102.Spec : Prop :=
  ∀ n, P9936449646279305102.a n = A291405 n

end A291405

/-!
# A291406: a(n) = (1/2)A291405(n).

The programs for A291406, the canonical program `A291406.P1830007013687004289` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291406 has offset 0).

The definition of A291406 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291406.P14145651394131289917

`1/2*A291405(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A291406.P14145651394131289917
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A291405 n : ℚ)

end

end A291406.P14145651394131289917

namespace A291406

/-- `1/2*A291405(n)` -/
def P14145651394131289917.Spec : Prop :=
  ∀ n, P14145651394131289917.a n = (A291406 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14145651394131289917.correct : P14145651394131289917.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291406, Nat.add_sub_cancel, A291406.P14145651394131289917.a, A291406.P1830007013687004289.a, A291405, A291405.P10892909249170506648.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 2, 2, 4, 6, 4, 1] [1, 0, -2, -4, -4, -8, -12, -8, -2] [1] [1, 0, -2, -4, -4, -8, -12, -8, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 2, 4, 4, 8, 12, 8, 2] [1, 0, -2, -4, -4, -8, -12, -8, -2] [1] [1, 0, -2, -4, -4, -8, -12, -8, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A291406

/-! ## A291406.P1830007013687004289

`ogf((x+2x^2+2x^3+4x^4+6x^5+4x^6+x^7)/(1-2x^2-4x^3-4x^4-8x^5-12x^6-8x^7-2x^8))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291406

/-- `ogf((x+2x^2+2x^3+4x^4+6x^5+4x^6+x^7)/(1-2x^2-4x^3-4x^4-8x^5-12x^6-8x^7-2x^8))` -/
def P1830007013687004289.Spec : Prop :=
  ∀ n, P1830007013687004289.a n = A291406 n

theorem P1830007013687004289.correct : P1830007013687004289.Spec := by
  intro n
  simp only [A291406]

end A291406

/-! ## A291406.P13928538997145522483

`A291405(n)/2`
-/

namespace A291406.P13928538997145522483
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A291405 n : ℚ) / 2

end

end A291406.P13928538997145522483

namespace A291406

/-- `A291405(n)/2` -/
def P13928538997145522483.Spec : Prop :=
  ∀ n, P13928538997145522483.a n = (A291406 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13928538997145522483.correct : P13928538997145522483.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291406, Nat.add_sub_cancel, A291406.P13928538997145522483.a, A291406.P1830007013687004289.a, A291405, A291405.P10892909249170506648.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 2, 2, 4, 6, 4, 1] [1, 0, -2, -4, -4, -8, -12, -8, -2] [1] [1, 0, -2, -4, -4, -8, -12, -8, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 2, 4, 4, 8, 12, 8, 2] [1, 0, -2, -4, -4, -8, -12, -8, -2] [1] [1, 0, -2, -4, -4, -8, -12, -8, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A291406

/-! ## A291406.P355341523459576156

`A014682(A291405(n))`
-/

namespace A291406.P355341523459576156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A291405 n).toNat

end

end A291406.P355341523459576156

namespace A291406

/-- `A014682(A291405(n))` -/
def P355341523459576156.Spec : Prop :=
  ∀ n, P355341523459576156.a n = A291406 n

end A291406

/-! ## A291406.P5569338865710046103

`A001281(A291405(n))`
-/

namespace A291406.P5569338865710046103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A291405 n).toNat

end

end A291406.P5569338865710046103

namespace A291406

/-- `A001281(A291405(n))` -/
def P5569338865710046103.Spec : Prop :=
  ∀ n, P5569338865710046103.a n = A291406 n

end A291406

/-!
# A291407: p-INVERT of (1,1,0,0,0,0,...), where p(S) = 1 - S^3 - S^6.

The programs for A291407, the canonical program `A291407.P5134765657446074127` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291407 has offset 0).

The definition of A291407 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291407.P5134765657446074127

`ogf((x^2+3x^3+3x^4+2x^5+6x^6+15x^7+20x^8+15x^9+6x^10+x^11)/(1-x^3-3x^4-3x^5-2x^6-6x^7-15x^8-20x^9-15x^10-6x^11-x^12))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291407

/-- `ogf((x^2+3x^3+3x^4+2x^5+6x^6+15x^7+20x^8+15x^9+6x^10+x^11)/(1-x^3-3x^4-3x^5-2x^6-6x^7-15x^8-20x^9-15x^10-6x^11-x^12))` -/
def P5134765657446074127.Spec : Prop :=
  ∀ n, P5134765657446074127.a n = A291407 n

theorem P5134765657446074127.correct : P5134765657446074127.Spec := by
  intro n
  simp only [A291407]

end A291407

/-!
# A291408: p-INVERT of (1,1,0,0,0,0,...), where p(S) = (1 - S)(1 - S^2).

The programs for A291408, the canonical program `A291408.P17875102635465885685` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291408 has offset 0).

The definition of A291408 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A275439, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A291408.P2688102506972189015

`ogf((1+2x+x^2-2x^3-3x^4-x^5)/(1-x-2x^2-x^3+2x^4+3x^5+x^6))`
-/

namespace A291408.P2688102506972189015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1, -2, -3, -1] [1, -1, -2, -1, 2, 3, 1] n

end

end A291408.P2688102506972189015

namespace A291408

/-- `ogf((1+2x+x^2-2x^3-3x^4-x^5)/(1-x-2x^2-x^3+2x^4+3x^5+x^6))` -/
def P2688102506972189015.Spec : Prop :=
  ∀ n, P2688102506972189015.a n = A291408 n

end A291408

/-! ## A291408.P17875102635465885685

`1/2*A275439(n+4)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A291408

/-- `1/2*A275439(n+4)` -/
def P17875102635465885685.Spec : Prop :=
  ∀ n, P17875102635465885685.a n = (A291408 n : ℚ)

end A291408

/-! ## A291408.P13640614074943102405

`A275439(n+4)/2`
-/

namespace A291408.P13640614074943102405
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275439 (n + 4) : ℚ) / 2

end

end A291408.P13640614074943102405

namespace A291408

/-- `A275439(n+4)/2` -/
def P13640614074943102405.Spec : Prop :=
  ∀ n, P13640614074943102405.a n = (A291408 n : ℚ)

end A291408

/-! ## A291408.P1776252115360951104

`A215109(n+1)-2*a(n-1)` with `a(0)=1`
-/

namespace A291408.P1776252115360951104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A215109 (n + 1) - 2 * a (n - 1)

end

end A291408.P1776252115360951104

namespace A291408

/-- `A215109(n+1)-2*a(n-1)` -/
def P1776252115360951104.Spec : Prop :=
  ∀ n, P1776252115360951104.a n = A291408 n

end A291408

/-! ## A291408.P4404669300361141298

`∑{#}[n, (-1)^(n-#)*C(n, #)*A290929(#)]`
-/

namespace A291408.P4404669300361141298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A290929 k : ℚ)

end

end A291408.P4404669300361141298

namespace A291408

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A290929(#)]` -/
def P4404669300361141298.Spec : Prop :=
  ∀ n, P4404669300361141298.a n = (A291408 n : ℚ)

end A291408

/-!
# A291409: p-INVERT of (1,1,0,0,0,0,...), where p(S) = (1 - S^2)(1 - S)^2.

The programs for A291409, the canonical program `A291409.P10300547055501879403` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291409 has offset 0).

The definition of A291409 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291409.P10300547055501879403

`ogf((2+2x-2x^2-5x^3-2x^4+4x^5+4x^6+x^7)/(1-2x-2x^2+2x^3+5x^4+2x^5-4x^6-4x^7-x^8))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291409

/-- `ogf((2+2x-2x^2-5x^3-2x^4+4x^5+4x^6+x^7)/(1-2x-2x^2+2x^3+5x^4+2x^5-4x^6-4x^7-x^8))` -/
def P10300547055501879403.Spec : Prop :=
  ∀ n, P10300547055501879403.a n = A291409 n

theorem P10300547055501879403.correct : P10300547055501879403.Spec := by
  intro n
  simp only [A291409]

end A291409

/-! ## A291409.P17202433306667278178

`A166127(2*A081038(n))`
-/

namespace A291409.P17202433306667278178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166127 (2 * A081038 n).toNat

end

end A291409.P17202433306667278178

namespace A291409

/-- `A166127(2*A081038(n))` -/
def P17202433306667278178.Spec : Prop :=
  ∀ n, P17202433306667278178.a n = A291409 n

end A291409

/-! ## A291409.P8220548683136656752

`A080680(A081038(n))`
-/

namespace A291409.P8220548683136656752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080680 (A081038 n).toNat

end

end A291409.P8220548683136656752

namespace A291409

/-- `A080680(A081038(n))` -/
def P8220548683136656752.Spec : Prop :=
  ∀ n, P8220548683136656752.a n = A291409 n

end A291409

/-!
# A291410: p-INVERT of (1,1,0,0,0,0,...), where p(S) = 1 - S - S^2 - 2 S^3.

The programs for A291410, the canonical program `A291410.P10092421480423288704` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291410 has offset 0).

The definition of A291410 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291410.P10092421480423288704

`ogf((1+2x+4x^2+7x^3+6x^4+2x^5)/(1-x-2x^2-4x^3-7x^4-6x^5-2x^6))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291410

/-- `ogf((1+2x+4x^2+7x^3+6x^4+2x^5)/(1-x-2x^2-4x^3-7x^4-6x^5-2x^6))` -/
def P10092421480423288704.Spec : Prop :=
  ∀ n, P10092421480423288704.a n = A291410 n

theorem P10092421480423288704.correct : P10092421480423288704.Spec := by
  intro n
  simp only [A291410]

end A291410

/-! ## A291410.P10634647358348729589

`∑[A111439(A190586(n)+A081675(n))]`
-/

namespace A291410.P10634647358348729589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111439 (A190586 n + A081675 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291410.P10634647358348729589

namespace A291410

/-- `∑[A111439(A190586(n)+A081675(n))]` -/
def P10634647358348729589.Spec : Prop :=
  ∀ n, P10634647358348729589.a n = A291410 n

end A291410

/-! ## A291410.P6239300528548987766

`A038567(A120917(n))-A002260(n+1)`
-/

namespace A291410.P6239300528548987766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038567 (A120917 n).toNat - A002260 (n + 1)

end

end A291410.P6239300528548987766

namespace A291410

/-- `A038567(A120917(n))-A002260(n+1)` -/
def P6239300528548987766.Spec : Prop :=
  ∀ n, P6239300528548987766.a n = A291410 n

end A291410

/-!
# A291411: p-INVERT of (1,1,0,0,0,0,...), where p(S) = 1 - 2 S - S^2 + S^3.

The programs for A291411, the canonical program `A291411.P793049886938318823` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291411 has offset 0).

The definition of A291411 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291411.P793049886938318823

`ogf((2+3x+x^2-2x^3-3x^4-x^5)/(1-2x-3x^2-x^3+2x^4+3x^5+x^6))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291411

/-- `ogf((2+3x+x^2-2x^3-3x^4-x^5)/(1-2x-3x^2-x^3+2x^4+3x^5+x^6))` -/
def P793049886938318823.Spec : Prop :=
  ∀ n, P793049886938318823.a n = A291411 n

theorem P793049886938318823.correct : P793049886938318823.Spec := by
  intro n
  simp only [A291411]

end A291411

/-! ## A291411.P8106609150460226942

`A072633(A037528(n+1))`
-/

namespace A291411.P8106609150460226942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072633 (A037528 (n + 1)).toNat

end

end A291411.P8106609150460226942

namespace A291411

/-- `A072633(A037528(n+1))` -/
def P8106609150460226942.Spec : Prop :=
  ∀ n, P8106609150460226942.a n = A291411 n

end A291411

/-! ## A291411.P4701668674950798235

`A027107(n)+A014386(A014377(n))`
-/

namespace A291411.P4701668674950798235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027107 n + A014386 (A014377 n).toNat

end

end A291411.P4701668674950798235

namespace A291411

/-- `A027107(n)+A014386(A014377(n))` -/
def P4701668674950798235.Spec : Prop :=
  ∀ n, P4701668674950798235.a n = A291411 n

end A291411

/-!
# A291412: p-INVERT of (1,1,0,0,0,0,...), where p(S) = 1 - S - 2 S^2 + S^3.

The programs for A291412, the canonical program `A291412.P16153796566924967136` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291412 has offset 0).

The definition of A291412 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291412.P16153796566924967136

`ogf((1+3x+3x^2-x^3-3x^4-x^5)/(1-x-3x^2-3x^3+x^4+3x^5+x^6))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291412

/-- `ogf((1+3x+3x^2-x^3-3x^4-x^5)/(1-x-3x^2-3x^3+x^4+3x^5+x^6))` -/
def P16153796566924967136.Spec : Prop :=
  ∀ n, P16153796566924967136.a n = A291412 n

theorem P16153796566924967136.correct : P16153796566924967136.Spec := by
  intro n
  simp only [A291412]

end A291412

/-! ## A291412.P15430475474231054146

`A221945(n)+A100196(A082134(n))`
-/

namespace A291412.P15430475474231054146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221945 n + A100196 (A082134 n).toNat

end

end A291412.P15430475474231054146

namespace A291412

/-- `A221945(n)+A100196(A082134(n))` -/
def P15430475474231054146.Spec : Prop :=
  ∀ n, P15430475474231054146.a n = A291412 n

end A291412

/-! ## A291412.P2205138737693191757

`A100196(∑[A172061(n)+A002260(n+1)])`
-/

namespace A291412.P2205138737693191757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172061 n + A002260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A291412.P2205138737693191757

namespace A291412

/-- `A100196(∑[A172061(n)+A002260(n+1)])` -/
def P2205138737693191757.Spec : Prop :=
  ∀ n, P2205138737693191757.a n = A291412 n

end A291412

/-!
# A291413: p-INVERT of (1,1,0,0,0,0,...), where p(S) = 1 - 3 S + S^2 + S^3.

The programs for A291413, the canonical program `A291413.P13406942313556613019` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291413 has offset 0).

The definition of A291413 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291413.P13406942313556613019

`ogf((3+2x-3x^2-4x^3-3x^4-x^5)/(1-3x-2x^2+3x^3+4x^4+3x^5+x^6))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291413

/-- `ogf((3+2x-3x^2-4x^3-3x^4-x^5)/(1-3x-2x^2+3x^3+4x^4+3x^5+x^6))` -/
def P13406942313556613019.Spec : Prop :=
  ∀ n, P13406942313556613019.a n = A291413 n

theorem P13406942313556613019.correct : P13406942313556613019.Spec := by
  intro n
  simp only [A291413]

end A291413

/-!
# A291414: p-INVERT of (1,1,0,0,0,0,...), where p(S) = 1 - 2 S + S^3.

The programs for A291414, the canonical program `A291414.P16798491747588077713` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291414 has offset 0).

The definition of A291414 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291414.P16798491747588077713

`ogf((2+2x-x^2-3x^3-3x^4-x^5)/(1-2x-2x^2+x^3+3x^4+3x^5+x^6))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291414

/-- `ogf((2+2x-x^2-3x^3-3x^4-x^5)/(1-2x-2x^2+x^3+3x^4+3x^5+x^6))` -/
def P16798491747588077713.Spec : Prop :=
  ∀ n, P16798491747588077713.a n = A291414 n

theorem P16798491747588077713.correct : P16798491747588077713.Spec := by
  intro n
  simp only [A291414]

end A291414

/-! ## A291414.P1598030693681552258

`A272642(n+2)-record[A212804(n)]`
-/

namespace A291414.P1598030693681552258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272642 (n + 2) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291414.P1598030693681552258

namespace A291414

/-- `A272642(n+2)-record[A212804(n)]` -/
def P1598030693681552258.Spec : Prop :=
  ∀ n, P1598030693681552258.a n = A291414 n

end A291414

/-! ## A291414.P4283341455160708773

`A272642(n+2)-A000045(n+2)`
-/

namespace A291414.P4283341455160708773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272642 (n + 2) - A000045 (n + 2)

end

end A291414.P4283341455160708773

namespace A291414

/-- `A272642(n+2)-A000045(n+2)` -/
def P4283341455160708773.Spec : Prop :=
  ∀ n, P4283341455160708773.a n = A291414 n

end A291414

/-! ## A291414.P9085626677730506595

`A272642(n+2)-Δ[A000071(n+3)]`
-/

namespace A291414.P9085626677730506595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272642 (n + 2) - (f1 (n + 1) - f1 n)

end

end A291414.P9085626677730506595

namespace A291414

/-- `A272642(n+2)-Δ[A000071(n+3)]` -/
def P9085626677730506595.Spec : Prop :=
  ∀ n, P9085626677730506595.a n = A291414 n

end A291414

/-! ## A291414.P10594454256681317891

`A272642(n+2)-(A000071(n+2)+1)`
-/

namespace A291414.P10594454256681317891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272642 (n + 2) - (A000071 (n + 2) + 1)

end

end A291414.P10594454256681317891

namespace A291414

/-- `A272642(n+2)-(A000071(n+2)+1)` -/
def P10594454256681317891.Spec : Prop :=
  ∀ n, P10594454256681317891.a n = A291414 n

end A291414

/-! ## A291414.P4634487702837343919

`Δ[A272362(n+1)-A000071(n+3)]`
-/

namespace A291414.P4634487702837343919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272362 (n + 1) - A000071 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291414.P4634487702837343919

namespace A291414

/-- `Δ[A272362(n+1)-A000071(n+3)]` -/
def P4634487702837343919.Spec : Prop :=
  ∀ n, P4634487702837343919.a n = A291414 n

end A291414

/-!
# A291415: p-INVERT of (1,1,0,0,0,0,...), where p(S) = 1 - 3 S + S^2.

The programs for A291415, the canonical program `A291415.P13907053411933568264` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291415 has offset 0).

The definition of A291415 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291415.P10585325759003800529

`ogf((3+2x-2x^2-x^3)/(1-3x-2x^2+2x^3+x^4))`
-/

namespace A291415.P10585325759003800529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 2, -2, -1] [1, -3, -2, 2, 1] n

end

end A291415.P10585325759003800529

namespace A291415

/-- `ogf((3+2x-2x^2-x^3)/(1-3x-2x^2+2x^3+x^4))` -/
def P10585325759003800529.Spec : Prop :=
  ∀ n, P10585325759003800529.a n = A291415 n

/-- Found by the tactic `generating_function`. -/
theorem P10585325759003800529.correct : P10585325759003800529.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291415, Nat.add_sub_cancel, A291415.P10585325759003800529.a, A291415.P13907053411933568264.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291415

/-! ## A291415.P13907053411933568264

`3*a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)` with `a(0)=3, a(1)=11, a(2)=37, a(3)=126`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291415

/-- `3*a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)` -/
def P13907053411933568264.Spec : Prop :=
  ∀ n, P13907053411933568264.a n = A291415 n

theorem P13907053411933568264.correct : P13907053411933568264.Spec := by
  intro n
  simp only [A291415]

end A291415

/-! ## A291415.P14655647788417621383

`Δ[ogf(1/(1-4x+x^2+4x^3-x^4-x^5))]`
-/

namespace A291415.P14655647788417621383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -4, 1, 4, -1, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291415.P14655647788417621383

namespace A291415

/-- `Δ[ogf(1/(1-4x+x^2+4x^3-x^4-x^5))]` -/
def P14655647788417621383.Spec : Prop :=
  ∀ n, P14655647788417621383.a n = A291415 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14655647788417621383.correct : P14655647788417621383.Spec := by
  sequence_tactic Tactics.keepers_merged [A291415] [A291415.P14655647788417621383.f1, A291415.P14655647788417621383.a, A291415.P13907053411933568264.a] []

end A291415

/-! ## A291415.P8367682625284780

`floor(ϕ*A091702(n+1))`
-/

namespace A291415.P8367682625284780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (A091702 (n + 1) : ℝ)⌋

end

end A291415.P8367682625284780

namespace A291415

/-- `floor(ϕ*A091702(n+1))` -/
def P8367682625284780.Spec : Prop :=
  ∀ n, P8367682625284780.a n = A291415 n

end A291415

/-! ## A291415.P13665579246724191980

`∑{#}[n, (-1)^(n-#)*C(n, #)*A291025(#)]`
-/

namespace A291415.P13665579246724191980
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A291025 k : ℚ)

end

end A291415.P13665579246724191980

namespace A291415

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A291025(#)]` -/
def P13665579246724191980.Spec : Prop :=
  ∀ n, P13665579246724191980.a n = (A291415 n : ℚ)

end A291415

/-!
# A291416: p-INVERT of (1,1,0,0,0,0,...), where p(S) = 1 - 4 S + S^2.

The programs for A291416, the canonical program `A291416.P8555953279805679067` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291416 has offset 0).

The definition of A291416 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291416.P2670828830060871718

`ogf((4+3x-2x^2-x^3)/(1-4x-3x^2+2x^3+x^4))`
-/

namespace A291416.P2670828830060871718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 3, -2, -1] [1, -4, -3, 2, 1] n

end

end A291416.P2670828830060871718

namespace A291416

/-- `ogf((4+3x-2x^2-x^3)/(1-4x-3x^2+2x^3+x^4))` -/
def P2670828830060871718.Spec : Prop :=
  ∀ n, P2670828830060871718.a n = A291416 n

/-- Found by the tactic `generating_function`. -/
theorem P2670828830060871718.correct : P2670828830060871718.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291416, Nat.add_sub_cancel, A291416.P2670828830060871718.a, A291416.P8555953279805679067.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291416

/-! ## A291416.P8555953279805679067

`4*a(n-1)+3*a(n-2)-2*a(n-3)-a(n-4)` with `a(0)=4, a(1)=19, a(2)=86, a(3)=392`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291416

/-- `4*a(n-1)+3*a(n-2)-2*a(n-3)-a(n-4)` -/
def P8555953279805679067.Spec : Prop :=
  ∀ n, P8555953279805679067.a n = A291416 n

theorem P8555953279805679067.correct : P8555953279805679067.Spec := by
  intro n
  simp only [A291416]

end A291416

/-! ## A291416.P9060428926905999567

`Δ[ogf(1/(1-5x+x^2+5x^3-x^4-x^5))]`
-/

namespace A291416.P9060428926905999567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -5, 1, 5, -1, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291416.P9060428926905999567

namespace A291416

/-- `Δ[ogf(1/(1-5x+x^2+5x^3-x^4-x^5))]` -/
def P9060428926905999567.Spec : Prop :=
  ∀ n, P9060428926905999567.a n = A291416 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9060428926905999567.correct : P9060428926905999567.Spec := by
  sequence_tactic Tactics.keepers_merged [A291416] [A291416.P9060428926905999567.f1, A291416.P9060428926905999567.a, A291416.P8555953279805679067.a] []

end A291416

/-! ## A291416.P7671370782210983885

`∑{#}[n, (-1)^(n-#)*C(n, #)*A291026(#)]`
-/

namespace A291416.P7671370782210983885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A291026 k : ℚ)

end

end A291416.P7671370782210983885

namespace A291416

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A291026(#)]` -/
def P7671370782210983885.Spec : Prop :=
  ∀ n, P7671370782210983885.a n = (A291416 n : ℚ)

end A291416

/-!
# A291417: p-INVERT of (1,1,0,0,0,0,...), where p(S) = 1 - 4 S + 2 S^2.

The programs for A291417, the canonical program `A291417.P13671963682114199419` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291417 has offset 0).

The definition of A291417 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291417.P2879243090134091060

`ogf((4+2x-4x^2-2x^3)/(1-4x-2x^2+4x^3+2x^4))`
-/

namespace A291417.P2879243090134091060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 2, -4, -2] [1, -4, -2, 4, 2] n

end

end A291417.P2879243090134091060

namespace A291417

/-- `ogf((4+2x-4x^2-2x^3)/(1-4x-2x^2+4x^3+2x^4))` -/
def P2879243090134091060.Spec : Prop :=
  ∀ n, P2879243090134091060.a n = A291417 n

/-- Found by the tactic `generating_function`. -/
theorem P2879243090134091060.correct : P2879243090134091060.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291417, Nat.add_sub_cancel, A291417.P2879243090134091060.a, A291417.P13671963682114199419.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291417

/-! ## A291417.P13671963682114199419

`4*a(n-1)+2*a(n-2)-4*a(n-3)-2*a(n-4)` with `a(0)=4, a(1)=18, a(2)=76, a(3)=322`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291417

/-- `4*a(n-1)+2*a(n-2)-4*a(n-3)-2*a(n-4)` -/
def P13671963682114199419.Spec : Prop :=
  ∀ n, P13671963682114199419.a n = A291417 n

theorem P13671963682114199419.correct : P13671963682114199419.Spec := by
  intro n
  simp only [A291417]

end A291417

/-! ## A291417.P38722056256559729

`Δ[ogf(1/(1-5x+2x^2+6x^3-2x^4-2x^5))]`
-/

namespace A291417.P38722056256559729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -5, 2, 6, -2, -2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291417.P38722056256559729

namespace A291417

/-- `Δ[ogf(1/(1-5x+2x^2+6x^3-2x^4-2x^5))]` -/
def P38722056256559729.Spec : Prop :=
  ∀ n, P38722056256559729.a n = A291417 n

/-- Found by the tactic `keepers_merged`. -/
theorem P38722056256559729.correct : P38722056256559729.Spec := by
  sequence_tactic Tactics.keepers_merged [A291417] [A291417.P38722056256559729.f1, A291417.P38722056256559729.a, A291417.P13671963682114199419.a] []

end A291417

/-! ## A291417.P2867726061250887395

`2*A291462(n)`
-/

namespace A291417.P2867726061250887395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A291462 n

end

end A291417.P2867726061250887395

namespace A291417

/-- `2*A291462(n)` -/
def P2867726061250887395.Spec : Prop :=
  ∀ n, P2867726061250887395.a n = A291417 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2867726061250887395.correct : P2867726061250887395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291417] [A291417.P2867726061250887395.a, A291417.P13671963682114199419.a] [A291462, A291462.P3655046076240758472.a]

end A291417

/-! ## A291417.P12662747351298625359

`A291462(n)+A291462(n%(n+1))`
-/

namespace A291417.P12662747351298625359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291462 n + A291462 (n % (n + 1))

end

end A291417.P12662747351298625359

namespace A291417

/-- `A291462(n)+A291462(n%(n+1))` -/
def P12662747351298625359.Spec : Prop :=
  ∀ n, P12662747351298625359.a n = A291417 n

end A291417

/-! ## A291417.P15413962473859466063

`A291462(sqrt(A000290(n)))+A291462(n)`
-/

namespace A291417.P15413962473859466063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291462 (SequenceMachineLib.roundAway (Real.sqrt (A000290 n : ℝ))).toNat + A291462 n

end

end A291417.P15413962473859466063

namespace A291417

/-- `A291462(sqrt(A000290(n)))+A291462(n)` -/
def P15413962473859466063.Spec : Prop :=
  ∀ n, P15413962473859466063.a n = A291417 n

end A291417

/-! ## A291417.P6142726573421734366

`A291462(n)+A291462(n)%A291416(n)`
-/

namespace A291417.P6142726573421734366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291462 n + Int.tmod (A291462 n) (A291416 n)

end

end A291417.P6142726573421734366

namespace A291417

/-- `A291462(n)+A291462(n)%A291416(n)` -/
def P6142726573421734366.Spec : Prop :=
  ∀ n, P6142726573421734366.a n = A291417 n

end A291417

/-! ## A291417.P13436883880418511036

`∑{#}[n, (-1)^(n-#)*C(n, #)*A291183(#)]`
-/

namespace A291417.P13436883880418511036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A291183 k : ℚ)

end

end A291417.P13436883880418511036

namespace A291417

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A291183(#)]` -/
def P13436883880418511036.Spec : Prop :=
  ∀ n, P13436883880418511036.a n = (A291417 n : ℚ)

end A291417

/-! ## A291417.P2991531084107940100

`A291462(A118759(n))+A291462(n)`
-/

namespace A291417.P2991531084107940100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291462 (A118759 n).toNat + A291462 n

end

end A291417.P2991531084107940100

namespace A291417

/-- `A291462(A118759(n))+A291462(n)` -/
def P2991531084107940100.Spec : Prop :=
  ∀ n, P2991531084107940100.a n = A291417 n

end A291417

/-! ## A291417.P12020244209601298308

`A291462(n)+record[A291462(A165252(n+1))]`
-/

namespace A291417.P12020244209601298308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291462 (A165252 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291462 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291417.P12020244209601298308

namespace A291417

/-- `A291462(n)+record[A291462(A165252(n+1))]` -/
def P12020244209601298308.Spec : Prop :=
  ∀ n, P12020244209601298308.a n = A291417 n

end A291417

/-!
# A291419: G.f. A(x) = Sum_{n>=0} a(n)*x^n satisfies A(x) = 1/(1 - a(0)*x^a(0)/(1 - a(1)*x^a(1)/(1 - a(2)*x^a(2)/(1 - ...)))), a continued fraction.

The programs for A291419, there is no canonical definition to state claims against.
-/

/-! ## A291419.P18354787402231965450

`A008679(A054185(n+1))`
-/

namespace A291419.P18354787402231965450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008679 (A054185 (n + 1)).toNat

end

end A291419.P18354787402231965450

/-! ## A291419.P17566876372054619132

`A100196(A299789(n)+A122452(n))`
-/

namespace A291419.P17566876372054619132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A299789 n + A122452 n).toNat

end

end A291419.P17566876372054619132

/-! ## A291419.P8578689375276316022

`A051742(A149620(n))`
-/

namespace A291419.P8578689375276316022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051742 (A149620 n).toNat

end

end A291419.P8578689375276316022

/-! ## A291419.P1672591587505532564

`A163563(A151477(n))`
-/

namespace A291419.P1672591587505532564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163563 (A151477 n).toNat

end

end A291419.P1672591587505532564

/-!
# A291421: G.f. A(x) satisfies: A( x - A(x)^2*(1 + A(x))^2 ) = x.

The programs for A291421, there is no canonical definition to state claims against.
-/

/-! ## A291421.P1079923582965480794

`A270428(A000165(n))-A014138(n)`
-/

namespace A291421.P1079923582965480794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270428 (A000165 n).toNat - A014138 n

end

end A291421.P1079923582965480794

/-!
# A291422: List of pairs of amicable numbers (m,n) where the sum of the pair is divisible by 10.

The programs for A291422, there is no canonical definition to state claims against.
-/

/-! ## A291422.P16664873844907252425

`A259180(A281196(n+1)^A064094(n))`
-/

namespace A291422.P16664873844907252425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259180 (SequenceMachineLib.roundAway ((A281196 (n + 1) : ℚ) ^ (A064094 n : ℤ))).toNat

end

end A291422.P16664873844907252425

/-! ## A291422.P1283921642945281477

`A259933(A077168(n+8))`
-/

namespace A291422.P1283921642945281477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259933 (A077168 (n + 8)).toNat

end

end A291422.P1283921642945281477

/-!
# A291423: The arithmetic function u(n,4,2).

The programs for A291423, there is no canonical definition to state claims against.
-/

/-! ## A291423.P7875344107638373828

`A291424(A008603(1+n))`
-/

namespace A291423.P7875344107638373828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291424 (A008603 (1 + n)).toNat

end

end A291423.P7875344107638373828

/-!
# A291430: The arithmetic function u(n,5,2).

The programs for A291430, there is no canonical definition to state claims against.
-/

/-! ## A291430.P12921355004150361595

`A257779(A291432(1+n))`
-/

namespace A291430.P12921355004150361595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257779 (A291432 (1 + n)).toNat

end

end A291430.P12921355004150361595

/-! ## A291430.P13862933785583589452

`A291571(A291436(n+1))`
-/

namespace A291430.P13862933785583589452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291571 (A291436 (n + 1)).toNat

end

end A291430.P13862933785583589452

/-! ## A291430.P6134963310613455551

`A328865(A291434(n+1))`
-/

namespace A291430.P6134963310613455551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328865 (A291434 (n + 1)).toNat

end

end A291430.P6134963310613455551

/-!
# A291431: The arithmetic function u(n,5,3).

The programs for A291431, there is no canonical definition to state claims against.
-/

/-! ## A291431.P7580108835239945444

`A056239(A085629(A291433(n+1)))`
-/

namespace A291431.P7580108835239945444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A085629 (A291433 (n + 1)).toNat).toNat

end

end A291431.P7580108835239945444

/-!
# A291436: The arithmetic function u(n,5,8).

The programs for A291436, there is no canonical definition to state claims against.
-/

/-! ## A291436.P2611116420053901618

`A291442(A291435(n+1))-A185284(A007606(n+1))`
-/

namespace A291436.P2611116420053901618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291442 (A291435 (n + 1)).toNat - A185284 (A007606 (n + 1)).toNat

end

end A291436.P2611116420053901618

/-! ## A291436.P14008203804521577954

`A291442(A291435(n+1)^A172363(n))`
-/

namespace A291436.P14008203804521577954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291442 (SequenceMachineLib.roundAway ((A291435 (n + 1) : ℚ) ^ (A172363 n : ℤ))).toNat

end

end A291436.P14008203804521577954

/-!
# A291437: Smallest m >= 0 such that (2*n)*3^m + 1 is prime, or -1 if no such value exists.

The programs for A291437, there is no canonical definition to state claims against.
-/

/-! ## A291437.P7287153472150099688

`A377364(n+1)%A383127(A050412(n+1))`
-/

namespace A291437.P7287153472150099688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A377364 (n + 1)) (A383127 (A050412 (n + 1)).toNat)

end

end A291437.P7287153472150099688

/-! ## A291437.P17583649330135691277

`A377364(n+1)%(A050412(n+1)^n)`
-/

namespace A291437.P17583649330135691277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A377364 (n + 1)) (A050412 (n + 1) ^ n)

end

end A291437.P17583649330135691277

/-! ## A291437.P4511188800234795343

`A377364(n+1)%A094088(A050412(n+1))`
-/

namespace A291437.P4511188800234795343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A377364 (n + 1)) (A094088 (A050412 (n + 1)).toNat)

end

end A291437.P4511188800234795343

/-! ## A291437.P15506948083475395854

`and(A001221(A144880(n+1)), A010450(2*(n+1)))`
-/

namespace A291437.P15506948083475395854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001221 (A144880 (n + 1)).toNat) (A010450 (2 * (n + 1)))

end

end A291437.P15506948083475395854

/-! ## A291437.P4732193985226764253

`A001057(A170924(A001651(n+1))%A119591(n+2))`
-/

namespace A291437.P4732193985226764253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (Int.tmod (A170924 (A001651 (n + 1)).toNat) (A119591 (n + 2))).toNat

end

end A291437.P4732193985226764253

/-!
# A291438: Smallest prime of the form (2*n)*3^m + 1 for some m >= 0, or -1 if no such prime exists.

The programs for A291438, there is no canonical definition to state claims against.
-/

/-! ## A291438.P3617620937598787681

`A020639(A164569(n+1)*A292848(n+1))`
-/

namespace A291438.P3617620937598787681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A164569 (n + 1) * A292848 (n + 1)).toNat

end

end A291438.P3617620937598787681

/-! ## A291438.P1064998100809897895

`A288212(A071274(n+1))%78`
-/

namespace A291438.P1064998100809897895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A288212 (A071274 (n + 1)).toNat) 78

end

end A291438.P1064998100809897895

/-!
# A291440: a(n) = pi(n^2) - pi(n)^2, where pi(n) = A000720(n).

The programs for A291440, the canonical program `A291440.P5300707734010347566` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291440 has offset 1).

The definition of A291440 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000720((n+1)²)-A000720(n+1)²` (program `A291440.P5300707734010347566`, by `A291440.P5300707734010347566.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A291440.P5300707734010347566

`A000720((n+1)²)-A000720(n+1)²`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A291440

/-- `A000720((n+1)²)-A000720(n+1)²` -/
def P5300707734010347566.Spec : Prop :=
  ∀ n, P5300707734010347566.a n = A291440 (n + 1)

theorem P5300707734010347566.correct : P5300707734010347566.Spec := by
  intro n
  simp only [A291440, Nat.add_sub_cancel]

end A291440

/-! ## A291440.P8273579406910269521

`A294508((n+1)*(n+2)/2)`
-/

namespace A291440.P8273579406910269521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294508 (SequenceMachineLib.roundAway (((n + 1) * (n + 2) : ℚ) / 2)).toNat

end

end A291440.P8273579406910269521

namespace A291440

/-- `A294508((n+1)*(n+2)/2)` -/
def P8273579406910269521.Spec : Prop :=
  ∀ n, P8273579406910269521.a n = A291440 (n + 1)

end A291440

/-! ## A291440.P13757712528506392883

`A168048(n+1)-A060303(n+1)`
-/

namespace A291440.P13757712528506392883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168048 (n + 1) - A060303 (n + 1)

end

end A291440.P13757712528506392883

namespace A291440

/-- `A168048(n+1)-A060303(n+1)` -/
def P13757712528506392883.Spec : Prop :=
  ∀ n, P13757712528506392883.a n = A291440 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13757712528506392883.correct : P13757712528506392883.Spec := by
  intro n
  simp only [A291440, Nat.add_sub_cancel, A291440.P13757712528506392883.a, A291440.P5300707734010347566.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A060303, A060303.P4896721407780703849.a, A168048, A168048.P5656807173339822994.a, A062298, A062298.P8226643735375377344.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A291440

/-! ## A291440.P15393727668008275232

`∑[A014085(n)]-A000720(n+1)²`
-/

namespace A291440.P15393727668008275232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014085 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000720 (n + 1) ^ 2

end

end A291440.P15393727668008275232

namespace A291440

/-- `∑[A014085(n)]-A000720(n+1)²` -/
def P15393727668008275232.Spec : Prop :=
  ∀ n, P15393727668008275232.a n = A291440 (n + 1)

end A291440

/-! ## A291440.P17491537593885975577

`∑[A014085(n)]-∑[A010051(n+1)]²`
-/

namespace A291440.P17491537593885975577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014085 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

end

end A291440.P17491537593885975577

namespace A291440

/-- `∑[A014085(n)]-∑[A010051(n+1)]²` -/
def P17491537593885975577.Spec : Prop :=
  ∀ n, P17491537593885975577.a n = A291440 (n + 1)

end A291440

/-! ## A291440.P1159315518233071268

`A038107(n+1)-A000720(n+1)²`
-/

namespace A291440.P1159315518233071268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038107 (n + 1) - A000720 (n + 1) ^ 2

end

end A291440.P1159315518233071268

namespace A291440

/-- `A038107(n+1)-A000720(n+1)²` -/
def P1159315518233071268.Spec : Prop :=
  ∀ n, P1159315518233071268.a n = A291440 (n + 1)

end A291440

/-! ## A291440.P15307876180756604220

`A038107(n+1)-A230980(n+1)²`
-/

namespace A291440.P15307876180756604220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038107 (n + 1) - A230980 (n + 1) ^ 2

end

end A291440.P15307876180756604220

namespace A291440

/-- `A038107(n+1)-A230980(n+1)²` -/
def P15307876180756604220.Spec : Prop :=
  ∀ n, P15307876180756604220.a n = A291440 (n + 1)

end A291440

/-! ## A291440.P2984841310754482404

`A038107(n+1)-∑[A010051(n+1)]²`
-/

namespace A291440.P2984841310754482404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038107 (n + 1) - (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A291440.P2984841310754482404

namespace A291440

/-- `A038107(n+1)-∑[A010051(n+1)]²` -/
def P2984841310754482404.Spec : Prop :=
  ∀ n, P2984841310754482404.a n = A291440 (n + 1)

end A291440

/-! ## A291440.P15736251360471794378

`A038107(n+1)-A000290(∑[A010051(n+1)])`
-/

namespace A291440.P15736251360471794378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038107 (n + 1) - A000290 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A291440.P15736251360471794378

namespace A291440

/-- `A038107(n+1)-A000290(∑[A010051(n+1)])` -/
def P15736251360471794378.Spec : Prop :=
  ∀ n, P15736251360471794378.a n = A291440 (n + 1)

end A291440

/-! ## A291440.P10602921837272148589

`A230980(A198442(2*(n+1)))-A230980(n+1)²`
-/

namespace A291440.P10602921837272148589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (A198442 (2 * (n + 1))).toNat - A230980 (n + 1) ^ 2

end

end A291440.P10602921837272148589

namespace A291440

/-- `A230980(A198442(2*(n+1)))-A230980(n+1)²` -/
def P10602921837272148589.Spec : Prop :=
  ∀ n, P10602921837272148589.a n = A291440 (n + 1)

end A291440

/-!
# A291441: Matula-Goebel numbers of orderless same-trees with all leaves equal to 1.

The programs for A291441, there is no canonical definition to state claims against.
-/

/-! ## A291441.P531636608184224960

`filter[A317705(n+1), A010055(#)]`
-/

namespace A291441.P531636608184224960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317705 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A291441.P531636608184224960

/-! ## A291441.P9234129274457678714

`filter[A318692(n+1), A010055(#)]`
-/

namespace A291441.P9234129274457678714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318692 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A291441.P9234129274457678714

/-! ## A291441.P12928985755310696282

`∩[A065200(n+1), A317705(n+1)]`
-/

namespace A291441.P12928985755310696282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065200 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317705 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291441.P12928985755310696282

/-! ## A291441.P9360005767210584207

`∩[A065200(n+1), A318692(n+1)]`
-/

namespace A291441.P9360005767210584207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065200 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318692 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291441.P9360005767210584207

/-!
# A291442: Matula-Goebel numbers of leaf-balanced trees.

The programs for A291442, there is no canonical definition to state claims against.
-/

/-! ## A291442.P1257718009740088607

`comp[eq[2, A191515(n+1)]]+1`
-/

namespace A291442.P1257718009740088607
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191515 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A291442.P1257718009740088607

/-! ## A291442.P2092825062843960038

`record[A298534(n+1)%A304364(n+1)]`
-/

namespace A291442.P2092825062843960038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A298534 (n + 1)) (A304364 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291442.P2092825062843960038

/-! ## A291442.P16746486058987483409

`A298534(n+1)+A185284(A108918(n+1))`
-/

namespace A291442.P16746486058987483409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298534 (n + 1) + A185284 (A108918 (n + 1)).toNat

end

end A291442.P16746486058987483409

/-!
# A291443: Number of leaf-balanced trees with n nodes.

The programs for A291443, there is no canonical definition to state claims against.
-/

/-! ## A291443.P14165221801347219502

`A292043(n)+A276571(round(exp(n-γ)))`
-/

namespace A291443.P14165221801347219502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292043 n + A276571 (SequenceMachineLib.roundAway (Real.exp ((n : ℝ) - Real.eulerMascheroniConstant))).toNat

end

end A291443.P14165221801347219502

/-! ## A291443.P8185602363539367088

`A002024(A026134(n+1)-2%(n+1)+1)-1`
-/

namespace A291443.P8185602363539367088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A026134 (n + 1) - ((2 % (n + 1) : ℕ) : ℤ) + 1).toNat - 1

end

end A291443.P8185602363539367088

/-! ## A291443.P360695775785515798

`A319856(A000055(n))+A089259(n)`
-/

namespace A291443.P360695775785515798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319856 (A000055 n).toNat + A089259 n

end

end A291443.P360695775785515798

/-! ## A291443.P14592584853357296698

`A003056(A126285(n)-A014258(n))`
-/

namespace A291443.P14592584853357296698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A126285 n - A014258 n).toNat

end

end A291443.P14592584853357296698

/-! ## A291443.P9559671341100500555

`A082447(A209399(n+1)+A007463(n))`
-/

namespace A291443.P9559671341100500555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082447 (A209399 (n + 1) + A007463 n).toNat

end

end A291443.P9559671341100500555

/-!
# A291445: Number of permutations s_1,s_2,...,s_n of 1,2,...,n such that for all j=1,2,...,n, Sum_{i=1..j} s_i divides Sum_{i=1..j} s_i^3.

The programs for A291445, there is no canonical definition to state claims against.
-/

/-! ## A291445.P14729768619746619881

`A291518(n+1)`
-/

namespace A291445.P14729768619746619881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291518 (n + 1)

end

end A291445.P14729768619746619881

/-!
# A291446: Squarefree triprimes of the form p*q*r such that p + q + r + 1 is prime.

The programs for A291446, there is no canonical definition to state claims against.
-/

/-! ## A291446.P10956871971610467354

`A160352(lt[A015723(2*n+3), A248983(3*(n+1))])`
-/

namespace A291446.P10956871971610467354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015723 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248983 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160352 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A291446.P10956871971610467354

/-! ## A291446.P16760189283534351275

`A007304(A107947(n+1)%A006075(2*n+5))`
-/

namespace A291446.P16760189283534351275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007304 (Int.tmod (A107947 (n + 1)) (A006075 (2 * n + 5))).toNat

end

end A291446.P16760189283534351275

/-! ## A291446.P7460321783620864794

`∩[A053330(n+1), A058825(n+1)]`
-/

namespace A291446.P7460321783620864794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291446.P7460321783620864794

/-!
# A291448: Triangle read by rows, denominators of coefficients (in rising powers) of rational polynomials P(n,x) such that Integral_{x=0..1} P'(n,x) = BernoulliMedian(n).

The programs for A291448, there is no canonical definition to state claims against.
-/

/-! ## A291448.P620872751611897599

`A158405(A152271(n))%A325809(A324184(2*n))`
-/

namespace A291448.P620872751611897599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A158405 (A152271 n).toNat) (A325809 (A324184 (2 * n)).toNat)

end

end A291448.P620872751611897599

/-! ## A291448.P14526853832935263628

`and(A171172(A133265(n)), A256265(2*(n+1)))`
-/

namespace A291448.P14526853832935263628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A171172 (A133265 n).toNat) (A256265 (2 * (n + 1)))

end

end A291448.P14526853832935263628

/-! ## A291448.P13367220295235975174

`A089026(or(A176289(n), A293497(n)))`
-/

namespace A291448.P13367220295235975174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089026 (Int.lor (A176289 n) (A293497 n)).toNat

end

end A291448.P13367220295235975174

/-! ## A291448.P861829576916333106

`A005811(A290111(col(floor(n/2)^(n%2))))`
-/

namespace A291448.P861829576916333106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (A290111 (SequenceMachineLib.triCol (⌊(n : ℚ) / 2⌋ ^ (n % 2)).toNat)).toNat

end

end A291448.P861829576916333106

/-! ## A291448.P1054311916282956245

`A171172(n+1)^A007814(A276086(n))`
-/

namespace A291448.P1054311916282956245
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A171172 (n + 1) : ℚ) ^ (A007814 (A276086 n).toNat : ℤ)

end

end A291448.P1054311916282956245

/-!
# A291450: Denominators of Integral_{x=0..1} P(n, x)^3 with P(n, x) = Sum_{k=0..n}(-1)^(n-k)* Stirling2(n, k)*k!*x^k.

The programs for A291450, there is no canonical definition to state claims against.
-/

/-! ## A291450.P8600995551288466793

`A051719(A007953(a(n-1)))` with `a(0)=1`
-/

namespace A291450.P8600995551288466793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A051719 (A007953 (a (n - 1)).toNat).toNat

end

end A291450.P8600995551288466793

/-!
# A291451: Triangle read by rows, expansion of e.g.f. exp(x*(exp(z)/3 + 2*exp(-z/2)* cos(z*sqrt(3)/2)/3 - 1)), nonzero coefficients of z.

The programs for A291451, there is no canonical definition to state claims against.
-/

/-! ## A291451.P7391413307303916906

`A278073(n)/A233543(n)`
-/

namespace A291451.P7391413307303916906
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A278073 n : ℚ) / (A233543 n : ℚ)

end

end A291451.P7391413307303916906

/-! ## A291451.P17858978969086591786

`A278073(n)/A002262(n)!`
-/

namespace A291451.P17858978969086591786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A278073 n : ℚ) / (Nat.factorial (A002262 n).toNat : ℚ)

end

end A291451.P17858978969086591786

/-! ## A291451.P10906868573261410987

`A278073(n)/A163351(n)!`
-/

namespace A291451.P10906868573261410987
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A278073 n : ℚ) / (Nat.factorial (A163351 n).toNat : ℚ)

end

end A291451.P10906868573261410987

/-! ## A291451.P2663732413322390715

`A278073(n)/A166352(n)!`
-/

namespace A291451.P2663732413322390715
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A278073 n : ℚ) / (Nat.factorial (A166352 n).toNat : ℚ)

end

end A291451.P2663732413322390715

/-! ## A291451.P225818902330893388

`A278073(n)/A329221(n)!`
-/

namespace A291451.P225818902330893388
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A278073 n : ℚ) / (Nat.factorial (A329221 n).toNat : ℚ)

end

end A291451.P225818902330893388

/-!
# A291452: Triangle read by rows, expansion of e.g.f. exp(x*(cos(z) + cosh(z) - 2)/2), nonzero coefficients of z.

The programs for A291452, there is no canonical definition to state claims against.
-/

/-! ## A291452.P3134557302530026305

`A278074(n)/A233543(n)`
-/

namespace A291452.P3134557302530026305
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A278074 n : ℚ) / (A233543 n : ℚ)

end

end A291452.P3134557302530026305

/-! ## A291452.P717009603795491253

`A278074(n)/A002262(n)!`
-/

namespace A291452.P717009603795491253
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A278074 n : ℚ) / (Nat.factorial (A002262 n).toNat : ℚ)

end

end A291452.P717009603795491253

/-! ## A291452.P11907844559290262502

`A278074(n)/A163351(n)!`
-/

namespace A291452.P11907844559290262502
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A278074 n : ℚ) / (Nat.factorial (A163351 n).toNat : ℚ)

end

end A291452.P11907844559290262502

/-! ## A291452.P4380597098091387381

`A278074(n)/A329221(n)!`
-/

namespace A291452.P4380597098091387381
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A278074 n : ℚ) / (Nat.factorial (A329221 n).toNat : ℚ)

end

end A291452.P4380597098091387381

/-! ## A291452.P13733239376378839085

`A278074(n)/A144328(n+1)!`
-/

namespace A291452.P13733239376378839085
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A278074 n : ℚ) / (Nat.factorial (A144328 (n + 1)).toNat : ℚ)

end

end A291452.P13733239376378839085

/-!
# A291454: Number of half tones between successive pitches in a major scale.

The programs for A291454, the canonical program `A291454.P6015154956613532526` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291454 has offset 1).

The definition of A291454 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291454.P6015154956613532526

`floor(12*(n+2)/7-floor(12*(n+1)/7))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291454

/-- `floor(12*(n+2)/7-floor(12*(n+1)/7))` -/
def P6015154956613532526.Spec : Prop :=
  ∀ n, P6015154956613532526.a n = A291454 (n + 1)

theorem P6015154956613532526.correct : P6015154956613532526.Spec := by
  intro n
  simp only [A291454, Nat.add_sub_cancel]

end A291454

/-!
# A291456: a(n) = (n!)^6 * Sum_{i=1..n} 1/i^6.

The programs for A291456, there is no canonical definition to state claims against.
-/

/-! ## A291456.P13824858993729512377

`A291556(eq[6, A025581(n)])`
-/

namespace A291456.P13824858993729512377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291556 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A291456.P13824858993729512377

/-!
# A291457: Numbers n having a proper divisor d such that sigma(n) - k*d = k*n. Case k = 3.

The programs for A291457, there is no canonical definition to state claims against.
-/

/-! ## A291457.P12875047283896122590

`A068403(record[A178696(n)])`
-/

namespace A291457.P12875047283896122590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178696 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068403 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A291457.P12875047283896122590

/-!
# A291458: Numbers n having a proper divisor d such that sigma(n) - k*d = k*n. Case k = 4.

The programs for A291458, there is no canonical definition to state claims against.
-/

/-! ## A291458.P2882591880931642663

`A068404(∑{e}[A335618(n+1), #])`
-/

namespace A291458.P2882591880931642663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335618 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068404 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A291458.P2882591880931642663

/-!
# A291460: Even numbers m whose decimal expansion contains the decimal expansion of the greatest odd divisor of m as a substring.

The programs for A291460, there is no canonical definition to state claims against.
-/

/-! ## A291460.P5461231253444848742

`A000079(n+4)*A110874(A161705(n))`
-/

namespace A291460.P5461231253444848742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 4) * A110874 (A161705 n).toNat

end

end A291460.P5461231253444848742

/-! ## A291460.P18356604512057282905

`record[A322328(A125006(n+1)*A250120(n))]`
-/

namespace A291460.P18356604512057282905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322328 (A125006 (n + 1) * A250120 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291460.P18356604512057282905

/-!
# A291461: Kaprekar triples: q^3 = x*10^2n + y*10^n + z, with q = x + y + z and 10^n > q > 10^(n-1) (q = 1 allowed for n = 1).

The programs for A291461, there is no canonical definition to state claims against.
-/

/-! ## A291461.P16033911419452898095

`A006887(n+1)^3`
-/

namespace A291461.P16033911419452898095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006887 (n + 1) ^ 3

end

end A291461.P16033911419452898095

/-! ## A291461.P9577765693553399334

`A006887(Δ[n²]-n)²*A006887(n+1)`
-/

namespace A291461.P9577765693553399334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006887 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat ^ 2 * A006887 (n + 1)

end

end A291461.P9577765693553399334

/-! ## A291461.P7176092099286319391

`A000578(A006887(n+1))`
-/

namespace A291461.P7176092099286319391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A006887 (n + 1)).toNat

end

end A291461.P7176092099286319391

/-!
# A291462: a(n) = (1/2)*A291417(n).

The programs for A291462, the canonical program `A291462.P3655046076240758472` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291462 has offset 0).

The definition of A291462 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291462.P3514524782388098268

`ogf((2+x-2x^2-x^3)/(1-4x-2x^2+4x^3+2x^4))`
-/

namespace A291462.P3514524782388098268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, -2, -1] [1, -4, -2, 4, 2] n

end

end A291462.P3514524782388098268

namespace A291462

/-- `ogf((2+x-2x^2-x^3)/(1-4x-2x^2+4x^3+2x^4))` -/
def P3514524782388098268.Spec : Prop :=
  ∀ n, P3514524782388098268.a n = A291462 n

/-- Found by the tactic `generating_function`. -/
theorem P3514524782388098268.correct : P3514524782388098268.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291462, Nat.add_sub_cancel, A291462.P3514524782388098268.a, A291462.P3655046076240758472.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291462

/-! ## A291462.P3655046076240758472

`4*a(n-1)+2*a(n-2)-4*a(n-3)-2*a(n-4)` with `a(0)=2, a(1)=9, a(2)=38, a(3)=161`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291462

/-- `4*a(n-1)+2*a(n-2)-4*a(n-3)-2*a(n-4)` -/
def P3655046076240758472.Spec : Prop :=
  ∀ n, P3655046076240758472.a n = A291462 n

theorem P3655046076240758472.correct : P3655046076240758472.Spec := by
  intro n
  simp only [A291462]

end A291462

/-! ## A291462.P18396464211160187709

`1/2*A291417(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A291462.P18396464211160187709
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A291417 n : ℚ)

end

end A291462.P18396464211160187709

namespace A291462

/-- `1/2*A291417(n)` -/
def P18396464211160187709.Spec : Prop :=
  ∀ n, P18396464211160187709.a n = (A291462 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18396464211160187709.correct : P18396464211160187709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291462] [A291462.P18396464211160187709.a, A291462.P3655046076240758472.a] [A291417, A291417.P13671963682114199419.a]

end A291462

/-! ## A291462.P3621312502998289807

`A291417(n)/2`
-/

namespace A291462.P3621312502998289807
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A291417 n : ℚ) / 2

end

end A291462.P3621312502998289807

namespace A291462

/-- `A291417(n)/2` -/
def P3621312502998289807.Spec : Prop :=
  ∀ n, P3621312502998289807.a n = (A291462 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3621312502998289807.correct : P3621312502998289807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291462] [A291462.P3621312502998289807.a, A291462.P3655046076240758472.a] [A291417, A291417.P13671963682114199419.a]

end A291462

/-!
# A291463: a(n) is the product of n-th prime number with the distance to the next prime.

The programs for A291463, the canonical program `A291463.P14308935140851577628` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291463 has offset 1).

The definition of A291463 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291463.P14308935140851577628

`A000040(n+1)*A001223(n+1)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A291463

/-- `A000040(n+1)*A001223(n+1)` -/
def P14308935140851577628.Spec : Prop :=
  ∀ n, P14308935140851577628.a n = A291463 (n + 1)

theorem P14308935140851577628.correct : P14308935140851577628.Spec := by
  intro n
  simp only [A291463, Nat.add_sub_cancel]

end A291463

/-! ## A291463.P15733667491595620880

`A000040(n+1)*(A000040(n+2)-A000040(n+1))`
-/

namespace A291463.P15733667491595620880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * (A000040 (n + 2) - A000040 (n + 1))

end

end A291463.P15733667491595620880

namespace A291463

/-- `A000040(n+1)*(A000040(n+2)-A000040(n+1))` -/
def P15733667491595620880.Spec : Prop :=
  ∀ n, P15733667491595620880.a n = A291463 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15733667491595620880.correct : P15733667491595620880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291463] [A291463.P15733667491595620880.a, A291463.P14308935140851577628.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a]

end A291463

/-! ## A291463.P15145188994385815790

`2*A392034(1+n)`
-/

namespace A291463.P15145188994385815790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A392034 (1 + n)

end

end A291463.P15145188994385815790

namespace A291463

/-- `2*A392034(1+n)` -/
def P15145188994385815790.Spec : Prop :=
  ∀ n, P15145188994385815790.a n = A291463 (n + 1)

end A291463

/-! ## A291463.P3094032264357016059

`Δ[A007504(n)]*A001223(n+1)`
-/

namespace A291463.P3094032264357016059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A001223 (n + 1)

end

end A291463.P3094032264357016059

namespace A291463

/-- `Δ[A007504(n)]*A001223(n+1)` -/
def P3094032264357016059.Spec : Prop :=
  ∀ n, P3094032264357016059.a n = A291463 (n + 1)

end A291463

/-! ## A291463.P14107452799370229763

`lcm(Δ[A022837(n)], A001223(n+1))`
-/

namespace A291463.P14107452799370229763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022837 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A001223 (n + 1))

end

end A291463.P14107452799370229763

namespace A291463

/-- `lcm(Δ[A022837(n)], A001223(n+1))` -/
def P14107452799370229763.Spec : Prop :=
  ∀ n, (P14107452799370229763.a n : ℤ) = A291463 (n + 1)

end A291463

/-! ## A291463.P9733597840415089974

`A392034(n+1)+A392034(n+1)`
-/

namespace A291463.P9733597840415089974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392034 (n + 1) + A392034 (n + 1)

end

end A291463.P9733597840415089974

namespace A291463

/-- `A392034(n+1)+A392034(n+1)` -/
def P9733597840415089974.Spec : Prop :=
  ∀ n, P9733597840415089974.a n = A291463 (n + 1)

end A291463

/-! ## A291463.P11900559929383774770

`A006094(n+1)-A001248(n+1)`
-/

namespace A291463.P11900559929383774770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006094 (n + 1) - A001248 (n + 1)

end

end A291463.P11900559929383774770

namespace A291463

/-- `A006094(n+1)-A001248(n+1)` -/
def P11900559929383774770.Spec : Prop :=
  ∀ n, P11900559929383774770.a n = A291463 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11900559929383774770.correct : P11900559929383774770.Spec := by
  intro n
  simp only [A291463, Nat.add_sub_cancel, A291463.P11900559929383774770.a, A291463.P14308935140851577628.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A001248, A001248.P16278241061688229202.a, A006094, A006094.P10257567645245129766.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A291463

/-! ## A291463.P16852935327149894857

`A037166(n+1)-A036689(n+1)`
-/

namespace A291463.P16852935327149894857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037166 (n + 1) - A036689 (n + 1)

end

end A291463.P16852935327149894857

namespace A291463

/-- `A037166(n+1)-A036689(n+1)` -/
def P16852935327149894857.Spec : Prop :=
  ∀ n, P16852935327149894857.a n = A291463 (n + 1)

end A291463

/-! ## A291463.P17300794793585829437

`A037167(n+1)-A062235(n+1)`
-/

namespace A291463.P17300794793585829437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037167 (n + 1) - A062235 (n + 1)

end

end A291463.P17300794793585829437

namespace A291463

/-- `A037167(n+1)-A062235(n+1)` -/
def P17300794793585829437.Spec : Prop :=
  ∀ n, P17300794793585829437.a n = A291463 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17300794793585829437.correct : P17300794793585829437.Spec := by
  intro n
  simp only [A291463, Nat.add_sub_cancel, A291463.P17300794793585829437.a, A291463.P14308935140851577628.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A037167, A037167.P4374457487449018136.a, A062235, A062235.P13673509665247740832.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A291463

/-! ## A291463.P9026648723581426989

`A069482(n+1)-A048852(n+1)`
-/

namespace A291463.P9026648723581426989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069482 (n + 1) - A048852 (n + 1)

end

end A291463.P9026648723581426989

namespace A291463

/-- `A069482(n+1)-A048852(n+1)` -/
def P9026648723581426989.Spec : Prop :=
  ∀ n, P9026648723581426989.a n = A291463 (n + 1)

end A291463

/-! ## A291463.P5748818838358749050

`A123134(n+1)-A036690(n+1)`
-/

namespace A291463.P5748818838358749050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123134 (n + 1) - A036690 (n + 1)

end

end A291463.P5748818838358749050

namespace A291463

/-- `A123134(n+1)-A036690(n+1)` -/
def P5748818838358749050.Spec : Prop :=
  ∀ n, P5748818838358749050.a n = A291463 (n + 1)

end A291463

/-! ## A291463.P2757497130157146520

`A286624(n+1)-A060800(n+1)`
-/

namespace A291463.P2757497130157146520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286624 (n + 1) - A060800 (n + 1)

end

end A291463.P2757497130157146520

namespace A291463

/-- `A286624(n+1)-A060800(n+1)` -/
def P2757497130157146520.Spec : Prop :=
  ∀ n, P2757497130157146520.a n = A291463 (n + 1)

end A291463

/-! ## A291463.P12997759341958031645

`A084856(n+1)-A393202(n+1)`
-/

namespace A291463.P12997759341958031645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084856 (n + 1) - A393202 (n + 1)

end

end A291463.P12997759341958031645

namespace A291463

/-- `A084856(n+1)-A393202(n+1)` -/
def P12997759341958031645.Spec : Prop :=
  ∀ n, P12997759341958031645.a n = A291463 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12997759341958031645.correct : P12997759341958031645.Spec := by
  intro n
  simp only [A291463, Nat.add_sub_cancel, A291463.P12997759341958031645.a, A291463.P14308935140851577628.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A084856, A084856.P17326876538272872775.a, A393202, A393202.P8725241224376797018.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A291463

/-! ## A291463.P1538343155953578395

`A345727(n+1)-A352851(n+1)`
-/

namespace A291463.P1538343155953578395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345727 (n + 1) - A352851 (n + 1)

end

end A291463.P1538343155953578395

namespace A291463

/-- `A345727(n+1)-A352851(n+1)` -/
def P1538343155953578395.Spec : Prop :=
  ∀ n, P1538343155953578395.a n = A291463 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1538343155953578395.correct : P1538343155953578395.Spec := by
  intro n
  simp only [A291463, Nat.add_sub_cancel, A291463.P1538343155953578395.a, A291463.P14308935140851577628.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A345727, A345727.P3884411863800253257.a, A352851, A352851.P9611710498335111080.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A291463

/-! ## A291463.P17589139026655638778

`A006094(n+1)-Δ[A007504(n)]²`
-/

namespace A291463.P17589139026655638778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006094 (n + 1) - (f1 (n + 1) - f1 n) ^ 2

end

end A291463.P17589139026655638778

namespace A291463

/-- `A006094(n+1)-Δ[A007504(n)]²` -/
def P17589139026655638778.Spec : Prop :=
  ∀ n, P17589139026655638778.a n = A291463 (n + 1)

end A291463

/-! ## A291463.P5428666852414225786

`A006094(n+1)-A000040(n+1)²`
-/

namespace A291463.P5428666852414225786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006094 (n + 1) - A000040 (n + 1) ^ 2

end

end A291463.P5428666852414225786

namespace A291463

/-- `A006094(n+1)-A000040(n+1)²` -/
def P5428666852414225786.Spec : Prop :=
  ∀ n, P5428666852414225786.a n = A291463 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5428666852414225786.correct : P5428666852414225786.Spec := by
  intro n
  simp only [A291463, Nat.add_sub_cancel, A291463.P5428666852414225786.a, A291463.P14308935140851577628.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A006094, A006094.P10257567645245129766.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A291463

/-! ## A291463.P15674432540457970163

`log2(A218075(n+1))*A000040(n+1)`
-/

namespace A291463.P15674432540457970163
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A218075 (n + 1) : ℝ) * (A000040 (n + 1) : ℝ)

end

end A291463.P15674432540457970163

namespace A291463

/-- `log2(A218075(n+1))*A000040(n+1)` -/
def P15674432540457970163.Spec : Prop :=
  ∀ n, P15674432540457970163.a n = (A291463 (n + 1) : ℝ)

end A291463

/-! ## A291463.P26110209727373117

`(A006093(n+1)+1)*A001223(n+1)`
-/

namespace A291463.P26110209727373117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006093 (n + 1) + 1) * A001223 (n + 1)

end

end A291463.P26110209727373117

namespace A291463

/-- `(A006093(n+1)+1)*A001223(n+1)` -/
def P26110209727373117.Spec : Prop :=
  ∀ n, P26110209727373117.a n = A291463 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P26110209727373117.correct : P26110209727373117.Spec := by
  intro n
  simp only [A291463, Nat.add_sub_cancel, A291463.P26110209727373117.a, A291463.P14308935140851577628.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A006093, A006093.P2906174024863549003.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A291463

/-! ## A291463.P3960494297193757359

`(A046933(n+1)+1)*A000040(n+1)`
-/

namespace A291463.P3960494297193757359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A046933 (n + 1) + 1) * A000040 (n + 1)

end

end A291463.P3960494297193757359

namespace A291463

/-- `(A046933(n+1)+1)*A000040(n+1)` -/
def P3960494297193757359.Spec : Prop :=
  ∀ n, P3960494297193757359.a n = A291463 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3960494297193757359.correct : P3960494297193757359.Spec := by
  intro n
  simp only [A291463, Nat.add_sub_cancel, A291463.P3960494297193757359.a, A291463.P14308935140851577628.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A046933, A046933.P9479947770746769512.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A291463

/-! ## A291463.P5665854333951510631

`(A008864(n+1)-1)*A001223(n+1)`
-/

namespace A291463.P5665854333951510631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008864 (n + 1) - 1) * A001223 (n + 1)

end

end A291463.P5665854333951510631

namespace A291463

/-- `(A008864(n+1)-1)*A001223(n+1)` -/
def P5665854333951510631.Spec : Prop :=
  ∀ n, P5665854333951510631.a n = A291463 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5665854333951510631.correct : P5665854333951510631.Spec := by
  intro n
  simp only [A291463, Nat.add_sub_cancel, A291463.P5665854333951510631.a, A291463.P14308935140851577628.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A291463

/-!
# A291474: The arithmetic function u(n,7,2).

The programs for A291474, there is no canonical definition to state claims against.
-/

/-! ## A291474.P21914167447994782

`A291579(A291478(n+1)%A209432(n+1))`
-/

namespace A291474.P21914167447994782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291579 (Int.tmod (A291478 (n + 1)) (A209432 (n + 1))).toNat

end

end A291474.P21914167447994782

/-!
# A291481: Number of terms of A293630 at stage n.

The programs for A291481, there is no canonical definition to state claims against.
-/

/-! ## A291481.P13106226911126074476

`(1+A293630(a(n-1)))*a(n-1)-A293630(a(n-1))` with `a(0)=2`
-/

namespace A291481.P13106226911126074476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (1 + A293630 (a (n - 1)).toNat) * a (n - 1) - A293630 (a (n - 1)).toNat

end

end A291481.P13106226911126074476

/-! ## A291481.P1390830102612420595

`A103391(∏[p?[A078711(n+1)]])`
-/

namespace A291481.P1390830102612420595
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078711 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103391 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A291481.P1390830102612420595

/-!
# A291482: Expansion of e.g.f. arcsin(x)*exp(x).

The programs for A291482, there is no canonical definition to state claims against.
-/

/-! ## A291482.P1885951596975588601

`∑{#}[n, C(n, #)*A177145(#)]`
-/

namespace A291482.P1885951596975588601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A177145 k

end

end A291482.P1885951596975588601

/-! ## A291482.P14516093307951125403

`A081919(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A291482.P14516093307951125403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A081919 (n - 1) + a (n - 1)

end

end A291482.P14516093307951125403

/-! ## A291482.P3635040539538628417

`∑[A081919(n)]-A081919(n)`
-/

namespace A291482.P3635040539538628417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081919 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A081919 n

end

end A291482.P3635040539538628417

/-!
# A291484: Expansion of e.g.f. arctanh(x)*exp(x).

The programs for A291484, there is no canonical definition to state claims against.
-/

/-! ## A291484.P4922534020423899121

`∑[(n-1)*(n-2)*a(n-2)+1]` with `a(0)=0, a(1)=1`
-/

namespace A291484.P4922534020423899121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  ((n : ℤ) - 1) * (((n : ℤ) - 2) * f1 (n - 2)) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291484.P4922534020423899121

/-! ## A291484.P11410714917539878620

`A087208(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A291484.P11410714917539878620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A087208 (n - 1) + a (n - 1)

end

end A291484.P11410714917539878620

/-! ## A291484.P5793766549372466671

`∑[(n-1)*a(n-1)+1]-A263102(n)` with `a(0)=0`
-/

namespace A291484.P5793766549372466671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  ((n : ℤ) - 1) * f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A263102 n

end

end A291484.P5793766549372466671

/-! ## A291484.P7990547393019464954

`A002104(n)-A263102(n)`
-/

namespace A291484.P7990547393019464954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002104 n - A263102 n

end

end A291484.P7990547393019464954

/-! ## A291484.P13081175607624307781

`(∑[A054091(n)]-1)/2-A263102(n)`
-/

namespace A291484.P13081175607624307781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054091 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j - 1 : ℤ) : ℚ) / 2 - (A263102 n : ℚ)

end

end A291484.P13081175607624307781

/-! ## A291484.P8632328287529813607

`∑[n]+2*A002807(n)-A263102(n)`
-/

namespace A291484.P8632328287529813607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + 2 * A002807 n - A263102 n

end

end A291484.P8632328287529813607

/-! ## A291484.P16048529919048673801

`A009416(n)+A263102(n)+A177699(n)`
-/

namespace A291484.P16048529919048673801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009416 n + (A263102 n + A177699 n)

end

end A291484.P16048529919048673801

/-! ## A291484.P3812650970967668202

`A177699(n)+A002104(n-A237420(n))`
-/

namespace A291484.P3812650970967668202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177699 n + A002104 ((n : ℤ) - A237420 n).toNat

end

end A291484.P3812650970967668202

/-! ## A291484.P10519376759070703598

`A177699(n)-(A002104(A237420(n))-A002104(n))`
-/

namespace A291484.P10519376759070703598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177699 n - (A002104 (A237420 n).toNat - A002104 n)

end

end A291484.P10519376759070703598

/-! ## A291484.P11802823702757671717

`(A166358(n+1)-1)/(n+1)`
-/

namespace A291484.P11802823702757671717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166358 (n + 1) - 1 : ℚ) / (n + 1 : ℚ)

end

end A291484.P11802823702757671717

/-!
# A291485: Numbers m such that sigma(x) = m*(m+1)/2 has at least one solution.

The programs for A291485, the canonical program `A291485.P3190505718156892050` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291485 has offset 1).

The definition of A291485 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A291485.P3190505718156892050

`lt[0, A175192(C(n+2, 2))]+1`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A291485

/-- `lt[0, A175192(C(n+2, 2))]+1` -/
def P3190505718156892050.Spec : Prop :=
  ∀ n, (P3190505718156892050.a n : ℤ) = A291485 (n + 1)

theorem P3190505718156892050.correct : P3190505718156892050.Spec := by
  intro n
  simp only [A291485, Nat.add_sub_cancel]

end A291485

/-! ## A291485.P6809248616464604122

`eq[1, A175192(C(n+1, 2)+n+1)]+1`
-/

namespace A291485.P6809248616464604122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175192 (Nat.choose (n + 1) 2 + (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A291485.P6809248616464604122

namespace A291485

/-- `eq[1, A175192(C(n+1, 2)+n+1)]+1` -/
def P6809248616464604122.Spec : Prop :=
  ∀ n, (P6809248616464604122.a n : ℤ) = A291485 (n + 1)

end A291485

/-! ## A291485.P9517292235059235248

`lt[0, A175192(A000096(n)+1)]+1`
-/

namespace A291485.P9517292235059235248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175192 (A000096 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A291485.P9517292235059235248

namespace A291485

/-- `lt[0, A175192(A000096(n)+1)]+1` -/
def P9517292235059235248.Spec : Prop :=
  ∀ n, (P9517292235059235248.a n : ℤ) = A291485 (n + 1)

end A291485

/-! ## A291485.P7169542682520362602

`eq[1, A175192(A000217(n+1))]+1`
-/

namespace A291485.P7169542682520362602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175192 (A000217 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A291485.P7169542682520362602

namespace A291485

/-- `eq[1, A175192(A000217(n+1))]+1` -/
def P7169542682520362602.Spec : Prop :=
  ∀ n, (P7169542682520362602.a n : ℤ) = A291485 (n + 1)

end A291485

/-! ## A291485.P5451966356805376821

`lt[0, A175192(n+A000124(n))]+1`
-/

namespace A291485.P5451966356805376821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175192 ((n : ℤ) + A000124 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A291485.P5451966356805376821

namespace A291485

/-- `lt[0, A175192(n+A000124(n))]+1` -/
def P5451966356805376821.Spec : Prop :=
  ∀ n, (P5451966356805376821.a n : ℤ) = A291485 (n + 1)

end A291485

/-! ## A291485.P5447239866966816574

`eq[1, A175192(A000124(n)+n)]+1`
-/

namespace A291485.P5447239866966816574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175192 (A000124 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A291485.P5447239866966816574

namespace A291485

/-- `eq[1, A175192(A000124(n)+n)]+1` -/
def P5447239866966816574.Spec : Prop :=
  ∀ n, (P5447239866966816574.a n : ℤ) = A291485 (n + 1)

end A291485

/-!
# A291488: Expansion of the series reversion of -1 + Product_{k>=1} 1/(1 - x^k)^k.

The programs for A291488, there is no canonical definition to state claims against.
-/

/-! ## A291488.P12978732739353600451

`A008836(A062740(n))*A369403(n)`
-/

namespace A291488.P12978732739353600451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (A062740 n).toNat * A369403 n

end

end A291488.P12978732739353600451

/-!
# A291497: The arithmetic function uhat(n,1,3).

The programs for A291497, the canonical program `A291497.P16476594267543498683` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291497 has offset 1).

The definition of A291497 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A291497.P16476594267543498683

`-max(5, n+1)`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291497

/-- `-max(5, n+1)` -/
def P16476594267543498683.Spec : Prop :=
  ∀ n, P16476594267543498683.a n = A291497 (n + 1)

theorem P16476594267543498683.correct : P16476594267543498683.Spec := by
  intro n
  simp only [A291497, Nat.add_sub_cancel]

end A291497

/-!
# A291498: The arithmetic function uhat(n,1,4).

The programs for A291498, the canonical program `A291498.P10614475688955058972` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291498 has offset 1).

The definition of A291498 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A291498.P10614475688955058972

`A023453(n)-A204502(n+1)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A291498

/-- `A023453(n)-A204502(n+1)` -/
def P10614475688955058972.Spec : Prop :=
  ∀ n, P10614475688955058972.a n = A291498 (n + 1)

theorem P10614475688955058972.correct : P10614475688955058972.Spec := by
  intro n
  simp only [A291498, Nat.add_sub_cancel]

end A291498

/-!
# A291499: The arithmetic function uhat(n,1,5).

The programs for A291499, the canonical program `A291499.P18303785387191652737` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291499 has offset 1).

The definition of A291499 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A291499.P18303785387191652737

`ogf((-19+19x-2x^6-x^7)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291499

/-- `ogf((-19+19x-2x^6-x^7)/(1-2x+x^2))` -/
def P18303785387191652737.Spec : Prop :=
  ∀ n, P18303785387191652737.a n = A291499 (n + 1)

theorem P18303785387191652737.correct : P18303785387191652737.Spec := by
  intro n
  simp only [A291499, Nat.add_sub_cancel]

end A291499

