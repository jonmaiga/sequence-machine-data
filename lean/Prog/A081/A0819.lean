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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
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
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C000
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A081900: Fourth binomial transform of binomial(n+4, 4).

The programs for A081900, the canonical program `A081900.P6397442309289254233` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081900 has offset 0).

The definition of A081900 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 137 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081900.P6397442309289254233

`∑{#}[n, C(n, #)*A081899(#)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A081900

/-- `∑{#}[n, C(n, #)*A081899(#)]` -/
def P6397442309289254233.Spec : Prop :=
  ∀ n, P6397442309289254233.a n = A081900 n

theorem P6397442309289254233.correct : P6397442309289254233.Spec := by
  intro n
  simp only [A081900]

end A081900

/-!
# A081901: Second binomial transform of binomial(n+5, 5).

The programs for A081901, there is no canonical definition to state claims against.
-/

/-! ## A081901.P6990432080874445082

`∑{#}[n, (-1)^(n-#)*C(n, #)*A081902(#)]`
-/

namespace A081901.P6990432080874445082
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A081902 k : ℚ)

end

end A081901.P6990432080874445082

/-!
# A081902: Third binomial transform of binomial(n+5, 5).

The programs for A081902, there is no canonical definition to state claims against.
-/

/-! ## A081902.P12131508260113166611

`∑{#}[n, C(n, #)*A081901(#)]`
-/

namespace A081902.P12131508260113166611
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081901 k

end

end A081902.P12131508260113166611

/-! ## A081902.P17254330823095387543

`∑{#}[n, (-1)^(n-#)*C(n, #)*A081903(#)]`
-/

namespace A081902.P17254330823095387543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A081903 k : ℚ)

end

end A081902.P17254330823095387543

/-!
# A081903: Fourth binomial transform of binomial(n+5, 5).

The programs for A081903, there is no canonical definition to state claims against.
-/

/-! ## A081903.P14733104784319359186

`∑{#}[n, C(n, #)*A081902(#)]`
-/

namespace A081903.P14733104784319359186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081902 k

end

end A081903.P14733104784319359186

/-! ## A081903.P8207042163613881757

`abs(A119724(Δ[A026054(n+3)]))`
-/

namespace A081903.P8207042163613881757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026054 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A119724 (f1 (n + 1) - f1 n).toNat|

end

end A081903.P8207042163613881757

/-!
# A081904: Second binomial transform of binomial(n+6, 6).

The programs for A081904, there is no canonical definition to state claims against.
-/

/-! ## A081904.P12722269419875537246

`∑{#}[n, (-1)^(n-#)*C(n, #)*A081905(#)]`
-/

namespace A081904.P12722269419875537246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A081905 k : ℚ)

end

end A081904.P12722269419875537246

/-!
# A081905: Third binomial transform of binomial(n+6, 6).

The programs for A081905, there is no canonical definition to state claims against.
-/

/-! ## A081905.P1451630978216326179

`∑{#}[n, C(n, #)*A081904(#)]`
-/

namespace A081905.P1451630978216326179
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081904 k

end

end A081905.P1451630978216326179

/-! ## A081905.P7786035902036588080

`∑{#}[n, (-1)^(n-#)*C(n, #)*A081906(#)]`
-/

namespace A081905.P7786035902036588080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A081906 k : ℚ)

end

end A081905.P7786035902036588080

/-!
# A081906: Fourth binomial transform of binomial(n+6, 6).

The programs for A081906, there is no canonical definition to state claims against.
-/

/-! ## A081906.P10084737607629216624

`∑{#}[n, C(n, #)*A081905(#)]`
-/

namespace A081906.P10084737607629216624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081905 k

end

end A081906.P10084737607629216624

/-!
# A081907: Fifth binomial transform of binomial(n+2, 2).

The programs for A081907, the canonical program `A081907.P1227694673347282880` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081907 has offset 0).

The definition of A081907 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081907.P1227694673347282880

`ogf((1-10x+25x^2)/(1-18x+108x^2-216x^3))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081907

/-- `ogf((1-10x+25x^2)/(1-18x+108x^2-216x^3))` -/
def P1227694673347282880.Spec : Prop :=
  ∀ n, P1227694673347282880.a n = A081907 n

theorem P1227694673347282880.correct : P1227694673347282880.Spec := by
  intro n
  simp only [A081907]

end A081907

/-! ## A081907.P10724211330761882912

`6^n*(n²+23*n+72)/72`
-/

namespace A081907.P10724211330761882912
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 ^ n * (n ^ 2 + 23 * n + 72) : ℚ) / 72

end

end A081907.P10724211330761882912

namespace A081907

/-- `6^n*(n²+23*n+72)/72` -/
def P10724211330761882912.Spec : Prop :=
  ∀ n, P10724211330761882912.a n = (A081907 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10724211330761882912.correct : P10724211330761882912.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081907, Nat.add_sub_cancel, A081907.P10724211330761882912.a, A081907.P1227694673347282880.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081907

/-! ## A081907.P17610074231718115948

`∑{#}[n, C(n, #)*A081894(#)]`
-/

namespace A081907.P17610074231718115948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081894 k

end

end A081907.P17610074231718115948

namespace A081907

/-- `∑{#}[n, C(n, #)*A081894(#)]` -/
def P17610074231718115948.Spec : Prop :=
  ∀ n, P17610074231718115948.a n = A081907 n

end A081907

/-!
# A081908: a(n) = 2^n*(n^2 - n + 8)/8.

The programs for A081908, the canonical program `A081908.P9851220860095533356` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081908 has offset 0).

The definition of A081908 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^n*(n²-n+8)/8` (program `A081908.P3183672869572646713`, by `A081908.P3183672869572646713.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081908.P15036362797668536517

`ogf((1-4x+5x^2)/(1-6x+12x^2-8x^3))`
-/

namespace A081908.P15036362797668536517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 5] [1, -6, 12, -8] n

end

end A081908.P15036362797668536517

namespace A081908

/-- `ogf((1-4x+5x^2)/(1-6x+12x^2-8x^3))` -/
def P15036362797668536517.Spec : Prop :=
  ∀ n, P15036362797668536517.a n = A081908 n

/-- Found by the tactic `generating_function`. -/
theorem P15036362797668536517.correct : P15036362797668536517.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081908, Nat.add_sub_cancel, A081908.P15036362797668536517.a, A081908.P9851220860095533356.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A081908

/-! ## A081908.P9851220860095533356

`6*a(n-1)-12*a(n-2)+8*a(n-3)` with `a(0)=1, a(1)=2, a(2)=5`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081908

/-- `6*a(n-1)-12*a(n-2)+8*a(n-3)` -/
def P9851220860095533356.Spec : Prop :=
  ∀ n, P9851220860095533356.a n = A081908 n

theorem P9851220860095533356.correct : P9851220860095533356.Spec := by
  intro n
  simp only [A081908]

end A081908

/-! ## A081908.P7947553159698560460

`A000079(n)+(A001788(n)-A001787(n))/2`
-/

namespace A081908.P7947553159698560460
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) + (A001788 n - A001787 n : ℚ) / 2

end

end A081908.P7947553159698560460

namespace A081908

/-- `A000079(n)+(A001788(n)-A001787(n))/2` -/
def P7947553159698560460.Spec : Prop :=
  ∀ n, P7947553159698560460.a n = (A081908 n : ℚ)

end A081908

/-! ## A081908.P3183672869572646713

`2^n*(n²-n+8)/8`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081908.P3183672869572646713
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) * ((n ^ 2 : ℤ) - (n : ℤ) + 8) : ℚ) / 8

end

end A081908.P3183672869572646713

namespace A081908

/-- `2^n*(n²-n+8)/8` -/
def P3183672869572646713.Spec : Prop :=
  ∀ n, P3183672869572646713.a n = (A081908 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P3183672869572646713.correct : P3183672869572646713.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A081908, Nat.add_sub_cancel, A081908.P3183672869572646713.a, A081908.P9851220860095533356.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A081908, Nat.add_sub_cancel, A081908.P3183672869572646713.a, A081908.P9851220860095533356.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081908

/-! ## A081908.P13898554434996068310

`∑{#}[n, C(n, #)*(1+C(#, 2))]`
-/

namespace A081908.P13898554434996068310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * (1 + Nat.choose k 2)

end

end A081908.P13898554434996068310

namespace A081908

/-- `∑{#}[n, C(n, #)*(1+C(#, 2))]` -/
def P13898554434996068310.Spec : Prop :=
  ∀ n, (P13898554434996068310.a n : ℤ) = A081908 n

end A081908

/-! ## A081908.P2857026122319380837

`2^(n-2)*(4+C(n, 2))`
-/

namespace A081908.P2857026122319380837
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (4 + Nat.choose n 2 : ℚ)

end

end A081908.P2857026122319380837

namespace A081908

/-- `2^(n-2)*(4+C(n, 2))` -/
def P2857026122319380837.Spec : Prop :=
  ∀ n, P2857026122319380837.a n = (A081908 n : ℚ)

end A081908

/-! ## A081908.P14412924422673288862

`A072863(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A081908.P14412924422673288862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A072863 (n - 1) + a (n - 1)

end

end A081908.P14412924422673288862

namespace A081908

/-- `A072863(n-1)+a(n-1)` -/
def P14412924422673288862.Spec : Prop :=
  ∀ n, P14412924422673288862.a n = A081908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14412924422673288862.correct : P14412924422673288862.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081908] [A081908.P14412924422673288862.a, A081908.P9851220860095533356.a] [A072863, A072863.P10357116766084414492.a]

end A081908

/-! ## A081908.P8675909859697730269

`A097067(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A081908.P8675909859697730269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097067 n + 2 * a (n - 1)

end

end A081908.P8675909859697730269

namespace A081908

/-- `A097067(n)+2*a(n-1)` -/
def P8675909859697730269.Spec : Prop :=
  ∀ n, P8675909859697730269.a n = A081908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8675909859697730269.correct : P8675909859697730269.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081908] [A081908.P8675909859697730269.a, A081908.P9851220860095533356.a] [A097067, A097067.P6070778361575195166.a]

end A081908

/-! ## A081908.P1362489668817141442

`A139756(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A081908.P1362489668817141442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A139756 n + 2 * a (n - 1)

end

end A081908.P1362489668817141442

namespace A081908

/-- `A139756(n)+2*a(n-1)` -/
def P1362489668817141442.Spec : Prop :=
  ∀ n, P1362489668817141442.a n = A081908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1362489668817141442.correct : P1362489668817141442.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081908] [A081908.P1362489668817141442.a, A081908.P9851220860095533356.a] [A139756, A139756.P3003362342514748727.a]

end A081908

/-! ## A081908.P9422962167214716776

`A072863(n)-A001787(n)`
-/

namespace A081908.P9422962167214716776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072863 n - A001787 n

end

end A081908.P9422962167214716776

namespace A081908

/-- `A072863(n)-A001787(n)` -/
def P9422962167214716776.Spec : Prop :=
  ∀ n, P9422962167214716776.a n = A081908 n

end A081908

/-! ## A081908.P13905676891353842759

`A084851(n)-A036289(n)`
-/

namespace A081908.P13905676891353842759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084851 n - A036289 n

end

end A081908.P13905676891353842759

namespace A081908

/-- `A084851(n)-A036289(n)` -/
def P13905676891353842759.Spec : Prop :=
  ∀ n, P13905676891353842759.a n = A081908 n

end A081908

/-! ## A081908.P12776406753652905301

`A084851(n)-2*A001787(n)`
-/

namespace A081908.P12776406753652905301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084851 n - 2 * A001787 n

end

end A081908.P12776406753652905301

namespace A081908

/-- `A084851(n)-2*A001787(n)` -/
def P12776406753652905301.Spec : Prop :=
  ∀ n, P12776406753652905301.a n = A081908 n

end A081908

/-! ## A081908.P9213032582397213801

`A072863(n)-A036289(n)/2`
-/

namespace A081908.P9213032582397213801
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072863 n : ℚ) - (A036289 n : ℚ) / 2

end

end A081908.P9213032582397213801

namespace A081908

/-- `A072863(n)-A036289(n)/2` -/
def P9213032582397213801.Spec : Prop :=
  ∀ n, P9213032582397213801.a n = (A081908 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9213032582397213801.correct : P9213032582397213801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081908] [A081908.P9213032582397213801.a, A081908.P9851220860095533356.a] [A036289, A036289.P13525419631139213940.a, A072863, A072863.P10357116766084414492.a]

end A081908

/-! ## A081908.P13790960126702537610

`A072863(n)-n*A011782(n)`
-/

namespace A081908.P13790960126702537610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072863 n - (n : ℤ) * A011782 n

end

end A081908.P13790960126702537610

namespace A081908

/-- `A072863(n)-n*A011782(n)` -/
def P13790960126702537610.Spec : Prop :=
  ∀ n, P13790960126702537610.a n = A081908 n

end A081908

/-! ## A081908.P576221517793059826

`A084851(n)-n*A000079(n)`
-/

namespace A081908.P576221517793059826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084851 n - (n : ℤ) * A000079 n

end

end A081908.P576221517793059826

namespace A081908

/-- `A084851(n)-n*A000079(n)` -/
def P576221517793059826.Spec : Prop :=
  ∀ n, P576221517793059826.a n = A081908 n

end A081908

/-! ## A081908.P18366680165506634917

`A072863(n)-n*A131577(n)`
-/

namespace A081908.P18366680165506634917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072863 n - (n : ℤ) * A131577 n

end

end A081908.P18366680165506634917

namespace A081908

/-- `A072863(n)-n*A131577(n)` -/
def P18366680165506634917.Spec : Prop :=
  ∀ n, P18366680165506634917.a n = A081908 n

end A081908

/-! ## A081908.P16939041803324562137

`∑[A058396(n)]-2*A001787(n)`
-/

namespace A081908.P16939041803324562137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058396 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2 * A001787 n

end

end A081908.P16939041803324562137

namespace A081908

/-- `∑[A058396(n)]-2*A001787(n)` -/
def P16939041803324562137.Spec : Prop :=
  ∀ n, P16939041803324562137.a n = A081908 n

end A081908

/-! ## A081908.P6653967220503143275

`A190050(n+1)-A001787(n+1)`
-/

namespace A081908.P6653967220503143275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190050 (n + 1) - A001787 (n + 1)

end

end A081908.P6653967220503143275

namespace A081908

/-- `A190050(n+1)-A001787(n+1)` -/
def P6653967220503143275.Spec : Prop :=
  ∀ n, P6653967220503143275.a n = A081908 n

end A081908

/-! ## A081908.P1013905148887975943

`A049611(n+1)-2*A001787(n)`
-/

namespace A081908.P1013905148887975943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049611 (n + 1) - 2 * A001787 n

end

end A081908.P1013905148887975943

namespace A081908

/-- `A049611(n+1)-2*A001787(n)` -/
def P1013905148887975943.Spec : Prop :=
  ∀ n, P1013905148887975943.a n = A081908 n

end A081908

/-! ## A081908.P17337289884560176678

`A049611(n+1)-n*A011782(n+1)`
-/

namespace A081908.P17337289884560176678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049611 (n + 1) - (n : ℤ) * A011782 (n + 1)

end

end A081908.P17337289884560176678

namespace A081908

/-- `A049611(n+1)-n*A011782(n+1)` -/
def P17337289884560176678.Spec : Prop :=
  ∀ n, P17337289884560176678.a n = A081908 n

end A081908

/-!
# A081909: a(n) = 3^n(n^2 - n + 18)/18.

The programs for A081909, the canonical program `A081909.P1023333283249393415` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081909 has offset 0).

The definition of A081909 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A081909.anchor (n : ℕ) : (A081909 n : ℚ) = ((3 ^ n : ℤ) * ((n ^ 2 : ℤ) - (n : ℤ) + 18) : ℚ) / 18` in `Proof.A081.A081909`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081909.P7508611624283620992

`ogf((1-6x+10x^2)/(1-9x+27x^2-27x^3))`
-/

namespace A081909.P7508611624283620992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 10] [1, -9, 27, -27] n

end

end A081909.P7508611624283620992

namespace A081909

/-- `ogf((1-6x+10x^2)/(1-9x+27x^2-27x^3))` -/
def P7508611624283620992.Spec : Prop :=
  ∀ n, P7508611624283620992.a n = A081909 n

end A081909

/-! ## A081909.P1023333283249393415

`3^n*(n²-n+18)/18`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081909

/-- `3^n*(n²-n+18)/18` -/
def P1023333283249393415.Spec : Prop :=
  ∀ n, P1023333283249393415.a n = (A081909 n : ℚ)

end A081909

/-! ## A081909.P2073500087665376274

`(C(n, 2)/9+1)*3^n`
-/

namespace A081909.P2073500087665376274
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.choose n 2 : ℚ) / 9 + 1) * (3 ^ n : ℚ)

end

end A081909.P2073500087665376274

namespace A081909

/-- `(C(n, 2)/9+1)*3^n` -/
def P2073500087665376274.Spec : Prop :=
  ∀ n, P2073500087665376274.a n = (A081909 n : ℚ)

end A081909

/-! ## A081909.P14374853733748922154

`3^(n-2)*C(n, 2)+3^n`
-/

namespace A081909.P14374853733748922154
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (Nat.choose n 2 : ℚ) + (3 ^ n : ℚ)

end

end A081909.P14374853733748922154

namespace A081909

/-- `3^(n-2)*C(n, 2)+3^n` -/
def P14374853733748922154.Spec : Prop :=
  ∀ n, P14374853733748922154.a n = (A081909 n : ℚ)

end A081909

/-! ## A081909.P13814164822533998601

`∑{#}[n, C(n, #)*A081908(#)]`
-/

namespace A081909.P13814164822533998601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081908 k

end

end A081909.P13814164822533998601

namespace A081909

/-- `∑{#}[n, C(n, #)*A081908(#)]` -/
def P13814164822533998601.Spec : Prop :=
  ∀ n, P13814164822533998601.a n = A081909 n

end A081909

/-! ## A081909.P10929517941132100434

`A027471(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A081909.P10929517941132100434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A027471 n + 3 * a (n - 1)

end

end A081909.P10929517941132100434

namespace A081909

/-- `A027471(n)+3*a(n-1)` -/
def P10929517941132100434.Spec : Prop :=
  ∀ n, P10929517941132100434.a n = A081909 n

end A081909

/-! ## A081909.P9362170197813457109

`A382618(n)-A027471(n+1)`
-/

namespace A081909.P9362170197813457109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382618 n - A027471 (n + 1)

end

end A081909.P9362170197813457109

namespace A081909

/-- `A382618(n)-A027471(n+1)` -/
def P9362170197813457109.Spec : Prop :=
  ∀ n, P9362170197813457109.a n = A081909 n

end A081909

/-! ## A081909.P1462771376192397936

`A081892(n)-2*A027471(n+1)`
-/

namespace A081909.P1462771376192397936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081892 n - 2 * A027471 (n + 1)

end

end A081909.P1462771376192397936

namespace A081909

/-- `A081892(n)-2*A027471(n+1)` -/
def P1462771376192397936.Spec : Prop :=
  ∀ n, P1462771376192397936.a n = A081909 n

end A081909

/-! ## A081909.P16892139461817382251

`A000244(n)+A382618(n)-A006234(n+3)`
-/

namespace A081909.P16892139461817382251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n + (A382618 n - A006234 (n + 3))

end

end A081909.P16892139461817382251

namespace A081909

/-- `A000244(n)+A382618(n)-A006234(n+3)` -/
def P16892139461817382251.Spec : Prop :=
  ∀ n, P16892139461817382251.a n = A081909 n

end A081909

/-! ## A081909.P10416745661077941776

`A000244(n)+A129530(n)/3`
-/

namespace A081909.P10416745661077941776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000244 n : ℚ) + (A129530 n : ℚ) / 3

end

end A081909.P10416745661077941776

namespace A081909

/-- `A000244(n)+A129530(n)/3` -/
def P10416745661077941776.Spec : Prop :=
  ∀ n, P10416745661077941776.a n = (A081909 n : ℚ)

end A081909

/-! ## A081909.P10601274529849182096

`Δ[A003462(n)]+A129530(n)/3`
-/

namespace A081909.P10601274529849182096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) + (A129530 n : ℚ) / 3

end

end A081909.P10601274529849182096

namespace A081909

/-- `Δ[A003462(n)]+A129530(n)/3` -/
def P10601274529849182096.Spec : Prop :=
  ∀ n, P10601274529849182096.a n = (A081909 n : ℚ)

end A081909

/-! ## A081909.P18169796541499817351

`A000302(n)-A380024(n)`
-/

namespace A081909.P18169796541499817351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 n - A380024 n

end

end A081909.P18169796541499817351

namespace A081909

/-- `A000302(n)-A380024(n)` -/
def P18169796541499817351.Spec : Prop :=
  ∀ n, P18169796541499817351.a n = A081909 n

end A081909

/-! ## A081909.P16832359164892586707

`A074605(n)-A380249(n)`
-/

namespace A081909.P16832359164892586707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074605 n - A380249 n

end

end A081909.P16832359164892586707

namespace A081909

/-- `A074605(n)-A380249(n)` -/
def P16832359164892586707.Spec : Prop :=
  ∀ n, P16832359164892586707.a n = A081909 n

end A081909

/-! ## A081909.P7600946291948151570

`A380651(n)-A384415(n)`
-/

namespace A081909.P7600946291948151570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380651 n - A384415 n

end

end A081909.P7600946291948151570

namespace A081909

/-- `A380651(n)-A384415(n)` -/
def P7600946291948151570.Spec : Prop :=
  ∀ n, P7600946291948151570.a n = A081909 n

end A081909

/-! ## A081909.P2823016478708655685

`A027471(n+1)+A380651(n)-A380024(n)`
-/

namespace A081909.P2823016478708655685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027471 (n + 1) + (A380651 n - A380024 n)

end

end A081909.P2823016478708655685

namespace A081909

/-- `A027471(n+1)+A380651(n)-A380024(n)` -/
def P2823016478708655685.Spec : Prop :=
  ∀ n, P2823016478708655685.a n = A081909 n

end A081909

/-! ## A081909.P3524863449691858346

`A085350(n)-(A380024(n)+A005061(n))`
-/

namespace A081909.P3524863449691858346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085350 n - (A380024 n + A005061 n)

end

end A081909.P3524863449691858346

namespace A081909

/-- `A085350(n)-(A380024(n)+A005061(n))` -/
def P3524863449691858346.Spec : Prop :=
  ∀ n, P3524863449691858346.a n = A081909 n

end A081909

/-! ## A081909.P176160395435395760

`∑{#}[n, (-1)^(n-#)*C(n, #)*A081910(#)]`
-/

namespace A081909.P176160395435395760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A081910 k : ℚ)

end

end A081909.P176160395435395760

namespace A081909

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A081910(#)]` -/
def P176160395435395760.Spec : Prop :=
  ∀ n, P176160395435395760.a n = (A081909 n : ℚ)

end A081909

/-! ## A081909.P17418146801455377083

`A027465(A000217(n))+A129530(n)/3`
-/

namespace A081909.P17418146801455377083
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027465 (A000217 n).toNat : ℚ) + (A129530 n : ℚ) / 3

end

end A081909.P17418146801455377083

namespace A081909

/-- `A027465(A000217(n))+A129530(n)/3` -/
def P17418146801455377083.Spec : Prop :=
  ∀ n, P17418146801455377083.a n = (A081909 n : ℚ)

end A081909

/-! ## A081909.P9337886886630505651

`A000244(n)+gcd(A081136(n), A081139(n))`
-/

namespace A081909.P9337886886630505651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n + (Int.gcd (A081136 n) (A081139 n) : ℤ)

end

end A081909.P9337886886630505651

namespace A081909

/-- `A000244(n)+gcd(A081136(n), A081139(n))` -/
def P9337886886630505651.Spec : Prop :=
  ∀ n, P9337886886630505651.a n = A081909 n

end A081909

/-!
# A081910: a(n) = 4^n*(n^2 - n + 32)/32.

The programs for A081910, the canonical program `A081910.P17839993961558843368` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081910 has offset 0).

The definition of A081910 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4^n*(n²-n+32)/32` (program `A081910.P12850339617299879760`, by `A081910.P12850339617299879760.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081910.P10078429450955470500

`ogf((1-8x+17x^2)/(1-12x+48x^2-64x^3))`
-/

namespace A081910.P10078429450955470500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -8, 17] [1, -12, 48, -64] n

end

end A081910.P10078429450955470500

namespace A081910

/-- `ogf((1-8x+17x^2)/(1-12x+48x^2-64x^3))` -/
def P10078429450955470500.Spec : Prop :=
  ∀ n, P10078429450955470500.a n = A081910 n

/-- Found by the tactic `generating_function`. -/
theorem P10078429450955470500.correct : P10078429450955470500.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081910, Nat.add_sub_cancel, A081910.P10078429450955470500.a, A081910.P17839993961558843368.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A081910

/-! ## A081910.P17839993961558843368

`12*a(n-1)-48*a(n-2)+64*a(n-3)` with `a(0)=1, a(1)=4, a(2)=17`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081910

/-- `12*a(n-1)-48*a(n-2)+64*a(n-3)` -/
def P17839993961558843368.Spec : Prop :=
  ∀ n, P17839993961558843368.a n = A081910 n

theorem P17839993961558843368.correct : P17839993961558843368.Spec := by
  intro n
  simp only [A081910]

end A081910

/-! ## A081910.P12850339617299879760

`4^n*(n²-n+32)/32`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081910.P12850339617299879760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 ^ n : ℤ) * ((n ^ 2 : ℤ) - (n : ℤ) + 32) : ℚ) / 32

end

end A081910.P12850339617299879760

namespace A081910

/-- `4^n*(n²-n+32)/32` -/
def P12850339617299879760.Spec : Prop :=
  ∀ n, P12850339617299879760.a n = (A081910 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12850339617299879760.correct : P12850339617299879760.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A081910, Nat.add_sub_cancel, A081910.P12850339617299879760.a, A081910.P17839993961558843368.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A081910, Nat.add_sub_cancel, A081910.P12850339617299879760.a, A081910.P17839993961558843368.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081910

/-! ## A081910.P2471340138046851854

`2^(2*(n-1)-1)*1/2*C(n, 2)+2^(2*(n+1)-2)`
-/

namespace A081910.P2471340138046851854
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (2 * ((n : ℤ) - 1) - 1 : ℤ) * ((1 : ℚ) / 2) * (Nat.choose n 2 : ℚ) + (2 : ℚ) ^ ((2 * (n + 1) : ℤ) - 2 : ℤ)

end

end A081910.P2471340138046851854

namespace A081910

/-- `2^(2*(n-1)-1)*1/2*C(n, 2)+2^(2*(n+1)-2)` -/
def P2471340138046851854.Spec : Prop :=
  ∀ n, P2471340138046851854.a n = (A081910 n : ℚ)

end A081910

/-! ## A081910.P7643374352851434846

`∑{#}[n, C(n, #)*A081909(#)]`
-/

namespace A081910.P7643374352851434846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081909 k

end

end A081910.P7643374352851434846

namespace A081910

/-- `∑{#}[n, C(n, #)*A081909(#)]` -/
def P7643374352851434846.Spec : Prop :=
  ∀ n, P7643374352851434846.a n = A081910 n

end A081910

/-! ## A081910.P13588227141370483130

`A081893(n)-A002699(n)`
-/

namespace A081910.P13588227141370483130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081893 n - A002699 n

end

end A081910.P13588227141370483130

namespace A081910

/-- `A081893(n)-A002699(n)` -/
def P13588227141370483130.Spec : Prop :=
  ∀ n, P13588227141370483130.a n = A081910 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13588227141370483130.correct : P13588227141370483130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081910] [A081910.P13588227141370483130.a, A081910.P17839993961558843368.a] [A002699, A002699.P18223606466481159600.a, A081893, A081893.P2545912506774754099.a]

end A081910

/-! ## A081910.P2065660131386546830

`A081893(n)-A000079(n)*A001787(n)`
-/

namespace A081910.P2065660131386546830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081893 n - A000079 n * A001787 n

end

end A081910.P2065660131386546830

namespace A081910

/-- `A081893(n)-A000079(n)*A001787(n)` -/
def P2065660131386546830.Spec : Prop :=
  ∀ n, P2065660131386546830.a n = A081910 n

end A081910

/-! ## A081910.P3892859283744039010

`A081893(n)-A011782(n)*A036289(n)`
-/

namespace A081910.P3892859283744039010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081893 n - A011782 n * A036289 n

end

end A081910.P3892859283744039010

namespace A081910

/-- `A081893(n)-A011782(n)*A036289(n)` -/
def P3892859283744039010.Spec : Prop :=
  ∀ n, P3892859283744039010.a n = A081910 n

end A081910

/-! ## A081910.P6728925617648056630

`A000302(n)+A052780(n)/2`
-/

namespace A081910.P6728925617648056630
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000302 n : ℚ) + (A052780 n : ℚ) / 2

end

end A081910.P6728925617648056630

namespace A081910

/-- `A000302(n)+A052780(n)/2` -/
def P6728925617648056630.Spec : Prop :=
  ∀ n, P6728925617648056630.a n = (A081910 n : ℚ)

end A081910

/-! ## A081910.P2586583331797055759

`∑{#}[n, (-1)^(n-#)*C(n, #)*A081911(#)]`
-/

namespace A081910.P2586583331797055759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A081911 k : ℚ)

end

end A081910.P2586583331797055759

namespace A081910

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A081911(#)]` -/
def P2586583331797055759.Spec : Prop :=
  ∀ n, P2586583331797055759.a n = (A081910 n : ℚ)

end A081910

/-!
# A081911: a(n) = 5^n*(n^2 - n + 50)/50.

The programs for A081911, the canonical program `A081911.P18009159884158215965` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081911 has offset 0).

The definition of A081911 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5^n*(n²-n+50)/50` (program `A081911.P5033824876339583576`, by `A081911.P5033824876339583576.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081911.P1704964264310510496

`ogf((1-10x+26x^2)/(1-15x+75x^2-125x^3))`
-/

namespace A081911.P1704964264310510496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -10, 26] [1, -15, 75, -125] n

end

end A081911.P1704964264310510496

namespace A081911

/-- `ogf((1-10x+26x^2)/(1-15x+75x^2-125x^3))` -/
def P1704964264310510496.Spec : Prop :=
  ∀ n, P1704964264310510496.a n = A081911 n

/-- Found by the tactic `generating_function`. -/
theorem P1704964264310510496.correct : P1704964264310510496.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081911, Nat.add_sub_cancel, A081911.P1704964264310510496.a, A081911.P18009159884158215965.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A081911

/-! ## A081911.P18009159884158215965

`15*a(n-1)-75*a(n-2)+125*a(n-3)` with `a(0)=1, a(1)=5, a(2)=26`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081911

/-- `15*a(n-1)-75*a(n-2)+125*a(n-3)` -/
def P18009159884158215965.Spec : Prop :=
  ∀ n, P18009159884158215965.a n = A081911 n

theorem P18009159884158215965.correct : P18009159884158215965.Spec := by
  intro n
  simp only [A081911]

end A081911

/-! ## A081911.P5033824876339583576

`5^n*(n²-n+50)/50`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081911.P5033824876339583576
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 ^ n : ℤ) * ((n ^ 2 : ℤ) - (n : ℤ) + 50) : ℚ) / 50

end

end A081911.P5033824876339583576

namespace A081911

/-- `5^n*(n²-n+50)/50` -/
def P5033824876339583576.Spec : Prop :=
  ∀ n, P5033824876339583576.a n = (A081911 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5033824876339583576.correct : P5033824876339583576.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A081911, Nat.add_sub_cancel, A081911.P5033824876339583576.a, A081911.P18009159884158215965.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A081911, Nat.add_sub_cancel, A081911.P5033824876339583576.a, A081911.P18009159884158215965.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081911

/-! ## A081911.P11777411043003707641

`5^n+5^(n-2)*C(n, 2)`
-/

namespace A081911.P11777411043003707641
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℚ) + (5 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (Nat.choose n 2 : ℚ)

end

end A081911.P11777411043003707641

namespace A081911

/-- `5^n+5^(n-2)*C(n, 2)` -/
def P11777411043003707641.Spec : Prop :=
  ∀ n, P11777411043003707641.a n = (A081911 n : ℚ)

end A081911

/-! ## A081911.P4784675810717000312

`A081135(n)+5^n`
-/

namespace A081911.P4784675810717000312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081135 n + (5 ^ n : ℤ)

end

end A081911.P4784675810717000312

namespace A081911

/-- `A081135(n)+5^n` -/
def P4784675810717000312.Spec : Prop :=
  ∀ n, P4784675810717000312.a n = A081911 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4784675810717000312.correct : P4784675810717000312.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081911] [A081911.P4784675810717000312.a, A081911.P18009159884158215965.a] [A081135, A081135.P10528812410873061656.a]

end A081911

/-! ## A081911.P7031094183786675071

`∑{#}[n, C(n, #)*A081910(#)]`
-/

namespace A081911.P7031094183786675071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081910 k

end

end A081911.P7031094183786675071

namespace A081911

/-- `∑{#}[n, C(n, #)*A081910(#)]` -/
def P7031094183786675071.Spec : Prop :=
  ∀ n, P7031094183786675071.a n = A081911 n

end A081911

/-! ## A081911.P9964924315635916593

`A098615(2*n+1)+A081135(n)`
-/

namespace A081911.P9964924315635916593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098615 (2 * n + 1) + A081135 n

end

end A081911.P9964924315635916593

namespace A081911

/-- `A098615(2*n+1)+A081135(n)` -/
def P9964924315635916593.Spec : Prop :=
  ∀ n, P9964924315635916593.a n = A081911 n

end A081911

/-! ## A081911.P13857919114226504467

`A084902((n-1)%(n+1))+A000351(n)`
-/

namespace A081911.P13857919114226504467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084902 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat + A000351 n

end

end A081911.P13857919114226504467

namespace A081911

/-- `A084902((n-1)%(n+1))+A000351(n)` -/
def P13857919114226504467.Spec : Prop :=
  ∀ n, P13857919114226504467.a n = A081911 n

end A081911

/-! ## A081911.P10130656933839556702

`A084902(log2(A011782(n)))+A000351(n)`
-/

namespace A081911.P10130656933839556702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084902 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat + A000351 n

end

end A081911.P10130656933839556702

namespace A081911

/-- `A084902(log2(A011782(n)))+A000351(n)` -/
def P10130656933839556702.Spec : Prop :=
  ∀ n, P10130656933839556702.a n = A081911 n

end A081911

/-! ## A081911.P12017148389782224826

`A000351(n)+(A084902(n)-A053464(n))/5`
-/

namespace A081911.P12017148389782224826
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000351 n : ℚ) + (A084902 n - A053464 n : ℚ) / 5

end

end A081911.P12017148389782224826

namespace A081911

/-- `A000351(n)+(A084902(n)-A053464(n))/5` -/
def P12017148389782224826.Spec : Prop :=
  ∀ n, P12017148389782224826.a n = (A081911 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12017148389782224826.correct : P12017148389782224826.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081911] [A081911.P12017148389782224826.a, A081911.P18009159884158215965.a] [A000351, A000351.P3157381177678935815.a, A053464, A053464.P2506679367513065598.a, A084902, A084902.P4479946568884461797.a]

end A081911

/-! ## A081911.P8679152073724965570

`∑{#}[n, (-1)^(n-#)*C(n, #)*A081912(#)]`
-/

namespace A081911.P8679152073724965570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A081912 k : ℚ)

end

end A081911.P8679152073724965570

namespace A081911

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A081912(#)]` -/
def P8679152073724965570.Spec : Prop :=
  ∀ n, P8679152073724965570.a n = (A081911 n : ℚ)

end A081911

/-!
# A081912: a(n) = 6^n*(n^2 - n + 72)/72.

The programs for A081912, the canonical program `A081912.P2308320130812265762` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081912 has offset 0).

The definition of A081912 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6^n*(n²-n+72)/72` (program `A081912.P8645312599591497806`, by `A081912.P8645312599591497806.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081912.P10520991413885679502

`ogf((1-12x+37x^2)/(1-18x+108x^2-216x^3))`
-/

namespace A081912.P10520991413885679502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -12, 37] [1, -18, 108, -216] n

end

end A081912.P10520991413885679502

namespace A081912

/-- `ogf((1-12x+37x^2)/(1-18x+108x^2-216x^3))` -/
def P10520991413885679502.Spec : Prop :=
  ∀ n, P10520991413885679502.a n = A081912 n

/-- Found by the tactic `generating_function`. -/
theorem P10520991413885679502.correct : P10520991413885679502.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081912, Nat.add_sub_cancel, A081912.P10520991413885679502.a, A081912.P2308320130812265762.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A081912

/-! ## A081912.P2308320130812265762

`18*a(n-1)-108*a(n-2)+216*a(n-3)` with `a(0)=1, a(1)=6, a(2)=37`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081912

/-- `18*a(n-1)-108*a(n-2)+216*a(n-3)` -/
def P2308320130812265762.Spec : Prop :=
  ∀ n, P2308320130812265762.a n = A081912 n

theorem P2308320130812265762.correct : P2308320130812265762.Spec := by
  intro n
  simp only [A081912]

end A081912

/-! ## A081912.P8645312599591497806

`6^n*(n²-n+72)/72`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081912.P8645312599591497806
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 ^ n : ℤ) * ((n ^ 2 : ℤ) - (n : ℤ) + 72) : ℚ) / 72

end

end A081912.P8645312599591497806

namespace A081912

/-- `6^n*(n²-n+72)/72` -/
def P8645312599591497806.Spec : Prop :=
  ∀ n, P8645312599591497806.a n = (A081912 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8645312599591497806.correct : P8645312599591497806.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A081912, Nat.add_sub_cancel, A081912.P8645312599591497806.a, A081912.P2308320130812265762.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A081912, Nat.add_sub_cancel, A081912.P8645312599591497806.a, A081912.P2308320130812265762.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081912

/-! ## A081912.P10603094231312446128

`6^n+6^(n-2)*C(n, 2)`
-/

namespace A081912.P10603094231312446128
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 ^ n : ℚ) + (6 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (Nat.choose n 2 : ℚ)

end

end A081912.P10603094231312446128

namespace A081912

/-- `6^n+6^(n-2)*C(n, 2)` -/
def P10603094231312446128.Spec : Prop :=
  ∀ n, P10603094231312446128.a n = (A081912 n : ℚ)

end A081912

/-! ## A081912.P8642238370146239413

`A081136(n)+6^n`
-/

namespace A081912.P8642238370146239413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081136 n + (6 ^ n : ℤ)

end

end A081912.P8642238370146239413

namespace A081912

/-- `A081136(n)+6^n` -/
def P8642238370146239413.Spec : Prop :=
  ∀ n, P8642238370146239413.a n = A081912 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8642238370146239413.correct : P8642238370146239413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081912] [A081912.P8642238370146239413.a, A081912.P2308320130812265762.a] [A081136, A081136.P501880632944464455.a]

end A081912

/-! ## A081912.P286228386116702430

`∑{#}[n, C(n, #)*A081911(#)]`
-/

namespace A081912.P286228386116702430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081911 k

end

end A081912.P286228386116702430

namespace A081912

/-- `∑{#}[n, C(n, #)*A081911(#)]` -/
def P286228386116702430.Spec : Prop :=
  ∀ n, P286228386116702430.a n = A081912 n

end A081912

/-! ## A081912.P16088131109770389942

`A024062(n)+A081136(n)+1`
-/

namespace A081912.P16088131109770389942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024062 n + (A081136 n + 1)

end

end A081912.P16088131109770389942

namespace A081912

/-- `A024062(n)+A081136(n)+1` -/
def P16088131109770389942.Spec : Prop :=
  ∀ n, P16088131109770389942.a n = A081912 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16088131109770389942.correct : P16088131109770389942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081912] [A081912.P16088131109770389942.a, A081912.P2308320130812265762.a] [A024062, A024062.P10607984613619163046.a, A081136, A081136.P501880632944464455.a]

end A081912

/-! ## A081912.P3325371973502289377

`A164532(2*n+1)+A081136(n)`
-/

namespace A081912.P3325371973502289377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164532 (2 * n + 1) + A081136 n

end

end A081912.P3325371973502289377

namespace A081912

/-- `A164532(2*n+1)+A081136(n)` -/
def P3325371973502289377.Spec : Prop :=
  ∀ n, P3325371973502289377.a n = A081912 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3325371973502289377.correct : P3325371973502289377.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081912] [A081912.P3325371973502289377.a, A081912.P2308320130812265762.a] [A081136, A081136.P501880632944464455.a, A164532, A164532.P17557103870540829807.a]

end A081912

/-! ## A081912.P15087294575189662677

`A166023(2*n+1)+A081136(n)`
-/

namespace A081912.P15087294575189662677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166023 (2 * n + 1) + A081136 n

end

end A081912.P15087294575189662677

namespace A081912

/-- `A166023(2*n+1)+A081136(n)` -/
def P15087294575189662677.Spec : Prop :=
  ∀ n, P15087294575189662677.a n = A081912 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15087294575189662677.correct : P15087294575189662677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081912] [A081912.P15087294575189662677.a, A081912.P2308320130812265762.a] [A081136, A081136.P501880632944464455.a, A166023, A166023.P16099367301674105979.a]

end A081912

/-! ## A081912.P2381218399911568179

`A166027(2*(n+1))+A081136(n)`
-/

namespace A081912.P2381218399911568179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166027 (2 * (n + 1)) + A081136 n

end

end A081912.P2381218399911568179

namespace A081912

/-- `A166027(2*(n+1))+A081136(n)` -/
def P2381218399911568179.Spec : Prop :=
  ∀ n, P2381218399911568179.a n = A081912 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2381218399911568179.correct : P2381218399911568179.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081912] [A081912.P2381218399911568179.a, A081912.P2308320130812265762.a] [A081136, A081136.P501880632944464455.a, A166027, A166027.P6883810811267819966.a]

end A081912

/-! ## A081912.P1111303221444692226

`A000400(n)+A000400(A289207(n))*A161680(n)`
-/

namespace A081912.P1111303221444692226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000400 n + A000400 (A289207 n).toNat * A161680 n

end

end A081912.P1111303221444692226

namespace A081912

/-- `A000400(n)+A000400(A289207(n))*A161680(n)` -/
def P1111303221444692226.Spec : Prop :=
  ∀ n, P1111303221444692226.a n = A081912 n

end A081912

/-! ## A081912.P5897645090254775226

`A000400(n)+A081136(n)%A036084(n)`
-/

namespace A081912.P5897645090254775226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000400 n + Int.tmod (A081136 n) (A036084 n)

end

end A081912.P5897645090254775226

namespace A081912

/-- `A000400(n)+A081136(n)%A036084(n)` -/
def P5897645090254775226.Spec : Prop :=
  ∀ n, P5897645090254775226.a n = A081912 n

end A081912

/-!
# A081913: a(n) = 2^n*(n^3 - 3*n^2 + 2*n + 48)/48.

The programs for A081913, the canonical program `A081913.P11246823482006713368` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081913 has offset 0).

The definition of A081913 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^n*(n^3-3*n²+2*n+48)/48` (program `A081913.P9959011904821529409`, by `A081913.P9959011904821529409.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081913.P8434845413380092855

`ogf((1-6x+12x^2-7x^3)/(1-8x+24x^2-32x^3+16x^4))`
-/

namespace A081913.P8434845413380092855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 12, -7] [1, -8, 24, -32, 16] n

end

end A081913.P8434845413380092855

namespace A081913

/-- `ogf((1-6x+12x^2-7x^3)/(1-8x+24x^2-32x^3+16x^4))` -/
def P8434845413380092855.Spec : Prop :=
  ∀ n, P8434845413380092855.a n = A081913 n

/-- Found by the tactic `generating_function`. -/
theorem P8434845413380092855.correct : P8434845413380092855.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081913, Nat.add_sub_cancel, A081913.P8434845413380092855.a, A081913.P11246823482006713368.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A081913

/-! ## A081913.P11246823482006713368

`8*a(n-1)-24*a(n-2)+32*a(n-3)-16*a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=9`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081913

/-- `8*a(n-1)-24*a(n-2)+32*a(n-3)-16*a(n-4)` -/
def P11246823482006713368.Spec : Prop :=
  ∀ n, P11246823482006713368.a n = A081913 n

theorem P11246823482006713368.correct : P11246823482006713368.Spec := by
  intro n
  simp only [A081913]

end A081913

/-! ## A081913.P9959011904821529409

`2^n*(n^3-3*n²+2*n+48)/48`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081913.P9959011904821529409
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) * ((n ^ 3 : ℤ) - (3 * n ^ 2 : ℤ) + (2 * n : ℤ) + 48) : ℚ) / 48

end

end A081913.P9959011904821529409

namespace A081913

/-- `2^n*(n^3-3*n²+2*n+48)/48` -/
def P9959011904821529409.Spec : Prop :=
  ∀ n, P9959011904821529409.a n = (A081913 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9959011904821529409.correct : P9959011904821529409.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A081913, Nat.add_sub_cancel, A081913.P9959011904821529409.a, A081913.P11246823482006713368.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A081913, Nat.add_sub_cancel, A081913.P9959011904821529409.a, A081913.P11246823482006713368.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081913

/-! ## A081913.P12249126458875955540

`2^n+C(n, 3)*2^(n-3)`
-/

namespace A081913.P12249126458875955540
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) + (Nat.choose n 3 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 3 : ℤ)

end

end A081913.P12249126458875955540

namespace A081913

/-- `2^n+C(n, 3)*2^(n-3)` -/
def P12249126458875955540.Spec : Prop :=
  ∀ n, P12249126458875955540.a n = (A081913 n : ℚ)

end A081913

/-! ## A081913.P3227839330819946477

`A134396(n)-∑[A049611(n)]`
-/

namespace A081913.P3227839330819946477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134396 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081913.P3227839330819946477

namespace A081913

/-- `A134396(n)-∑[A049611(n)]` -/
def P3227839330819946477.Spec : Prop :=
  ∀ n, P3227839330819946477.a n = A081913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3227839330819946477.correct : P3227839330819946477.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081913] [A081913.P3227839330819946477.f1, A081913.P3227839330819946477.a, A081913.P11246823482006713368.a] [A049611, A049611.P9845609520617594600.a, A134396, A134396.P350790623616975987.a]

end A081913

/-! ## A081913.P9980308371618282854

`A093374(n+4)-A176027(n)`
-/

namespace A081913.P9980308371618282854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093374 (n + 4) - A176027 n

end

end A081913.P9980308371618282854

namespace A081913

/-- `A093374(n+4)-A176027(n)` -/
def P9980308371618282854.Spec : Prop :=
  ∀ n, P9980308371618282854.a n = A081913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9980308371618282854.correct : P9980308371618282854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081913] [A081913.P9980308371618282854.a, A081913.P11246823482006713368.a] [A093374, A093374.P2048052970696785146.a, A176027, A176027.P5107042245820206540.a, A001793, A001793.P3369788768665076817.a]

end A081913

/-! ## A081913.P12933025164424086302

`A093374(n+4)+Δ[A127276(n)]`
-/

namespace A081913.P12933025164424086302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127276 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093374 (n + 4) + (f1 (n + 1) - f1 n)

end

end A081913.P12933025164424086302

namespace A081913

/-- `A093374(n+4)+Δ[A127276(n)]` -/
def P12933025164424086302.Spec : Prop :=
  ∀ n, P12933025164424086302.a n = A081913 n

end A081913

/-! ## A081913.P2178840292295161022

`A093374(n+4)-(A036289(n)+A001788(n))`
-/

namespace A081913.P2178840292295161022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093374 (n + 4) - (A036289 n + A001788 n)

end

end A081913.P2178840292295161022

namespace A081913

/-- `A093374(n+4)-(A036289(n)+A001788(n))` -/
def P2178840292295161022.Spec : Prop :=
  ∀ n, P2178840292295161022.a n = A081913 n

end A081913

/-! ## A081913.P9886471763656829957

`A093374(n+4)+A000079(n)-A001793(n+1)`
-/

namespace A081913.P9886471763656829957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093374 (n + 4) + (A000079 n - A001793 (n + 1))

end

end A081913.P9886471763656829957

namespace A081913

/-- `A093374(n+4)+A000079(n)-A001793(n+1)` -/
def P9886471763656829957.Spec : Prop :=
  ∀ n, P9886471763656829957.a n = A081913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9886471763656829957.correct : P9886471763656829957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081913] [A081913.P9886471763656829957.a, A081913.P11246823482006713368.a] [A000079, A000079.P10855139691139572931.a, A001793, A001793.P3369788768665076817.a, A093374, A093374.P2048052970696785146.a]

end A081913

/-! ## A081913.P17442834668156712527

`A000079(n)+A052771(n)/6`
-/

namespace A081913.P17442834668156712527
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) + (A052771 n : ℚ) / 6

end

end A081913.P17442834668156712527

namespace A081913

/-- `A000079(n)+A052771(n)/6` -/
def P17442834668156712527.Spec : Prop :=
  ∀ n, P17442834668156712527.a n = (A081913 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17442834668156712527.correct : P17442834668156712527.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081913] [A081913.P17442834668156712527.a, A081913.P11246823482006713368.a] [A000079, A000079.P10855139691139572931.a, A052771, A052771.P2278556763596737104.a]

end A081913

/-! ## A081913.P3036545623343507168

`A016116(2*n)+A052771(n)/6`
-/

namespace A081913.P3036545623343507168
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016116 (2 * n) : ℚ) + (A052771 n : ℚ) / 6

end

end A081913.P3036545623343507168

namespace A081913

/-- `A016116(2*n)+A052771(n)/6` -/
def P3036545623343507168.Spec : Prop :=
  ∀ n, P3036545623343507168.a n = (A081913 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3036545623343507168.correct : P3036545623343507168.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081913] [A081913.P3036545623343507168.a, A081913.P11246823482006713368.a] [A016116, A016116.P661627231399665482.a, A052771, A052771.P2278556763596737104.a]

end A081913

/-! ## A081913.P9755333227928713203

`∑{#}[n, (-1)^(n-#)*C(n, #)*A081914(#)]`
-/

namespace A081913.P9755333227928713203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A081914 k : ℚ)

end

end A081913.P9755333227928713203

namespace A081913

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A081914(#)]` -/
def P9755333227928713203.Spec : Prop :=
  ∀ n, P9755333227928713203.a n = (A081913 n : ℚ)

end A081913

/-!
# A081914: a(n) = 3^n*(n^3 - 3*n^2 + 2*n + 162)/162.

The programs for A081914, the canonical program `A081914.P8917490669835532520` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081914 has offset 0).

The definition of A081914 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n*(n^3-3*n²+2*n+162)/162` (program `A081914.P2346615033725911954`, by `A081914.P2346615033725911954.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081914.P8917490669835532520

`12*a(n-1)-54*a(n-2)+108*a(n-3)-81*a(n-4)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=28`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081914

/-- `12*a(n-1)-54*a(n-2)+108*a(n-3)-81*a(n-4)` -/
def P8917490669835532520.Spec : Prop :=
  ∀ n, P8917490669835532520.a n = A081914 n

theorem P8917490669835532520.correct : P8917490669835532520.Spec := by
  intro n
  simp only [A081914]

end A081914

/-! ## A081914.P14820395697498258297

`ogf((1-9x+27x^2-26x^3)/(1-12x+54x^2-108x^3+81x^4))`
-/

namespace A081914.P14820395697498258297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -9, 27, -26] [1, -12, 54, -108, 81] n

end

end A081914.P14820395697498258297

namespace A081914

/-- `ogf((1-9x+27x^2-26x^3)/(1-12x+54x^2-108x^3+81x^4))` -/
def P14820395697498258297.Spec : Prop :=
  ∀ n, P14820395697498258297.a n = A081914 n

/-- Found by the tactic `generating_function`. -/
theorem P14820395697498258297.correct : P14820395697498258297.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081914, Nat.add_sub_cancel, A081914.P14820395697498258297.a, A081914.P8917490669835532520.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A081914

/-! ## A081914.P2346615033725911954

`3^n*(n^3-3*n²+2*n+162)/162`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081914.P2346615033725911954
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 ^ n : ℤ) * ((n ^ 3 : ℤ) - (3 * n ^ 2 : ℤ) + (2 * n : ℤ) + 162) : ℚ) / 162

end

end A081914.P2346615033725911954

namespace A081914

/-- `3^n*(n^3-3*n²+2*n+162)/162` -/
def P2346615033725911954.Spec : Prop :=
  ∀ n, P2346615033725911954.a n = (A081914 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P2346615033725911954.correct : P2346615033725911954.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A081914, Nat.add_sub_cancel, A081914.P2346615033725911954.a, A081914.P8917490669835532520.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A081914, Nat.add_sub_cancel, A081914.P2346615033725911954.a, A081914.P8917490669835532520.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081914

/-! ## A081914.P5245053857427630007

`∑{#}[n, C(n, #)*A081913(#)]`
-/

namespace A081914.P5245053857427630007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081913 k

end

end A081914.P5245053857427630007

namespace A081914

/-- `∑{#}[n, C(n, #)*A081913(#)]` -/
def P5245053857427630007.Spec : Prop :=
  ∀ n, P5245053857427630007.a n = A081914 n

end A081914

/-! ## A081914.P17503369617776740751

`∑{#}[n, (-1)^(n-#)*C(n, #)*A081915(#)]`
-/

namespace A081914.P17503369617776740751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A081915 k : ℚ)

end

end A081914.P17503369617776740751

namespace A081914

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A081915(#)]` -/
def P17503369617776740751.Spec : Prop :=
  ∀ n, P17503369617776740751.a n = (A081914 n : ℚ)

end A081914

/-! ## A081914.P15461359217554465432

`A099097(A027379(n))+3*a(n-1)` with `a(0)=1`
-/

namespace A081914.P15461359217554465432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A099097 (A027379 n).toNat + 3 * a (n - 1)

end

end A081914.P15461359217554465432

namespace A081914

/-- `A099097(A027379(n))+3*a(n-1)` -/
def P15461359217554465432.Spec : Prop :=
  ∀ n, P15461359217554465432.a n = A081914 n

end A081914

/-!
# A081915: a(n) = 4^n*(n^3 - 3*n^2 + 2*n + 384)/384.

The programs for A081915, the canonical program `A081915.P17733529924248722301` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081915 has offset 0).

The definition of A081915 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4^n*(n^3-3*n²+2*n+384)/384` (program `A081915.P4573320471625804987`, by `A081915.P4573320471625804987.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081915.P17733529924248722301

`16*a(n-1)-96*a(n-2)+256*a(n-3)-256*a(n-4)` with `a(0)=1, a(1)=4, a(2)=16, a(3)=65`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081915

/-- `16*a(n-1)-96*a(n-2)+256*a(n-3)-256*a(n-4)` -/
def P17733529924248722301.Spec : Prop :=
  ∀ n, P17733529924248722301.a n = A081915 n

theorem P17733529924248722301.correct : P17733529924248722301.Spec := by
  intro n
  simp only [A081915]

end A081915

/-! ## A081915.P10479708069142326162

`ogf((1-12x+48x^2-63x^3)/(1-16x+96x^2-256x^3+256x^4))`
-/

namespace A081915.P10479708069142326162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -12, 48, -63] [1, -16, 96, -256, 256] n

end

end A081915.P10479708069142326162

namespace A081915

/-- `ogf((1-12x+48x^2-63x^3)/(1-16x+96x^2-256x^3+256x^4))` -/
def P10479708069142326162.Spec : Prop :=
  ∀ n, P10479708069142326162.a n = A081915 n

/-- Found by the tactic `generating_function`. -/
theorem P10479708069142326162.correct : P10479708069142326162.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081915, Nat.add_sub_cancel, A081915.P10479708069142326162.a, A081915.P17733529924248722301.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A081915

/-! ## A081915.P4573320471625804987

`4^n*(n^3-3*n²+2*n+384)/384`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081915.P4573320471625804987
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 ^ n : ℤ) * ((n ^ 3 : ℤ) - (3 * n ^ 2 : ℤ) + (2 * n : ℤ) + 384) : ℚ) / 384

end

end A081915.P4573320471625804987

namespace A081915

/-- `4^n*(n^3-3*n²+2*n+384)/384` -/
def P4573320471625804987.Spec : Prop :=
  ∀ n, P4573320471625804987.a n = (A081915 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P4573320471625804987.correct : P4573320471625804987.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A081915, Nat.add_sub_cancel, A081915.P4573320471625804987.a, A081915.P17733529924248722301.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A081915, Nat.add_sub_cancel, A081915.P4573320471625804987.a, A081915.P17733529924248722301.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081915

/-! ## A081915.P7552031657401944865

`∑{#}[n, C(n, #)*A081914(#)]`
-/

namespace A081915.P7552031657401944865
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081914 k

end

end A081915.P7552031657401944865

namespace A081915

/-- `∑{#}[n, C(n, #)*A081914(#)]` -/
def P7552031657401944865.Spec : Prop :=
  ∀ n, P7552031657401944865.a n = A081915 n

end A081915

/-! ## A081915.P159737916651603757

`∑{#}[n, (-1)^(n-#)*C(n, #)*A081916(#)]`
-/

namespace A081915.P159737916651603757
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A081916 k : ℚ)

end

end A081915.P159737916651603757

namespace A081915

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A081916(#)]` -/
def P159737916651603757.Spec : Prop :=
  ∀ n, P159737916651603757.a n = (A081915 n : ℚ)

end A081915

/-!
# A081916: a(n) = 5^n*(n^3 - 3*n^2 + 2*n + 750)/750.

The programs for A081916, the canonical program `A081916.P5288623624610463152` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081916 has offset 0).

The definition of A081916 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5^n*(n^3-3*n²+2*n+750)/750` (program `A081916.P6763540255481968660`, by `A081916.P6763540255481968660.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081916.P6194283068773413660

`ogf((1-15x+75x^2-124x^3)/(1-20x+150x^2-500x^3+625x^4))`
-/

namespace A081916.P6194283068773413660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -15, 75, -124] [1, -20, 150, -500, 625] n

end

end A081916.P6194283068773413660

namespace A081916

/-- `ogf((1-15x+75x^2-124x^3)/(1-20x+150x^2-500x^3+625x^4))` -/
def P6194283068773413660.Spec : Prop :=
  ∀ n, P6194283068773413660.a n = A081916 n

/-- Found by the tactic `generating_function`. -/
theorem P6194283068773413660.correct : P6194283068773413660.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081916, Nat.add_sub_cancel, A081916.P6194283068773413660.a, A081916.P5288623624610463152.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A081916

/-! ## A081916.P5288623624610463152

`20*a(n-1)-150*a(n-2)+500*a(n-3)-625*a(n-4)` with `a(0)=1, a(1)=5, a(2)=25, a(3)=126`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081916

/-- `20*a(n-1)-150*a(n-2)+500*a(n-3)-625*a(n-4)` -/
def P5288623624610463152.Spec : Prop :=
  ∀ n, P5288623624610463152.a n = A081916 n

theorem P5288623624610463152.correct : P5288623624610463152.Spec := by
  intro n
  simp only [A081916]

end A081916

/-! ## A081916.P6763540255481968660

`5^n*(n^3-3*n²+2*n+750)/750`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081916.P6763540255481968660
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 ^ n : ℤ) * ((n ^ 3 : ℤ) - (3 * n ^ 2 : ℤ) + (2 * n : ℤ) + 750) : ℚ) / 750

end

end A081916.P6763540255481968660

namespace A081916

/-- `5^n*(n^3-3*n²+2*n+750)/750` -/
def P6763540255481968660.Spec : Prop :=
  ∀ n, P6763540255481968660.a n = (A081916 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P6763540255481968660.correct : P6763540255481968660.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A081916, Nat.add_sub_cancel, A081916.P6763540255481968660.a, A081916.P5288623624610463152.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A081916, Nat.add_sub_cancel, A081916.P6763540255481968660.a, A081916.P5288623624610463152.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081916

/-! ## A081916.P3356738733557548834

`5^n+5^(n-3)*C(n, 3)`
-/

namespace A081916.P3356738733557548834
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℚ) + (5 : ℚ) ^ ((n : ℤ) - 3 : ℤ) * (Nat.choose n 3 : ℚ)

end

end A081916.P3356738733557548834

namespace A081916

/-- `5^n+5^(n-3)*C(n, 3)` -/
def P3356738733557548834.Spec : Prop :=
  ∀ n, P3356738733557548834.a n = (A081916 n : ℚ)

end A081916

/-! ## A081916.P15645089297599182236

`A081143(n)+5^n`
-/

namespace A081916.P15645089297599182236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081143 n + (5 ^ n : ℤ)

end

end A081916.P15645089297599182236

namespace A081916

/-- `A081143(n)+5^n` -/
def P15645089297599182236.Spec : Prop :=
  ∀ n, P15645089297599182236.a n = A081916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15645089297599182236.correct : P15645089297599182236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081916] [A081916.P15645089297599182236.a, A081916.P5288623624610463152.a] [A081143, A081143.P6755850672867026893.a]

end A081916

/-! ## A081916.P872096385599684472

`∑{#}[n, C(n, #)*A081915(#)]`
-/

namespace A081916.P872096385599684472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081915 k

end

end A081916.P872096385599684472

namespace A081916

/-- `∑{#}[n, C(n, #)*A081915(#)]` -/
def P872096385599684472.Spec : Prop :=
  ∀ n, P872096385599684472.a n = A081916 n

end A081916

/-! ## A081916.P18091334720404580141

`A098615(2*n+1)+A081143(n)`
-/

namespace A081916.P18091334720404580141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098615 (2 * n + 1) + A081143 n

end

end A081916.P18091334720404580141

namespace A081916

/-- `A098615(2*n+1)+A081143(n)` -/
def P18091334720404580141.Spec : Prop :=
  ∀ n, P18091334720404580141.a n = A081916 n

end A081916

/-! ## A081916.P11916836091278516491

`A000351(n)+A081143(n)%A001018(n)`
-/

namespace A081916.P11916836091278516491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n + Int.tmod (A081143 n) (A001018 n)

end

end A081916.P11916836091278516491

namespace A081916

/-- `A000351(n)+A081143(n)%A001018(n)` -/
def P11916836091278516491.Spec : Prop :=
  ∀ n, P11916836091278516491.a n = A081916 n

end A081916

/-! ## A081916.P8153967075385042939

`A191702(A000124(n))+A081143(n)`
-/

namespace A081916.P8153967075385042939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191702 (A000124 n).toNat + A081143 n

end

end A081916.P8153967075385042939

namespace A081916

/-- `A191702(A000124(n))+A081143(n)` -/
def P8153967075385042939.Spec : Prop :=
  ∀ n, P8153967075385042939.a n = A081916 n

end A081916

/-!
# A081917: a(0)=1, a(n)= n^(n-2)(7n^2-3n+2)/6 (n>0).

The programs for A081917, there is no canonical definition to state claims against.
-/

/-! ## A081917.P14650631396727892333

`A090105(A302583(n)+1)`
-/

namespace A081917.P14650631396727892333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090105 (A302583 n + 1).toNat

end

end A081917.P14650631396727892333

/-! ## A081917.P17981235855908262948

`A185390(n)+A011371(A302583(n))`
-/

namespace A081917.P17981235855908262948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185390 n + A011371 (A302583 n).toNat

end

end A081917.P17981235855908262948

/-!
# A081918: a(0) = 1; a(n) = n^(n-1)(3n-1)/2 (n>0).

The programs for A081918, there is no canonical definition to state claims against.
-/

/-! ## A081918.P5898743692744649562

`n^n+n^abs(2-n)*C(n, 2)`
-/

namespace A081918.P5898743692744649562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ n : ℚ) + (n : ℚ) ^ (|2 - (n : ℤ)| : ℤ) * (Nat.choose n 2 : ℚ)

end

end A081918.P5898743692744649562

/-! ## A081918.P7872652682365795329

`n^n+A081131(n)`
-/

namespace A081918.P7872652682365795329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ n : ℤ) + A081131 n

end

end A081918.P7872652682365795329

/-! ## A081918.P16053631481280168013

`A081131(n)+A000312(n)`
-/

namespace A081918.P16053631481280168013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081131 n + A000312 n

end

end A081918.P16053631481280168013

/-! ## A081918.P5287488208132696633

`A000272(n)*A000326(round(sqrt(n²+1)))`
-/

namespace A081918.P5287488208132696633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000272 n * A000326 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

end

end A081918.P5287488208132696633

/-! ## A081918.P4419709904315238746

`A000272(n)*A028310(A000326(n))`
-/

namespace A081918.P4419709904315238746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000272 n * A028310 (A000326 n).toNat

end

end A081918.P4419709904315238746

/-! ## A081918.P11764709281569300277

`A000272(n)*A104572(A133263(n))`
-/

namespace A081918.P11764709281569300277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000272 n * A104572 (A133263 n).toNat

end

end A081918.P11764709281569300277

/-! ## A081918.P2728355351377174238

`A000272(n)*A305962(A167614(n+1))`
-/

namespace A081918.P2728355351377174238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000272 n * A305962 (A167614 (n + 1)).toNat

end

end A081918.P2728355351377174238

/-! ## A081918.P520326894391437603

`A000007(n)+A000272(n)*A000326(n)`
-/

namespace A081918.P520326894391437603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + A000272 n * A000326 n

end

end A081918.P520326894391437603

/-!
# A081919: E.g.f.: exp(x)/sqrt(1-x^2).

The programs for A081919, the canonical program `A081919.P11321649172351843512` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081919 has offset 0).

The definition of A081919 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081919.P11321649172351843512

`a(n-1)+(n-1)²*a(n-2)-(n-1)*(n-2)*a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081919

/-- `a(n-1)+(n-1)²*a(n-2)-(n-1)*(n-2)*a(n-3)` -/
def P11321649172351843512.Spec : Prop :=
  ∀ n, P11321649172351843512.a n = A081919 n

theorem P11321649172351843512.correct : P11321649172351843512.Spec := by
  intro n
  simp only [A081919]

end A081919

/-! ## A081919.P14525237100426581330

`Δ[A291482(n)]`
-/

namespace A081919.P14525237100426581330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291482 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081919.P14525237100426581330

namespace A081919

/-- `Δ[A291482(n)]` -/
def P14525237100426581330.Spec : Prop :=
  ∀ n, P14525237100426581330.a n = A081919 n

end A081919

/-! ## A081919.P8063212158258500513

`Δ[∑{#}[n, C(n, #)*A177145(#)]]`
-/

namespace A081919.P8063212158258500513
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), (Nat.choose n k : ℤ) * A177145 k

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081919.P8063212158258500513

namespace A081919

/-- `Δ[∑{#}[n, C(n, #)*A177145(#)]]` -/
def P8063212158258500513.Spec : Prop :=
  ∀ n, P8063212158258500513.a n = A081919 n

end A081919

/-! ## A081919.P2171843104382526789

`A291482(n+1)-A291482(n)`
-/

namespace A081919.P2171843104382526789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291482 (n + 1) - A291482 n

end

end A081919.P2171843104382526789

namespace A081919

/-- `A291482(n+1)-A291482(n)` -/
def P2171843104382526789.Spec : Prop :=
  ∀ n, P2171843104382526789.a n = A081919 n

end A081919

/-! ## A081919.P13295342215136648606

`A341850(∑[n+2]+3)`
-/

namespace A081919.P13295342215136648606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341850 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A081919.P13295342215136648606

namespace A081919

/-- `A341850(∑[n+2]+3)` -/
def P13295342215136648606.Spec : Prop :=
  ∀ n, P13295342215136648606.a n = A081919 n

end A081919

/-!
# A081920: Expansion of exp(2x)/sqrt(1-x^2).

The programs for A081920, there is no canonical definition to state claims against.
-/

/-! ## A081920.P13288052779818710100

`A250484(∑[4*n])+n`
-/

namespace A081920.P13288052779818710100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250484 (∑ j ∈ Finset.range (n + 1), f1 j) + (n : ℤ)

end

end A081920.P13288052779818710100

/-! ## A081920.P4452952278474767995

`A318577(2^(n+1))+n`
-/

namespace A081920.P4452952278474767995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318577 (2 ^ (n + 1)) + (n : ℤ)

end

end A081920.P4452952278474767995

/-!
# A081921: Expansion of exp(3x)/sqrt(1-x^2).

The programs for A081921, there is no canonical definition to state claims against.
-/

/-! ## A081921.P7282979819784996590

`A328425(n+2)+A328384(A328419(n+3))`
-/

namespace A081921.P7282979819784996590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328425 (n + 2) + A328384 (A328419 (n + 3)).toNat

end

end A081921.P7282979819784996590

/-! ## A081921.P6823724826090427836

`A379979(A279557(n+1))`
-/

namespace A081921.P6823724826090427836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379979 (A279557 (n + 1)).toNat

end

end A081921.P6823724826090427836

/-!
# A081922: Expansion of exp(4x)/sqrt(1-x^2).

The programs for A081922, the canonical program `A081922.P6542666308963558545` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081922 has offset 0).

The definition of A081922 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081922.P6542666308963558545

`4*a(n-1)+(n-1)²*a(n-2)-4*(n-1)*(n-2)*a(n-3)` with `a(0)=1, a(1)=4, a(2)=17`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081922

/-- `4*a(n-1)+(n-1)²*a(n-2)-4*(n-1)*(n-2)*a(n-3)` -/
def P6542666308963558545.Spec : Prop :=
  ∀ n, P6542666308963558545.a n = A081922 n

theorem P6542666308963558545.correct : P6542666308963558545.Spec := by
  intro n
  simp only [A081922]

end A081922

/-! ## A081922.P15747298563275610802

`A084132(n)+A001222(A000312(n+1))`
-/

namespace A081922.P15747298563275610802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084132 n + A001222 (A000312 (n + 1)).toNat

end

end A081922.P15747298563275610802

namespace A081922

/-- `A084132(n)+A001222(A000312(n+1))` -/
def P15747298563275610802.Spec : Prop :=
  ∀ n, P15747298563275610802.a n = A081922 n

end A081922

/-!
# A081923: Expansion of e.g.f.: exp(2x)/(1-x)^2.

The programs for A081923, there is no canonical definition to state claims against.
-/

/-! ## A081923.P12756146496204293641

`(n+3)*a(n-1)-2*(n-1)*a(n-2)` with `a(0)=1, a(1)=4`
-/

namespace A081923.P12756146496204293641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  (n + 3 : ℤ) * a (n - 1) - 2 * ((n : ℤ) - 1) * a (n - 2)

end

end A081923.P12756146496204293641

/-! ## A081923.P11098981001692510917

`(n+3)*a(n-1)-2*(n-1)*a(n-2)` with `a(0)=1, a(1)=4`
-/

namespace A081923.P11098981001692510917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  (n + 3 : ℤ) * a (n - 1) - 2 * (((n : ℤ) - 1) * a (n - 2))

end

end A081923.P11098981001692510917

/-! ## A081923.P17778716549535534743

`A010842(n)+n*a(n-1)` with `a(0)=1`
-/

namespace A081923.P17778716549535534743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A010842 n + (n : ℤ) * a (n - 1)

end

end A081923.P17778716549535534743

/-! ## A081923.P10433631337845688702

`A082029(n)-a(n-1)*n` with `a(0)=1`
-/

namespace A081923.P10433631337845688702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A082029 n - a (n - 1) * (n : ℤ)

end

end A081923.P10433631337845688702

/-! ## A081923.P16041459100806237295

`n*a(n-1)+A066534(n)+2^n` with `a(0)=1`
-/

namespace A081923.P16041459100806237295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * a (n - 1) + (A066534 n + (2 ^ n : ℤ))

end

end A081923.P16041459100806237295

/-! ## A081923.P17512363348812901343

`Δ[A010842(n)]-A010842(n)`
-/

namespace A081923.P17512363348812901343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010842 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A010842 n

end

end A081923.P17512363348812901343

/-! ## A081923.P13266507172871171503

`Δ[A066534(n)]-A066534(n)`
-/

namespace A081923.P13266507172871171503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066534 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A066534 n

end

end A081923.P13266507172871171503

/-! ## A081923.P12156021862772844437

`Δ[Δ[A295518(n)]-A295518(n)]`
-/

namespace A081923.P12156021862772844437
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295518 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A295518 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081923.P12156021862772844437

/-! ## A081923.P17917766042908894685

`A010842(n+1)-2*A010842(n)`
-/

namespace A081923.P17917766042908894685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010842 (n + 1) - 2 * A010842 n

end

end A081923.P17917766042908894685

/-! ## A081923.P12203059623641671682

`A066534(n+1)-2*A066534(n)`
-/

namespace A081923.P12203059623641671682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066534 (n + 1) - 2 * A066534 n

end

end A081923.P12203059623641671682

/-!
# A081924: E.g.f.: exp(3*x)/(1-x)^2.

The programs for A081924, the canonical program `A081924.P12425265264663534987` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081924 has offset 0).

The definition of A081924 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081924.P12425265264663534987

`n!*∑{#}[n, (n-#+1)*3^#/#!]`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081924

/-- `n!*∑{#}[n, (n-#+1)*3^#/#!]` -/
def P12425265264663534987.Spec : Prop :=
  ∀ n, P12425265264663534987.a n = (A081924 n : ℚ)

end A081924

/-! ## A081924.P4635107983897886150

`A053486(n)+n*a(n-1)` with `a(0)=1`
-/

namespace A081924.P4635107983897886150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053486 n + (n : ℤ) * a (n - 1)

end

end A081924.P4635107983897886150

namespace A081924

/-- `A053486(n)+n*a(n-1)` -/
def P4635107983897886150.Spec : Prop :=
  ∀ n, P4635107983897886150.a n = A081924 n

end A081924

/-! ## A081924.P6650853272934901447

`A348312(n)+3^n+n*a(n-1)` with `a(0)=1`
-/

namespace A081924.P6650853272934901447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A348312 n + ((3 ^ n : ℤ) + (n : ℤ) * a (n - 1))

end

end A081924.P6650853272934901447

namespace A081924

/-- `A348312(n)+3^n+n*a(n-1)` -/
def P6650853272934901447.Spec : Prop :=
  ∀ n, P6650853272934901447.a n = A081924 n

end A081924

/-! ## A081924.P15621269169180308342

`Δ[A295519(n)]+a(n-1)/n^-1` with `a(0)=1`
-/

namespace A081924.P15621269169180308342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295519 n

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (f1 (n + 1) - f1 n : ℚ) + a (n - 1) / (n : ℚ) ^ (-1 : ℤ)

end

end A081924.P15621269169180308342

namespace A081924

/-- `Δ[A295519(n)]+a(n-1)/n^-1` -/
def P15621269169180308342.Spec : Prop :=
  ∀ n, P15621269169180308342.a n = (A081924 n : ℚ)

end A081924

/-! ## A081924.P6679344114589453854

`Δ[A053486(n)]-2*A053486(n)`
-/

namespace A081924.P6679344114589453854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053486 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2 * A053486 n

end

end A081924.P6679344114589453854

namespace A081924

/-- `Δ[A053486(n)]-2*A053486(n)` -/
def P6679344114589453854.Spec : Prop :=
  ∀ n, P6679344114589453854.a n = A081924 n

end A081924

/-! ## A081924.P9622825438164179552

`A348312(n)+A024023(n)+n*a(n-1)+1` with `a(0)=1`
-/

namespace A081924.P9622825438164179552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A348312 n + (A024023 n + ((n : ℤ) * a (n - 1) + 1))

end

end A081924.P9622825438164179552

namespace A081924

/-- `A348312(n)+A024023(n)+n*a(n-1)+1` -/
def P9622825438164179552.Spec : Prop :=
  ∀ n, P9622825438164179552.a n = A081924 n

end A081924

/-!
# A081925: Ordered even short legs of primitive Pythagorean triangles.

The programs for A081925, there is no canonical definition to state claims against.
-/

/-! ## A081925.P1238712316165188143

`filter[A020884(n+1), A011765(#)]`
-/

namespace A081925.P1238712316165188143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020884 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011765 (f1 j).toNat = 1) n)

end

end A081925.P1238712316165188143

/-! ## A081925.P1509325265921140658

`filter[A020884(n+1), A055396(#)]`
-/

namespace A081925.P1509325265921140658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020884 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A055396 (f1 j).toNat = 1) n)

end

end A081925.P1509325265921140658

/-! ## A081925.P5492089203071236444

`filter[A020884(1+n), A059841(#)]`
-/

namespace A081925.P5492089203071236444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020884 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A081925.P5492089203071236444

/-! ## A081925.P115912399617932178

`filter[A020884(1+n), A102419(#)]`
-/

namespace A081925.P115912399617932178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020884 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A102419 (f1 j).toNat = 1) n)

end

end A081925.P115912399617932178

/-! ## A081925.P5006191492110540371

`filter[A020884(n+1), A108357(#)]`
-/

namespace A081925.P5006191492110540371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020884 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A108357 (f1 j).toNat = 1) n)

end

end A081925.P5006191492110540371

/-! ## A081925.P2199047242778845319

`filter[A020884(n+1), A121262(#)]`
-/

namespace A081925.P2199047242778845319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020884 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A121262 (f1 j).toNat = 1) n)

end

end A081925.P2199047242778845319

/-! ## A081925.P9462608589838236091

`filter[A020884(n+1), A135528(#)]`
-/

namespace A081925.P9462608589838236091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020884 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A081925.P9462608589838236091

/-! ## A081925.P9249416719855000059

`filter[A020884(n+1), A266591(#)]`
-/

namespace A081925.P9249416719855000059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020884 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A081925.P9249416719855000059

/-! ## A081925.P12923056242861068378

`filter[A020884(n+1), A267043(#)]`
-/

namespace A081925.P12923056242861068378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020884 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A081925.P12923056242861068378

/-! ## A081925.P2775671991983819891

`filter[A020884(n+1), A354097(#)]`
-/

namespace A081925.P2775671991983819891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020884 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354097 (f1 j).toNat = 1) n)

end

end A081925.P2775671991983819891

/-! ## A081925.P10481347455478016994

`A020884(lt[A020884(n+1)%2, 1]+1)`
-/

namespace A081925.P10481347455478016994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020884 (n + 1)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020884 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1)

end

end A081925.P10481347455478016994

/-! ## A081925.P5035295111894523368

`filter[A263728(3*n+1), A011765(#)]`
-/

namespace A081925.P5035295111894523368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263728 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011765 (f1 j).toNat = 1) n)

end

end A081925.P5035295111894523368

/-! ## A081925.P695688559678256911

`filter[A263728(3*n+1), A059841(#)]`
-/

namespace A081925.P695688559678256911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263728 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A081925.P695688559678256911

/-! ## A081925.P10301167725550170169

`filter[A263728(3*n+1), A108357(#)]`
-/

namespace A081925.P10301167725550170169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263728 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A108357 (f1 j).toNat = 1) n)

end

end A081925.P10301167725550170169

/-! ## A081925.P17325852888254549126

`filter[A263728(3*n+1), A121262(#)]`
-/

namespace A081925.P17325852888254549126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263728 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A121262 (f1 j).toNat = 1) n)

end

end A081925.P17325852888254549126

/-! ## A081925.P1022448882738878594

`filter[A263728(3*n+1), A135528(#)]`
-/

namespace A081925.P1022448882738878594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263728 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A081925.P1022448882738878594

/-! ## A081925.P5283484609704990856

`filter[A263728(3*n+1), A266591(#)]`
-/

namespace A081925.P5283484609704990856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263728 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A081925.P5283484609704990856

/-! ## A081925.P10295994764380119701

`filter[A263728(3*n+1), A267043(#)]`
-/

namespace A081925.P10295994764380119701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263728 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A081925.P10295994764380119701

/-! ## A081925.P16005527632216871436

`filter[A263728(3*n+1), A354097(#)]`
-/

namespace A081925.P16005527632216871436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263728 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354097 (f1 j).toNat = 1) n)

end

end A081925.P16005527632216871436

/-!
# A081926: Triangle read by rows in which n-th row gives n smallest numbers with digit sum n.

The programs for A081926, there is no canonical definition to state claims against.
-/

/-! ## A081926.P17377178132961774519

`A275536(A048645(n+1))`
-/

namespace A081926.P17377178132961774519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275536 (A048645 (n + 1)).toNat

end

end A081926.P17377178132961774519

/-! ## A081926.P7154177555843642505

`A368362(A067574(n+1))`
-/

namespace A081926.P7154177555843642505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368362 (A067574 (n + 1)).toNat

end

end A081926.P7154177555843642505

/-! ## A081926.P18270518804432200330

`A118759(A066686(n+1))-10`
-/

namespace A081926.P18270518804432200330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 (A066686 (n + 1)).toNat - 10

end

end A081926.P18270518804432200330

/-! ## A081926.P2489601286584324148

`A318927(A043569(n+1))-10`
-/

namespace A081926.P2489601286584324148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318927 (A043569 (n + 1)).toNat - 10

end

end A081926.P2489601286584324148

/-!
# A081927: n-th positive integer whose digits sum up to n.

The programs for A081927, there is no canonical definition to state claims against.
-/

/-! ## A081927.P15264341248183347312

`A081926(∑[1+n])`
-/

namespace A081927.P15264341248183347312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081926 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081927.P15264341248183347312

/-! ## A081927.P517240006558617091

`record[A081926(A133263(1+col(n))-2)]`
-/

namespace A081927.P517240006558617091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081926 (A133263 (1 + SequenceMachineLib.triCol n) - 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081927.P517240006558617091

/-!
# A081928: Sum of the n smallest numbers having the sum of their digits equal to n.

The programs for A081928, there is no canonical definition to state claims against.
-/

/-! ## A081928.P5361244149220675206

`∑[A111900(A153773(n+1))+A017401(n)]`
-/

namespace A081928.P5361244149220675206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111900 (A153773 (n + 1)).toNat + A017401 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081928.P5361244149220675206

/-! ## A081928.P18402667192330009532

`∑[A057918((11*n+2)²)]`
-/

namespace A081928.P18402667192330009532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057918 ((11 * n + 2) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081928.P18402667192330009532

/-! ## A081928.P1314996115075494370

`∑[A332795(2*n+1)+n]`
-/

namespace A081928.P1314996115075494370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332795 (2 * n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081928.P1314996115075494370

/-! ## A081928.P17475983397352521279

`∑[11*n+1]%A051177(2*(n+2))`
-/

namespace A081928.P17475983397352521279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A051177 (2 * (n + 2)))

end

end A081928.P17475983397352521279

/-! ## A081928.P299432009466841742

`A051865(A032555(n+1))`
-/

namespace A081928.P299432009466841742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051865 (A032555 (n + 1)).toNat

end

end A081928.P299432009466841742

/-!
# A081930: Triangle read by rows in which row n gives n smallest palindromic numbers of n digits each.

The programs for A081930, there is no canonical definition to state claims against.
-/

/-! ## A081930.P597173213355177100

`A265561(A071241(n)+n)`
-/

namespace A081930.P597173213355177100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265561 (A071241 n + (n : ℤ)).toNat

end

end A081930.P597173213355177100

/-! ## A081930.P4826392576801847028

`record[A265512(n*A011736(A268581(n)))]`
-/

namespace A081930.P4826392576801847028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265512 ((n : ℤ) * A011736 (A268581 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081930.P4826392576801847028

/-! ## A081930.P7270955960683519979

`record[A265512(A262038(n+3)+A006995(n+1))]`
-/

namespace A081930.P7270955960683519979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265512 (A262038 (n + 3) + A006995 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081930.P7270955960683519979

/-! ## A081930.P7457400623713383630

`record[A262038(A262038(2*n)-A235049(2*n+1))]`
-/

namespace A081930.P7457400623713383630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262038 (A262038 (2 * n) - A235049 (2 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081930.P7457400623713383630

/-!
# A081931: Diagonal of triangle in A081930.

The programs for A081931, there is no canonical definition to state claims against.
-/

/-! ## A081931.P10980390865391302976

`A081930(∑[1+n])`
-/

namespace A081931.P10980390865391302976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081930 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081931.P10980390865391302976

/-! ## A081931.P15108429036889180483

`record[A081930(1+n)*A115713(n)]`
-/

namespace A081931.P15108429036889180483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081930 (1 + n) * A115713 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081931.P15108429036889180483

/-!
# A081933: a(1) = 1, a(n) is the smallest number coprime to n and beginning with a(n-1).

The programs for A081933, there is no canonical definition to state claims against.
-/

/-! ## A081933.P14521428100636865684

`A261299(n)+A085974(n!)`
-/

namespace A081933.P14521428100636865684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261299 n + A085974 (Nat.factorial n)

end

end A081933.P14521428100636865684

/-! ## A081933.P12839807054193379397

`or(5*a(n-1)*A020639((n+1)!), A322182(n+1))` with `a(0)=1`
-/

namespace A081933.P12839807054193379397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (5 * (a (n - 1) * A020639 (Nat.factorial (n + 1)))) (A322182 (n + 1))

end

end A081933.P12839807054193379397

/-! ## A081933.P16465372118555985614

`A261299(n)+A100910(A033453(n))`
-/

namespace A081933.P16465372118555985614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261299 n + A100910 (A033453 n).toNat

end

end A081933.P16465372118555985614

/-! ## A081933.P15485895078453696458

`or(A001222(A279695(n)), A261299(n))`
-/

namespace A081933.P15485895078453696458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001222 (A279695 n).toNat) (A261299 n)

end

end A081933.P15485895078453696458

/-!
# A081934: Ordered odd long legs of primitive Pythagorean triangles.

The programs for A081934, there is no canonical definition to state claims against.
-/

/-! ## A081934.P72668964539662128

`filter[A020883(n+1), gcd(#, 2)]`
-/

namespace A081934.P72668964539662128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.gcd (f1 j) 2 = 1) n)

end

end A081934.P72668964539662128

/-! ## A081934.P15306993483456786726

`filter[A020883(1+n), A039982(#)]`
-/

namespace A081934.P15306993483456786726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A039982 (f1 j).toNat = 1) n)

end

end A081934.P15306993483456786726

/-! ## A081934.P11818650710517012213

`filter[A020883(1+n), A098725(#)]`
-/

namespace A081934.P11818650710517012213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A098725 (f1 j).toNat = 1) n)

end

end A081934.P11818650710517012213

/-! ## A081934.P9357767892603060830

`filter[A020883(n+1), A166486(#)]`
-/

namespace A081934.P9357767892603060830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A166486 (f1 j).toNat = 1) n)

end

end A081934.P9357767892603060830

/-! ## A081934.P13740152400045556668

`A020883(eq[1, and(1, A020883(n+1))]+1)`
-/

namespace A081934.P13740152400045556668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A020883 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A081934.P13740152400045556668

/-! ## A081934.P7808856280426721478

`filter[A020883(n+1), A000035(#)]`
-/

namespace A081934.P7808856280426721478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A081934.P7808856280426721478

/-! ## A081934.P3501928414030266376

`filter[A020883(n+1), A006519(#)]`
-/

namespace A081934.P3501928414030266376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A006519 (f1 j).toNat = 1) n)

end

end A081934.P3501928414030266376

/-! ## A081934.P12188489012100521247

`filter[A020883(n+1), A266070(#)]`
-/

namespace A081934.P12188489012100521247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A081934.P12188489012100521247

/-! ## A081934.P9084998320475453278

`filter[A020883(n+1), A266611(#)]`
-/

namespace A081934.P9084998320475453278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266611 (f1 j).toNat = 1) n)

end

end A081934.P9084998320475453278

/-! ## A081934.P14092453558262543791

`filter[A020883(n+1), A266719(#)]`
-/

namespace A081934.P14092453558262543791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266719 (f1 j).toNat = 1) n)

end

end A081934.P14092453558262543791

/-! ## A081934.P11245712985033169940

`filter[A020883(n+1), A272664(#)]`
-/

namespace A081934.P11245712985033169940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A272664 (f1 j).toNat = 1) n)

end

end A081934.P11245712985033169940

/-! ## A081934.P11954707736120154753

`filter[A020883(n+1), A296066(#)]`
-/

namespace A081934.P11954707736120154753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A296066 (f1 j).toNat = 1) n)

end

end A081934.P11954707736120154753

/-! ## A081934.P10664901756699280220

`filter[A020883(n+2), A266246(#)]`
-/

namespace A081934.P10664901756699280220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266246 (f1 j).toNat = 1) n)

end

end A081934.P10664901756699280220

/-! ## A081934.P9393771040519647280

`filter[A020883(n+2), A266444(#)]`
-/

namespace A081934.P9393771040519647280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266444 (f1 j).toNat = 1) n)

end

end A081934.P9393771040519647280

/-! ## A081934.P4762647594881030956

`filter[A020883(n+2), A266789(#)]`
-/

namespace A081934.P4762647594881030956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266789 (f1 j).toNat = 1) n)

end

end A081934.P4762647594881030956

/-! ## A081934.P5348371293527676450

`filter[A020883(n+2), A267155(#)]`
-/

namespace A081934.P5348371293527676450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267155 (f1 j).toNat = 1) n)

end

end A081934.P5348371293527676450

/-! ## A081934.P3431311663339179655

`filter[A020883(n+2), A267256(#)]`
-/

namespace A081934.P3431311663339179655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267256 (f1 j).toNat = 1) n)

end

end A081934.P3431311663339179655

/-!
# A081935: Ordered even long legs of primitive Pythagorean triangles.

The programs for A081935, there is no canonical definition to state claims against.
-/

/-! ## A081935.P4335206642445690917

`A020883(lt[A020883(n+1)%2, 1]+1)`
-/

namespace A081935.P4335206642445690917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020883 (n + 1)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1)

end

end A081935.P4335206642445690917

/-! ## A081935.P9455947944570921850

`filter[A020883(n+1), A011765(#)]`
-/

namespace A081935.P9455947944570921850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011765 (f1 j).toNat = 1) n)

end

end A081935.P9455947944570921850

/-! ## A081935.P2161741688567660806

`filter[A020883(n+1), A055396(#)]`
-/

namespace A081935.P2161741688567660806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A055396 (f1 j).toNat = 1) n)

end

end A081935.P2161741688567660806

/-! ## A081935.P5963163957773962322

`filter[A020883(n+1), A056594(#)]`
-/

namespace A081935.P5963163957773962322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A056594 (f1 j).toNat = 1) n)

end

end A081935.P5963163957773962322

/-! ## A081935.P219409238444920856

`filter[A020883(n+1), A059841(#)]`
-/

namespace A081935.P219409238444920856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A081935.P219409238444920856

/-! ## A081935.P8225428802601604748

`filter[A020883(n+1), A108357(#)]`
-/

namespace A081935.P8225428802601604748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A108357 (f1 j).toNat = 1) n)

end

end A081935.P8225428802601604748

/-! ## A081935.P1204820901713949626

`filter[A020883(n+1), A121262(#)]`
-/

namespace A081935.P1204820901713949626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A121262 (f1 j).toNat = 1) n)

end

end A081935.P1204820901713949626

/-! ## A081935.P9166052826757021197

`filter[A020883(n+1), A135528(#)]`
-/

namespace A081935.P9166052826757021197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A081935.P9166052826757021197

/-! ## A081935.P2464221595867210177

`filter[A020883(n+1), A266591(#)]`
-/

namespace A081935.P2464221595867210177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A081935.P2464221595867210177

/-! ## A081935.P13902786765449927784

`filter[A020883(n+1), A267043(#)]`
-/

namespace A081935.P13902786765449927784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A081935.P13902786765449927784

/-! ## A081935.P8633798322695891033

`filter[A343891(3*n+1), A011765(#)]`
-/

namespace A081935.P8633798322695891033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343891 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011765 (f1 j).toNat = 1) n)

end

end A081935.P8633798322695891033

/-! ## A081935.P15579113693092622760

`filter[A343891(3*n+1), A059841(#)]`
-/

namespace A081935.P15579113693092622760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343891 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A081935.P15579113693092622760

/-! ## A081935.P8297993790390982976

`filter[A343891(3*n+1), A108357(#)]`
-/

namespace A081935.P8297993790390982976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343891 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A108357 (f1 j).toNat = 1) n)

end

end A081935.P8297993790390982976

/-! ## A081935.P10869023871105452897

`filter[A343891(3*n+1), A121262(#)]`
-/

namespace A081935.P10869023871105452897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343891 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A121262 (f1 j).toNat = 1) n)

end

end A081935.P10869023871105452897

/-! ## A081935.P11284215776404234125

`filter[A343891(3*n+1), A135528(#)]`
-/

namespace A081935.P11284215776404234125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343891 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A081935.P11284215776404234125

/-! ## A081935.P6124222705682303574

`filter[A343891(3*n+1), A266591(#)]`
-/

namespace A081935.P6124222705682303574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343891 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A081935.P6124222705682303574

/-! ## A081935.P16998659787329056556

`filter[A343891(3*n+1), A267043(#)]`
-/

namespace A081935.P16998659787329056556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343891 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A081935.P16998659787329056556

/-!
# A081936: Odd short legs of primitive Pythagorean triangles sorted on semiperimeter.

The programs for A081936, there is no canonical definition to state claims against.
-/

/-! ## A081936.P16708131336776128242

`filter[A081859(n+1), A039982(#)]`
-/

namespace A081936.P16708131336776128242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A039982 (f1 j).toNat = 1) n)

end

end A081936.P16708131336776128242

/-! ## A081936.P17409587148304188723

`filter[A081859(1+n), A098725(#)]`
-/

namespace A081936.P17409587148304188723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A098725 (f1 j).toNat = 1) n)

end

end A081936.P17409587148304188723

/-! ## A081936.P7502837783597403584

`filter[A081859(n+1), A166486(#)]`
-/

namespace A081936.P7502837783597403584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A166486 (f1 j).toNat = 1) n)

end

end A081936.P7502837783597403584

/-! ## A081936.P2838068532380777981

`filter[A081859(n+1), A000035(#)]`
-/

namespace A081936.P2838068532380777981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A081936.P2838068532380777981

/-! ## A081936.P12709480123333836237

`filter[A081859(n+1), A001511(#)]`
-/

namespace A081936.P12709480123333836237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001511 (f1 j).toNat = 1) n)

end

end A081936.P12709480123333836237

/-! ## A081936.P5932278546692821387

`filter[A081859(n+1), A006519(#)]`
-/

namespace A081936.P5932278546692821387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A006519 (f1 j).toNat = 1) n)

end

end A081936.P5932278546692821387

/-! ## A081936.P14592258361427856062

`filter[A081859(n+1), A266070(#)]`
-/

namespace A081936.P14592258361427856062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A081936.P14592258361427856062

/-! ## A081936.P8539693261225516556

`filter[A081859(n+1), A266719(#)]`
-/

namespace A081936.P8539693261225516556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266719 (f1 j).toNat = 1) n)

end

end A081936.P8539693261225516556

/-! ## A081936.P17633228316242580850

`filter[A081859(n+1), A267256(#)]`
-/

namespace A081936.P17633228316242580850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267256 (f1 j).toNat = 1) n)

end

end A081936.P17633228316242580850

/-! ## A081936.P17323726242134713100

`filter[A081859(n+1), A296066(#)]`
-/

namespace A081936.P17323726242134713100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A296066 (f1 j).toNat = 1) n)

end

end A081936.P17323726242134713100

/-! ## A081936.P6530700657293295740

`filter[A081859(n+1), A179775(#)]`
-/

namespace A081936.P6530700657293295740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179775 (f1 j).toNat = 1) n)

end

end A081936.P6530700657293295740

/-! ## A081936.P6151223632669697158

`filter[A103606(3*n+1), A179775(#)]`
-/

namespace A081936.P6151223632669697158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103606 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179775 (f1 j).toNat = 1) n)

end

end A081936.P6151223632669697158

/-!
# A081937: Even long legs of primitive Pythagorean triangles sorted on semiperimeter.

The programs for A081937, there is no canonical definition to state claims against.
-/

/-! ## A081937.P5669593144934103750

`filter[A081872(n+1), A057237(#)]`
-/

namespace A081937.P5669593144934103750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A057237 (f1 j).toNat = 1) n)

end

end A081937.P5669593144934103750

/-! ## A081937.P13128294177243700153

`filter[A081872(n+1), A011765(#)]`
-/

namespace A081937.P13128294177243700153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011765 (f1 j).toNat = 1) n)

end

end A081937.P13128294177243700153

/-! ## A081937.P225840777388551345

`filter[A081872(1+n), A059841(#)]`
-/

namespace A081937.P225840777388551345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A081937.P225840777388551345

/-! ## A081937.P6396026059024355043

`filter[A081872(n+1), A108357(#)]`
-/

namespace A081937.P6396026059024355043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A108357 (f1 j).toNat = 1) n)

end

end A081937.P6396026059024355043

/-! ## A081937.P15734838466709528807

`filter[A081872(1+n), A121262(#)]`
-/

namespace A081937.P15734838466709528807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A121262 (f1 j).toNat = 1) n)

end

end A081937.P15734838466709528807

/-! ## A081937.P18263876471123410800

`filter[A081872(n+1), A135528(#)]`
-/

namespace A081937.P18263876471123410800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A081937.P18263876471123410800

/-! ## A081937.P7467571201470172280

`filter[A081872(n+1), A266591(#)]`
-/

namespace A081937.P7467571201470172280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A081937.P7467571201470172280

/-! ## A081937.P281084320074300036

`filter[A081872(n+1), A267043(#)]`
-/

namespace A081937.P281084320074300036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A081937.P281084320074300036

/-!
# A081938: a(1) = 1, a(n) = smallest palindromic number > a(n-1) of the form k*a(n-1) - 1.

The programs for A081938, there is no canonical definition to state claims against.
-/

/-! ## A081938.P5596227351300294436

`record[A047813(A018157(n))]`
-/

namespace A081938.P5596227351300294436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047813 (A018157 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081938.P5596227351300294436

/-! ## A081938.P15220876008767213962

`record[A239701(A144228(n))]`
-/

namespace A081938.P15220876008767213962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239701 (A144228 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081938.P15220876008767213962

/-! ## A081938.P10070538814543288656

`filter[A018157(n), A136522(#)]`
-/

namespace A081938.P10070538814543288656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018157 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A081938.P10070538814543288656

/-!
# A081939: a(1) = 2; a(n+1) is the smallest palindrome > a(n) that has a common factor with a(n).

The programs for A081939, there is no canonical definition to state claims against.
-/

/-! ## A081939.P13761156979170498184

`A082615(n+1)-A025439(A171882(n))`
-/

namespace A081939.P13761156979170498184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082615 (n + 1) - A025439 (A171882 n).toNat

end

end A081939.P13761156979170498184

/-! ## A081939.P13367980716947133610

`filter[A304711(n+1), A136522(#)]`
-/

namespace A081939.P13367980716947133610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304711 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A081939.P13367980716947133610

/-! ## A081939.P7449071173051561000

`filter[A304711(n+1), A202022(#)]`
-/

namespace A081939.P7449071173051561000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304711 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202022 (f1 j).toNat = 1) n)

end

end A081939.P7449071173051561000

/-! ## A081939.P4184667797878402679

`filter[A336735(n+2), A136522(#)]`
-/

namespace A081939.P4184667797878402679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336735 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A081939.P4184667797878402679

/-!
# A081942: a(1) = 1, a(n) = smallest number greater than a(n-1) such that a(n-1)*a(n) + 1 is prime.

The programs for A081942, there is no canonical definition to state claims against.
-/

/-! ## A081942.P3535471981249603963

`A074846(a(n-1))` with `a(0)=1`
-/

namespace A081942.P3535471981249603963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A074846 (a (n - 1)).toNat

end

end A081942.P3535471981249603963

/-! ## A081942.P5647467668806289657

`A082465(a(n-1))+a(n-1)` with `a(0)=1`
-/

namespace A081942.P5647467668806289657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A082465 (a (n - 1)).toNat + a (n - 1)

end

end A081942.P5647467668806289657

/-! ## A081942.P774517475852241570

`(A089726(a(n-1))-1)/a(n-1)` with `a(0)=1`
-/

namespace A081942.P774517475852241570
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A089726 (SequenceMachineLib.roundAway (a (n - 1))).toNat - 1 : ℚ) / a (n - 1)

end

end A081942.P774517475852241570

/-!
# A081943: a(1) = 1, a(n)= smallest number not occurring earlier such that a(n-1)*a(n) -1 is a prime. re-arrangement of natural numbers such that the product of adjacent terms is one more than a prime.

The programs for A081943, there is no canonical definition to state claims against.
-/

/-! ## A081943.P7519129595878058893

`fo[A092829(n+1)-1]+1`
-/

namespace A081943.P7519129595878058893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092829 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A081943.P7519129595878058893

/-!
# A081944: Numbers k such that both k*(k+1) - 1 and k*(k-1) - 1 are primes.

The programs for A081944, there is no canonical definition to state claims against.
-/

/-! ## A081944.P6974843798259988170

`A116214(1+n)+1`
-/

namespace A081944.P6974843798259988170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116214 (1 + n) + 1

end

end A081944.P6974843798259988170

/-! ## A081944.P13758665603774430102

`A002328(eq[1, A002328(n+2)-A002328(n+1)]+1)`
-/

namespace A081944.P13758665603774430102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 2) - A002328 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A081944.P13758665603774430102

/-! ## A081944.P808864601355981906

`∩[A002328(n+1), A076597(n+1)]-1`
-/

namespace A081944.P808864601355981906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076597 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A081944.P808864601355981906

/-! ## A081944.P14573228053866934160

`∩[A002328(n+1), A045546(n+1)]`
-/

namespace A081944.P14573228053866934160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045546 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081944.P14573228053866934160

/-! ## A081944.P2444806201353165513

`record[gcd(A002328(n+1), A045546(n+2))]`
-/

namespace A081944.P2444806201353165513
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002328 (n + 1)) (A045546 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081944.P2444806201353165513

/-! ## A081944.P14013782546418489035

`∩[A002328(n+1), A094210(n+1)+1]`
-/

namespace A081944.P14013782546418489035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094210 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081944.P14013782546418489035

/-! ## A081944.P14037110861237263579

`∩[A045546(n+1), A094210(n+1)]+1`
-/

namespace A081944.P14037110861237263579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045546 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094210 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A081944.P14037110861237263579

/-! ## A081944.P2178292697228169308

`∩[A045546(n+2), A045546(n+1)+1]`
-/

namespace A081944.P2178292697228169308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045546 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045546 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081944.P2178292697228169308

/-! ## A081944.P2365297196768631525

`A020725(A116214(n+1))`
-/

namespace A081944.P2365297196768631525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A116214 (n + 1)).toNat

end

end A081944.P2365297196768631525

/-! ## A081944.P6856693284898622838

`eq[A006530(A278247(n)), A278247(n+1)]+2`
-/

namespace A081944.P6856693284898622838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A278247 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278247 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A081944.P6856693284898622838

/-! ## A081944.P17594969195754091220

`A023443(∩[A002328(n+1)+1, A002328(n+1)])`
-/

namespace A081944.P17594969195754091220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A081944.P17594969195754091220

/-! ## A081944.P8341252566984215593

`∩[A023444(A002328(n+1)+1), A002328(n+1)]`
-/

namespace A081944.P8341252566984215593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A002328 (n + 1) + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081944.P8341252566984215593

/-! ## A081944.P14741699069111141994

`∩[A002328(n+1), A023445(A076597(n+1)+1)]`
-/

namespace A081944.P14741699069111141994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (A076597 (n + 1) + 1).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081944.P14741699069111141994

/-! ## A081944.P11577595946411692025

`∩[A023445(A002328(n+1)+2), A002328(n+1)]`
-/

namespace A081944.P11577595946411692025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (A002328 (n + 1) + 2).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081944.P11577595946411692025

/-! ## A081944.P4819031424589242902

`A023444(∩[A089362(n+1)-1, A089362(n+1)])`
-/

namespace A081944.P4819031424589242902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089362 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089362 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A081944.P4819031424589242902

/-! ## A081944.P949321942575739256

`ceil(sqrt(A069826(n+1)))`
-/

namespace A081944.P949321942575739256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A069826 (n + 1) : ℝ)⌉

end

end A081944.P949321942575739256

/-!
# A081945: Numbers k such that both k*(k + 1) + 1 and k*(k - 1) + 1 are primes.

The programs for A081945, there is no canonical definition to state claims against.
-/

/-! ## A081945.P9739710148438782879

`∩[A055494(n+1), A096176(n+1)]`
-/

namespace A081945.P9739710148438782879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055494 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096176 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081945.P9739710148438782879

/-! ## A081945.P16679937544850125703

`record[A096176(n+1)%A089358(n+1)]`
-/

namespace A081945.P16679937544850125703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A096176 (n + 1)) (A089358 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081945.P16679937544850125703

/-! ## A081945.P9884651072307953951

`record[A002383(n+1)-A128815(n+1)²]`
-/

namespace A081945.P9884651072307953951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002383 (n + 1) - A128815 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081945.P9884651072307953951

/-! ## A081945.P8860895102273997516

`∩[A002384(n+1), A055494(n+1)]`
-/

namespace A081945.P8860895102273997516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002384 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055494 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081945.P8860895102273997516

/-! ## A081945.P5342217733436001966

`record[A002384(n+2)%A089358(n+1)]`
-/

namespace A081945.P5342217733436001966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002384 (n + 2)) (A089358 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081945.P5342217733436001966

/-! ## A081945.P13241008714736219844

`record[A088503(n+2)%A089358(n+1)]`
-/

namespace A081945.P13241008714736219844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088503 (n + 2)) (A089358 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081945.P13241008714736219844

/-! ## A081945.P6511940446603002490

`record[gcd(A002384(n+2), A055494(n+1))]`
-/

namespace A081945.P6511940446603002490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002384 (n + 2)) (A055494 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081945.P6511940446603002490

/-! ## A081945.P4095460782710157580

`∩[A002384(n+1)+1, A002384(n+2)]`
-/

namespace A081945.P4095460782710157580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002384 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002384 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081945.P4095460782710157580

/-! ## A081945.P5974253751927309067

`A055494(eq[1, A002384(n+2)-A002384(n+1)]+1)`
-/

namespace A081945.P5974253751927309067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002384 (n + 2) - A002384 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055494 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A081945.P5974253751927309067

/-! ## A081945.P2918156607814987437

`A023443(∩[A055494(n+1)+1, A055494(n+1)])`
-/

namespace A081945.P2918156607814987437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055494 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055494 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A081945.P2918156607814987437

/-!
# A081946: a(n) = Sum_{i=1..n} floor(r*floor(i/r)), where r=sqrt(2).

The programs for A081946, the canonical program `A081946.P868424948214428651` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081946 has offset 1).

The definition of A081946 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081946.P3426653496404033688

`floor(∑[sqrt(1/2)+n]-n)`
-/

namespace A081946.P3426653496404033688
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((1 : ℚ) / 2 : ℝ) + (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j - (n : ℝ)⌋

end

end A081946.P3426653496404033688

namespace A081946

/-- `floor(∑[sqrt(1/2)+n]-n)` -/
def P3426653496404033688.Spec : Prop :=
  ∀ n, P3426653496404033688.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P4957163451312955293

`floor((n+1)/sqrt(2))+C(n, 2)`
-/

namespace A081946.P4957163451312955293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.sqrt (2 : ℝ)⌋ + (Nat.choose n 2 : ℤ)

end

end A081946.P4957163451312955293

namespace A081946

/-- `floor((n+1)/sqrt(2))+C(n, 2)` -/
def P4957163451312955293.Spec : Prop :=
  ∀ n, P4957163451312955293.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P868424948214428651

`∑[n]-A183138(n+1)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A081946

/-- `∑[n]-A183138(n+1)` -/
def P868424948214428651.Spec : Prop :=
  ∀ n, P868424948214428651.a n = A081946 (n + 1)

theorem P868424948214428651.correct : P868424948214428651.Spec := by
  intro n
  simp only [A081946, Nat.add_sub_cancel]

end A081946

/-! ## A081946.P8366453573526153678

`∑[n-1+char[A001951(n)]]`
-/

namespace A081946.P8366453573526153678
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1 + ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081946.P8366453573526153678

namespace A081946

/-- `∑[n-1+char[A001951(n)]]` -/
def P8366453573526153678.Spec : Prop :=
  ∀ n, P8366453573526153678.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P3337921827750502544

`∑[n-char[A001952(n+1)]]`
-/

namespace A081946.P3337921827750502544
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001952 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081946.P3337921827750502544

namespace A081946

/-- `∑[n-char[A001952(n+1)]]` -/
def P3337921827750502544.Spec : Prop :=
  ∀ n, P3337921827750502544.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P15086048605781247946

`∑[n+1]-A187328(n+1)`
-/

namespace A081946.P15086048605781247946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A187328 (n + 1)

end

end A081946.P15086048605781247946

namespace A081946

/-- `∑[n+1]-A187328(n+1)` -/
def P15086048605781247946.Spec : Prop :=
  ∀ n, P15086048605781247946.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P7691670094777272726

`∑[A001951(floor((n+1)/sqrt(2)))]`
-/

namespace A081946.P7691670094777272726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 ⌊(n + 1 : ℝ) / Real.sqrt (2 : ℝ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081946.P7691670094777272726

namespace A081946

/-- `∑[A001951(floor((n+1)/sqrt(2)))]` -/
def P7691670094777272726.Spec : Prop :=
  ∀ n, P7691670094777272726.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P16457833021009745739

`∑[n-char[A003152(2*(n+1))]]`
-/

namespace A081946.P16457833021009745739
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003152 (2 * (n + 1))

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081946.P16457833021009745739

namespace A081946

/-- `∑[n-char[A003152(2*(n+1))]]` -/
def P16457833021009745739.Spec : Prop :=
  ∀ n, P16457833021009745739.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P18155937560618938040

`∑[abs(n-A171588(abs(1-n)+1))]`
-/

namespace A081946.P18155937560618938040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((n : ℤ) - A171588 (|1 - (n : ℤ)| + 1).toNat)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081946.P18155937560618938040

namespace A081946

/-- `∑[abs(n-A171588(abs(1-n)+1))]` -/
def P18155937560618938040.Spec : Prop :=
  ∀ n, P18155937560618938040.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P16426318109580392336

`A070098(n+1)+A000982(n)`
-/

namespace A081946.P16426318109580392336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070098 (n + 1) + A000982 n

end

end A081946.P16426318109580392336

namespace A081946

/-- `A070098(n+1)+A000982(n)` -/
def P16426318109580392336.Spec : Prop :=
  ∀ n, P16426318109580392336.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P4865362144278947011

`A000124(n)-A194920(n+1)`
-/

namespace A081946.P4865362144278947011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - A194920 (n + 1)

end

end A081946.P4865362144278947011

namespace A081946

/-- `A000124(n)-A194920(n+1)` -/
def P4865362144278947011.Spec : Prop :=
  ∀ n, P4865362144278947011.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P5212792912513334432

`A080755(n+1)+∑[A023444(n)]`
-/

namespace A081946.P5212792912513334432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080755 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081946.P5212792912513334432

namespace A081946

/-- `A080755(n+1)+∑[A023444(n)]` -/
def P5212792912513334432.Spec : Prop :=
  ∀ n, P5212792912513334432.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P12357810866128931840

`A167544(n+4)+A080755(n+1)`
-/

namespace A081946.P12357810866128931840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167544 (n + 4) + A080755 (n + 1)

end

end A081946.P12357810866128931840

namespace A081946

/-- `A167544(n+4)+A080755(n+1)` -/
def P12357810866128931840.Spec : Prop :=
  ∀ n, P12357810866128931840.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P16862250452435848995

`∑[A080764(n)+n]-(A080764(n)+n)`
-/

namespace A081946.P16862250452435848995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080764 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A080764 n + (n : ℤ))

end

end A081946.P16862250452435848995

namespace A081946

/-- `∑[A080764(n)+n]-(A080764(n)+n)` -/
def P16862250452435848995.Spec : Prop :=
  ∀ n, P16862250452435848995.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P18316604041858517825

`∑[A049472(2*A049472(n+1))]`
-/

namespace A081946.P18316604041858517825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049472 (2 * A049472 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081946.P18316604041858517825

namespace A081946

/-- `∑[A049472(2*A049472(n+1))]` -/
def P18316604041858517825.Spec : Prop :=
  ∀ n, P18316604041858517825.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P15295596753532466538

`∑[n-A285073(A003152(n+1))]`
-/

namespace A081946.P15295596753532466538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A285073 (A003152 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081946.P15295596753532466538

namespace A081946

/-- `∑[n-A285073(A003152(n+1))]` -/
def P15295596753532466538.Spec : Prop :=
  ∀ n, P15295596753532466538.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P14677758372451873631

`A194977(∑[n+1])-(n+1)`
-/

namespace A081946.P14677758372451873631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194977 (∑ j ∈ Finset.range (n + 1), f1 j) - (n + 1 : ℤ)

end

end A081946.P14677758372451873631

namespace A081946

/-- `A194977(∑[n+1])-(n+1)` -/
def P14677758372451873631.Spec : Prop :=
  ∀ n, P14677758372451873631.a n = A081946 (n + 1)

end A081946

/-! ## A081946.P7676724427787640811

`record[A172471(n)*A194921(n+1)-n]`
-/

namespace A081946.P7676724427787640811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 n * A194921 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081946.P7676724427787640811

namespace A081946

/-- `record[A172471(n)*A194921(n+1)-n]` -/
def P7676724427787640811.Spec : Prop :=
  ∀ n, P7676724427787640811.a n = A081946 (n + 1)

end A081946

/-!
# A081947: Smallest prime which is one more than the product of n distinct numbers.

The programs for A081947, there is no canonical definition to state claims against.
-/

/-! ## A081947.P11755499445011752898

`record[A080513(A123899(n))]`
-/

namespace A081947.P11755499445011752898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 (A123899 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081947.P11755499445011752898

/-! ## A081947.P11274197804903556844

`A395746(A392617(n+1))`
-/

namespace A081947.P11274197804903556844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395746 (A392617 (n + 1)).toNat

end

end A081947.P11274197804903556844

/-!
# A081948: Smallest square which is one more than the product of n distinct numbers > 1.

The programs for A081948, there is no canonical definition to state claims against.
-/

/-! ## A081948.P1750352734573788753

`p?[A003064(∑[ceil(n/3)])]²`
-/

namespace A081948.P1750352734573788753
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 3⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003064 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2

end

end A081948.P1750352734573788753

/-! ## A081948.P17324615418003495513

`A130006(2^n)²`
-/

namespace A081948.P17324615418003495513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130006 (2 ^ n) ^ 2

end

end A081948.P17324615418003495513

/-!
# A081949: Smallest square which is one more than the product of n (not necessarily distinct) numbers > 1.

The programs for A081949, there is no canonical definition to state claims against.
-/

/-! ## A081949.P16938751079188519996

`A353842(A155850(n+1))²`
-/

namespace A081949.P16938751079188519996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353842 (A155850 (n + 1)).toNat ^ 2

end

end A081949.P16938751079188519996

/-! ## A081949.P10276905924203431965

`(A291811(A325875(n))+A056608(2*(n+1)))²`
-/

namespace A081949.P10276905924203431965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A291811 (A325875 n).toNat + A056608 (2 * (n + 1))) ^ 2

end

end A081949.P10276905924203431965

/-!
# A081950: Smallest triangular number k such that k-1 has exactly n (not necessarily distinct) prime factors.

The programs for A081950, there is no canonical definition to state claims against.
-/

/-! ## A081950.P4370593728038065492

`A000217(A171550(3*n+2)-A002708(n+1))`
-/

namespace A081950.P4370593728038065492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A171550 (3 * n + 2) - A002708 (n + 1)).toNat

end

end A081950.P4370593728038065492

/-! ## A081950.P75501727120593984

`A000124(A229034(2*(n+1)))-1`
-/

namespace A081950.P75501727120593984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A229034 (2 * (n + 1))).toNat - 1

end

end A081950.P75501727120593984

/-!
# A081951: Smallest triangular number which is one more than the product of n distinct numbers > 1.

The programs for A081951, there is no canonical definition to state claims against.
-/

/-! ## A081951.P14372347081793641716

`C(A194969(3*2^n+1)-1, 2)`
-/

namespace A081951.P14372347081793641716
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A194969 (3 * 2 ^ n + 1) - 1).toNat 2

end

end A081951.P14372347081793641716

/-!
# A081952: Smallest Fibonacci number which is one more than the product of n distinct numbers > 1.

The programs for A081952, there is no canonical definition to state claims against.
-/

/-! ## A081952.P10041155408426608721

`A000045(A119249(n+1))`
-/

namespace A081952.P10041155408426608721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A119249 (n + 1)).toNat

end

end A081952.P10041155408426608721

/-! ## A081952.P8058157307930289424

`A212804(A119249(n+1)+1)`
-/

namespace A081952.P8058157307930289424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (A119249 (n + 1) + 1).toNat

end

end A081952.P8058157307930289424

/-! ## A081952.P18379251386829810992

`A324969(A119249(n+1)+1)`
-/

namespace A081952.P18379251386829810992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324969 (A119249 (n + 1) + 1).toNat

end

end A081952.P18379251386829810992

/-! ## A081952.P410075541048947976

`A053602(2*A119249(n+1))`
-/

namespace A081952.P410075541048947976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (2 * A119249 (n + 1)).toNat

end

end A081952.P410075541048947976

/-! ## A081952.P16291800871538481524

`A103609(2*A119249(n+1))`
-/

namespace A081952.P16291800871538481524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (2 * A119249 (n + 1)).toNat

end

end A081952.P16291800871538481524

/-!
# A081953: Smallest Fibonacci number equal one plus the product of n (not necessarily distinct) integers > 1.

The programs for A081953, there is no canonical definition to state claims against.
-/

/-! ## A081953.P15029847075146424105

`A020701(eq[A054336(n), A070939(n)])`
-/

namespace A081953.P15029847075146424105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054336 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A081953.P15029847075146424105

/-!
# A081954: Triangle read by rows: T(n, k) = 2^(n-k)*3^k, n >= 1, 0 <= k < n.

The programs for A081954, the canonical program `A081954.P10519163632358233479` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081954 has offset 1).

The definition of A081954 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A081954.anchor (n : ℕ) : (A081954 (n + 1) : ℚ) = (2 : ℚ) ^ ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (3 ^ SequenceMachineLib.triCol n : ℚ)` in `Proof.A081.A081954`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081954.P10519163632358233479

`2^(row(n)+1-col(n))*3^col(n)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081954

/-- `2^(row(n)+1-col(n))*3^col(n)` -/
def P10519163632358233479.Spec : Prop :=
  ∀ n, P10519163632358233479.a n = (A081954 (n + 1) : ℚ)

end A081954

/-! ## A081954.P2124487511125662953

`gcd(2*T(n-1,k), 3*T(n-1,k-1))` with `a(0)=2`
-/

namespace A081954.P2124487511125662953
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  Nat.gcd (2 * SequenceMachineLib.triUp a n) (3 * SequenceMachineLib.triUpLeft a n)

end

end A081954.P2124487511125662953

namespace A081954

/-- `gcd(2*T(n-1,k), 3*T(n-1,k-1))` -/
def P2124487511125662953.Spec : Prop :=
  ∀ n, (P2124487511125662953.a n : ℤ) = A081954 (n + 1)

end A081954

/-! ## A081954.P16007752206332976332

`or(2*T(n-1,k), 3*T(n-1,k-1))` with `a(0)=2`
-/

namespace A081954.P16007752206332976332
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  Nat.lor (2 * SequenceMachineLib.triUp a n) (3 * SequenceMachineLib.triUpLeft a n)

end

end A081954.P16007752206332976332

namespace A081954

/-- `or(2*T(n-1,k), 3*T(n-1,k-1))` -/
def P16007752206332976332.Spec : Prop :=
  ∀ n, (P16007752206332976332.a n : ℤ) = A081954 (n + 1)

end A081954

/-! ## A081954.P11578778252658436999

`2^(row(n)+1)*(3/2)^col(n)`
-/

namespace A081954.P11578778252658436999
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ (SequenceMachineLib.triRow n + 1) : ℚ) * ((3 : ℚ) / 2) ^ SequenceMachineLib.triCol n

end

end A081954.P11578778252658436999

namespace A081954

/-- `2^(row(n)+1)*(3/2)^col(n)` -/
def P11578778252658436999.Spec : Prop :=
  ∀ n, P11578778252658436999.a n = (A081954 (n + 1) : ℚ)

end A081954

/-! ## A081954.P11060400864608860552

`T(n-1,k-1)+2*(T(row(n)-1, T(n-1,k-1))+T(n-1,k-1))` with `a(0)=2`
-/

namespace A081954.P11060400864608860552
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.triUpLeft a n + 2 * (SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) + SequenceMachineLib.triUpLeft a n)

end

end A081954.P11060400864608860552

namespace A081954

/-- `T(n-1,k-1)+2*(T(row(n)-1, T(n-1,k-1))+T(n-1,k-1))` -/
def P11060400864608860552.Spec : Prop :=
  ∀ n, (P11060400864608860552.a n : ℤ) = A081954 (n + 1)

end A081954

/-! ## A081954.P10759942310191577287

`T(n-1,k-1)+T(n-1,k)*T(col(n), T(n-1,k-1))+2*T(n-1,k-1)` with `a(0)=2`
-/

namespace A081954.P10759942310191577287
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n * SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) + 2 * SequenceMachineLib.triUpLeft a n

end

end A081954.P10759942310191577287

namespace A081954

/-- `T(n-1,k-1)+T(n-1,k)*T(col(n), T(n-1,k-1))+2*T(n-1,k-1)` -/
def P10759942310191577287.Spec : Prop :=
  ∀ n, (P10759942310191577287.a n : ℤ) = A081954 (n + 1)

end A081954

/-! ## A081954.P10623631922622152057

`2*2^(row(n)-col(n))*3^col(n)`
-/

namespace A081954.P10623631922622152057
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (3 ^ SequenceMachineLib.triCol n : ℚ))

end

end A081954.P10623631922622152057

namespace A081954

/-- `2*2^(row(n)-col(n))*3^col(n)` -/
def P10623631922622152057.Spec : Prop :=
  ∀ n, P10623631922622152057.a n = (A081954 (n + 1) : ℚ)

end A081954

/-! ## A081954.P1270836982297970287

`A094615(n)+1`
-/

namespace A081954.P1270836982297970287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094615 n + 1

end

end A081954.P1270836982297970287

namespace A081954

/-- `A094615(n)+1` -/
def P1270836982297970287.Spec : Prop :=
  ∀ n, P1270836982297970287.a n = A081954 (n + 1)

end A081954

/-! ## A081954.P14656292219438426636

`2*A036561(n)`
-/

namespace A081954.P14656292219438426636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A036561 n

end

end A081954.P14656292219438426636

namespace A081954

/-- `2*A036561(n)` -/
def P14656292219438426636.Spec : Prop :=
  ∀ n, P14656292219438426636.a n = A081954 (n + 1)

end A081954

/-! ## A081954.P8492301163231967346

`2*(A230445(n)+1)`
-/

namespace A081954.P8492301163231967346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A230445 n + 1)

end

end A081954.P8492301163231967346

namespace A081954

/-- `2*(A230445(n)+1)` -/
def P8492301163231967346.Spec : Prop :=
  ∀ n, P8492301163231967346.a n = A081954 (n + 1)

end A081954

/-! ## A081954.P14710030265009456189

`A036561(comp[∑[n-1]])`
-/

namespace A081954.P14710030265009456189
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A081954.P14710030265009456189

namespace A081954

/-- `A036561(comp[∑[n-1]])` -/
def P14710030265009456189.Spec : Prop :=
  ∀ n, P14710030265009456189.a n = A081954 (n + 1)

end A081954

/-! ## A081954.P7055250845844512640

`2*(A094617(n+1)-1)`
-/

namespace A081954.P7055250845844512640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A094617 (n + 1) - 1)

end

end A081954.P7055250845844512640

namespace A081954

/-- `2*(A094617(n+1)-1)` -/
def P7055250845844512640.Spec : Prop :=
  ∀ n, P7055250845844512640.a n = A081954 (n + 1)

end A081954

/-! ## A081954.P14619721459687520373

`A230445(n)+A094617(n+1)`
-/

namespace A081954.P14619721459687520373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230445 n + A094617 (n + 1)

end

end A081954.P14619721459687520373

namespace A081954

/-- `A230445(n)+A094617(n+1)` -/
def P14619721459687520373.Spec : Prop :=
  ∀ n, P14619721459687520373.a n = A081954 (n + 1)

end A081954

/-! ## A081954.P15402830723050902422

`2*A013620(n)/A007318(n)`
-/

namespace A081954.P15402830723050902422
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A013620 n : ℚ) / (A007318 n : ℚ)

end

end A081954.P15402830723050902422

namespace A081954

/-- `2*A013620(n)/A007318(n)` -/
def P15402830723050902422.Spec : Prop :=
  ∀ n, P15402830723050902422.a n = (A081954 (n + 1) : ℚ)

end A081954

/-! ## A081954.P9161269309480824999

`lcm(A036561(n), A090988(n+1))`
-/

namespace A081954.P9161269309480824999
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A036561 n) (A090988 (n + 1))

end

end A081954.P9161269309480824999

namespace A081954

/-- `lcm(A036561(n), A090988(n+1))` -/
def P9161269309480824999.Spec : Prop :=
  ∀ n, (P9161269309480824999.a n : ℤ) = A081954 (n + 1)

end A081954

/-! ## A081954.P18420602436904275633

`2*A175840(A061579(n))`
-/

namespace A081954.P18420602436904275633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A175840 (A061579 n).toNat

end

end A081954.P18420602436904275633

namespace A081954

/-- `2*A175840(A061579(n))` -/
def P18420602436904275633.Spec : Prop :=
  ∀ n, P18420602436904275633.a n = A081954 (n + 1)

end A081954

/-! ## A081954.P14447268425067650488

`A094617(comp[∑[n]])-1`
-/

namespace A081954.P14447268425067650488
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094617 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) - 1

end

end A081954.P14447268425067650488

namespace A081954

/-- `A094617(comp[∑[n]])-1` -/
def P14447268425067650488.Spec : Prop :=
  ∀ n, P14447268425067650488.a n = A081954 (n + 1)

end A081954

/-! ## A081954.P6528528326778341121

`2*A155118(comp[∑[n]])`
-/

namespace A081954.P6528528326778341121
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A155118 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A081954.P6528528326778341121

namespace A081954

/-- `2*A155118(comp[∑[n]])` -/
def P6528528326778341121.Spec : Prop :=
  ∀ n, P6528528326778341121.a n = A081954 (n + 1)

end A081954

/-! ## A081954.P12025027461040702199

`A230445(A007401(n+1))+1`
-/

namespace A081954.P12025027461040702199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230445 (A007401 (n + 1)).toNat + 1

end

end A081954.P12025027461040702199

namespace A081954

/-- `A230445(A007401(n+1))+1` -/
def P12025027461040702199.Spec : Prop :=
  ∀ n, P12025027461040702199.a n = A081954 (n + 1)

end A081954

/-! ## A081954.P1778179325188542363

`A013620(C(row(n)+2, 2)+col(n))/A007318(C(row(n)+2, 2)+col(n))`
-/

namespace A081954.P1778179325188542363
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013620 (Nat.choose (SequenceMachineLib.triRow n + 2) 2 + SequenceMachineLib.triCol n) : ℚ) / (A007318 (Nat.choose (SequenceMachineLib.triRow n + 2) 2 + SequenceMachineLib.triCol n) : ℚ)

end

end A081954.P1778179325188542363

namespace A081954

/-- `A013620(C(row(n)+2, 2)+col(n))/A007318(C(row(n)+2, 2)+col(n))` -/
def P1778179325188542363.Spec : Prop :=
  ∀ n, P1778179325188542363.a n = (A081954 (n + 1) : ℚ)

end A081954

/-!
# A081955: a(n) = 2^r*3^s where r = n(n+1)/2 and s = n(n-1)/2.

The programs for A081955, the canonical program `A081955.P1138093934434827233` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081955 has offset 0).

The definition of A081955 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081955.P1138093934434827233

`2^(n*(n+1)/2)*3^(n*(n-1)/2)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081955

/-- `2^(n*(n+1)/2)*3^(n*(n-1)/2)` -/
def P1138093934434827233.Spec : Prop :=
  ∀ n, P1138093934434827233.a n = (A081955 n : ℝ)

end A081955

/-! ## A081955.P1716517985203044489

`∏[6*a(n-1)]` with `a(0)=1, a(1)=2`
-/

namespace A081955.P1716517985203044489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  6 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A081955.P1716517985203044489

namespace A081955

/-- `∏[6*a(n-1)]` -/
def P1716517985203044489.Spec : Prop :=
  ∀ n, (P1716517985203044489.a n : ℤ) = A081955 n

end A081955

/-! ## A081955.P7621806652250186223

`6^C(n, 2)*2^n`
-/

namespace A081955.P7621806652250186223
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 ^ Nat.choose n 2 * 2 ^ n

end

end A081955.P7621806652250186223

namespace A081955

/-- `6^C(n, 2)*2^n` -/
def P7621806652250186223.Spec : Prop :=
  ∀ n, (P7621806652250186223.a n : ℤ) = A081955 n

end A081955

/-! ## A081955.P6411404932729636612

`6^n/3*a(n-1)` with `a(0)=1`
-/

namespace A081955.P6411404932729636612
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (6 ^ n : ℚ) / 3 * a (n - 1)

end

end A081955.P6411404932729636612

namespace A081955

/-- `6^n/3*a(n-1)` -/
def P6411404932729636612.Spec : Prop :=
  ∀ n, P6411404932729636612.a n = (A081955 n : ℚ)

end A081955

/-! ## A081955.P11335411528837768806

`∏[a(n-1)/(1-5/6)]` with `a(0)=1, a(1)=2`
-/

namespace A081955.P11335411528837768806
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (n - 1) / (1 - (5 : ℚ) / 6)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A081955.P11335411528837768806

namespace A081955

/-- `∏[a(n-1)/(1-5/6)]` -/
def P11335411528837768806.Spec : Prop :=
  ∀ n, P11335411528837768806.a n = (A081955 n : ℚ)

end A081955

/-!
# A081957: Triangle whose n-th row contains the n smallest numbers that are products of n distinct integers > 1, read by rows.

The programs for A081957, there is no canonical definition to state claims against.
-/

/-! ## A081957.P6337842609450588475

`A329605(A080742(n)%A062622(n+1))`
-/

namespace A081957.P6337842609450588475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329605 (Int.tmod (A080742 n) (A062622 (n + 1))).toNat

end

end A081957.P6337842609450588475

/-! ## A081957.P9276547535046923464

`∩[record[A074400(n+1)], A218980(n+1)]`
-/

namespace A081957.P9276547535046923464
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074400 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A081957.P9276547535046923464

/-! ## A081957.P4975794007746919388

`A354768(lt[A000720(n+1), A061313(n+1)])`
-/

namespace A081957.P4975794007746919388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061313 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354768 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A081957.P4975794007746919388

/-!
# A081958: Diagonal of A081957.

The programs for A081958, there is no canonical definition to state claims against.
-/

/-! ## A081958.P13521115468597004190

`A081957(∑[1+n])`
-/

namespace A081958.P13521115468597004190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081957 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081958.P13521115468597004190

/-! ## A081958.P7243412202859984527

`record[A081957(A061579(n)+1)]`
-/

namespace A081958.P7243412202859984527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081957 (A061579 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081958.P7243412202859984527

/-! ## A081958.P14339725144215072402

`record[A081957(A057944(or(2, n+2)))]`
-/

namespace A081958.P14339725144215072402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081957 (A057944 (Nat.lor 2 (n + 2))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081958.P14339725144215072402

/-! ## A081958.P12149483464526594462

`record[A081957(n+1)/A178300(n+2)]`
-/

namespace A081958.P12149483464526594462
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081957 (n + 1) : ℚ) / (A178300 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081958.P12149483464526594462

/-! ## A081958.P10484065834980794201

`record[A081957(A057944(A093178(n)))]`
-/

namespace A081958.P10484065834980794201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081957 (A057944 (A093178 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081958.P10484065834980794201

/-! ## A081958.P12580260787821661692

`record[A081957(A057944(A133310(n)))]`
-/

namespace A081958.P12580260787821661692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081957 (A057944 (A133310 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081958.P12580260787821661692

/-! ## A081958.P9430075610503107450

`record[A081957(A057944(A007913(n+1)))]`
-/

namespace A081958.P9430075610503107450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081957 (A057944 (A007913 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081958.P9430075610503107450

/-! ## A081958.P6080641915351488731

`record[A081957(A057944(A141419(n+1)))]`
-/

namespace A081958.P6080641915351488731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081957 (A057944 (A141419 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081958.P6080641915351488731

/-!
# A081959: Row sums of A081957.

The programs for A081959, there is no canonical definition to state claims against.
-/

/-! ## A081959.P379278064398219291

`∑[A056019(∏[A276608(n+1)])]`
-/

namespace A081959.P379278064398219291
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276608 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056019 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081959.P379278064398219291

/-!
# A081961: Hypotenuses of primitive Pythagorean triangles with an odd short leg (or an even long leg) sorted on semiperimeter.

The programs for A081961, there is no canonical definition to state claims against.
-/

/-! ## A081961.P17292751346260884650

`record[A020882(A098388(lcm(6, (n+1)^3)/6))]`
-/

namespace A081961.P17292751346260884650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020882 (A098388 (SequenceMachineLib.roundAway ((Nat.lcm 6 ((n + 1) ^ 3) : ℚ) / 6)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081961.P17292751346260884650

/-! ## A081961.P14220099974114102150

`record[A020882(n+1)*A080764(A081266(3*n+1))]`
-/

namespace A081961.P14220099974114102150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020882 (n + 1) * A080764 (A081266 (3 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081961.P14220099974114102150

/-!
# A081962: Ordered semiperimeters of primitive Pythagorean triangles with an even short leg (or an odd long leg).

The programs for A081962, there is no canonical definition to state claims against.
-/

/-! ## A081962.P11493711972660303430

`eq[1, A078926(A253909(n))]`
-/

namespace A081962.P11493711972660303430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078926 (A253909 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081962.P11493711972660303430

/-! ## A081962.P7245619468876099255

`eq[1, A078926(A233583(n+1)²)]`
-/

namespace A081962.P7245619468876099255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078926 (A233583 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081962.P7245619468876099255

/-! ## A081962.P11636352379398872714

`lt[A247889(a(A078926(n²))), 1]` with `a(0)=1, a(1)=14`
-/

namespace A081962.P11636352379398872714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 14] fun n f1 =>
  A247889 (f1 (A078926 (n ^ 2)).toNat).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A081962.P11636352379398872714

/-!
# A081963: Even short legs of primitive Pythagorean triangles sorted on semiperimeter.

The programs for A081963, there is no canonical definition to state claims against.
-/

/-! ## A081963.P16501196279065357915

`filter[A081859(n+1), A354097(#)]`
-/

namespace A081963.P16501196279065357915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354097 (f1 j).toNat = 1) n)

end

end A081963.P16501196279065357915

/-! ## A081963.P532542250594767964

`filter[A103606(3*n+1), A354097(#)]`
-/

namespace A081963.P532542250594767964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103606 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354097 (f1 j).toNat = 1) n)

end

end A081963.P532542250594767964

/-! ## A081963.P7954468457997904630

`filter[A081859(n+1), A011765(#)]`
-/

namespace A081963.P7954468457997904630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011765 (f1 j).toNat = 1) n)

end

end A081963.P7954468457997904630

/-! ## A081963.P6539993561320835161

`filter[A081859(n+1), A055396(#)]`
-/

namespace A081963.P6539993561320835161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A055396 (f1 j).toNat = 1) n)

end

end A081963.P6539993561320835161

/-! ## A081963.P12908133116571838366

`filter[A081859(n+1), A059841(#)]`
-/

namespace A081963.P12908133116571838366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A081963.P12908133116571838366

/-! ## A081963.P9971728466460719553

`filter[A081859(n+1), A108357(#)]`
-/

namespace A081963.P9971728466460719553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A108357 (f1 j).toNat = 1) n)

end

end A081963.P9971728466460719553

/-! ## A081963.P4933767880454915234

`filter[A081859(n+1), A121262(#)]`
-/

namespace A081963.P4933767880454915234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A121262 (f1 j).toNat = 1) n)

end

end A081963.P4933767880454915234

/-! ## A081963.P5677033369120072086

`filter[A081859(n+1), A135528(#)]`
-/

namespace A081963.P5677033369120072086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A081963.P5677033369120072086

/-! ## A081963.P2141421132369000290

`filter[A081859(n+1), A266591(#)]`
-/

namespace A081963.P2141421132369000290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A081963.P2141421132369000290

/-! ## A081963.P9298890514489809910

`filter[A081859(n+1), A267043(#)]`
-/

namespace A081963.P9298890514489809910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A081963.P9298890514489809910

/-! ## A081963.P2803586906036413287

`filter[A103606(3*n+1), A011765(#)]`
-/

namespace A081963.P2803586906036413287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103606 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011765 (f1 j).toNat = 1) n)

end

end A081963.P2803586906036413287

/-! ## A081963.P4701944354424818041

`filter[A103606(3*n+1), A059841(#)]`
-/

namespace A081963.P4701944354424818041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103606 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A081963.P4701944354424818041

/-! ## A081963.P16902694094244960251

`filter[A103606(3*n+1), A108357(#)]`
-/

namespace A081963.P16902694094244960251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103606 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A108357 (f1 j).toNat = 1) n)

end

end A081963.P16902694094244960251

/-! ## A081963.P17647978706055729213

`filter[A103606(3*n+1), A121262(#)]`
-/

namespace A081963.P17647978706055729213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103606 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A121262 (f1 j).toNat = 1) n)

end

end A081963.P17647978706055729213

/-! ## A081963.P4163159364705688578

`filter[A103606(3*n+1), A135528(#)]`
-/

namespace A081963.P4163159364705688578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103606 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A081963.P4163159364705688578

/-! ## A081963.P9013997536507358160

`filter[A103606(3*n+1), A266591(#)]`
-/

namespace A081963.P9013997536507358160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103606 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A081963.P9013997536507358160

/-! ## A081963.P183229197765368129

`filter[A103606(3*n+1), A267043(#)]`
-/

namespace A081963.P183229197765368129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103606 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A081963.P183229197765368129

/-!
# A081965: Diagonal of A081964.

The programs for A081965, there is no canonical definition to state claims against.
-/

/-! ## A081965.P6659043631279830399

`A081964(∑[1+n])`
-/

namespace A081965.P6659043631279830399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081964 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081965.P6659043631279830399

/-!
# A081966: Row sums of A081964.

The programs for A081966, there is no canonical definition to state claims against.
-/

/-! ## A081966.P13394560025747054346

`A006002(n)+A000005(A160869(n+1))`
-/

namespace A081966.P13394560025747054346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006002 n + A000005 (A160869 (n + 1)).toNat

end

end A081966.P13394560025747054346

/-!
# A081972: Consider the geometric progression 1,1/2,1/4,1/8,1/16,1/32,1/64,... Group the terms such that the n-th group contains n terms like this (1/1),(1/2,1/4),(1/8,1/16,1,32),(1/64,1/128,1/256,1/512),... a(n) = floor(1/s(n)) where s(n) is the sum of the members of the n-th group.

The programs for A081972, the canonical program `A081972.P14357363588324667998` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081972 has offset 1).

The definition of A081972 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081972.P14357363588324667998

`floor(2^((n+1)*(n+2)/2-1)/(2^(n+1)-1))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081972

/-- `floor(2^((n+1)*(n+2)/2-1)/(2^(n+1)-1))` -/
def P14357363588324667998.Spec : Prop :=
  ∀ n, P14357363588324667998.a n = A081972 (n + 1)

theorem P14357363588324667998.correct : P14357363588324667998.Spec := by
  intro n
  simp only [A081972, Nat.add_sub_cancel]

end A081972

/-! ## A081972.P2497390246247499833

`ceil(A000079(∑[n+1])/A134067(n))-1`
-/

namespace A081972.P2497390246247499833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000079 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / (A134067 n : ℚ)⌉ - 1

end

end A081972.P2497390246247499833

namespace A081972

/-- `ceil(A000079(∑[n+1])/A134067(n))-1` -/
def P2497390246247499833.Spec : Prop :=
  ∀ n, P2497390246247499833.a n = A081972 (n + 1)

end A081972

/-!
# A081973: a(1) = 1; a(n) = a(n-1) + sigma(a(n-1)) where sigma(k) = sum of the divisors of k.

The programs for A081973, the canonical program `A081973.P10383759799928169400` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081973 has offset 1).

The definition of A081973 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+A000203(a(n-1))` (program `A081973.P10383759799928169400`, by `A081973.P10383759799928169400.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081973.P10383759799928169400

`a(n-1)+A000203(a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A081973

/-- `a(n-1)+A000203(a(n-1))` -/
def P10383759799928169400.Spec : Prop :=
  ∀ n, P10383759799928169400.a n = A081973 (n + 1)

theorem P10383759799928169400.correct : P10383759799928169400.Spec := by
  intro n
  simp only [A081973, Nat.add_sub_cancel]

end A081973

/-! ## A081973.P10010093137385193353

`record[A119763(n+1)]`
-/

namespace A081973.P10010093137385193353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119763 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081973.P10010093137385193353

namespace A081973

/-- `record[A119763(n+1)]` -/
def P10010093137385193353.Spec : Prop :=
  ∀ n, P10010093137385193353.a n = A081973 (n + 1)

end A081973

/-! ## A081973.P14021558661863910546

`A119763(eq[A019426(n), A119763(n+1)])`
-/

namespace A081973.P14021558661863910546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019426 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119763 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119763 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A081973.P14021558661863910546

namespace A081973

/-- `A119763(eq[A019426(n), A119763(n+1)])` -/
def P14021558661863910546.Spec : Prop :=
  ∀ n, P14021558661863910546.a n = A081973 (n + 1)

end A081973

/-! ## A081973.P18131656571670277688

`∑[A165929(n+1)]`
-/

namespace A081973.P18131656571670277688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081973.P18131656571670277688

namespace A081973

/-- `∑[A165929(n+1)]` -/
def P18131656571670277688.Spec : Prop :=
  ∀ n, P18131656571670277688.a n = A081973 (n + 1)

end A081973

/-! ## A081973.P1773077426096644551

`A155085(a(n-1))` with `a(0)=1`
-/

namespace A081973.P1773077426096644551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A155085 (a (n - 1)).toNat

end

end A081973.P1773077426096644551

namespace A081973

/-- `A155085(a(n-1))` -/
def P1773077426096644551.Spec : Prop :=
  ∀ n, P1773077426096644551.a n = A081973 (n + 1)

end A081973

/-!
# A081974: a(1) = 1 and smallest number not occurring earlier such that the product of two neighboring terms is a distinct triangular number, where "distinct" means that a(n)*a(n+1) may not equal the product of any two previous consecutive terms.

The programs for A081974, there is no canonical definition to state claims against.
-/

/-! ## A081974.P18063214924747829748

`A081975(n)/a(n-1)` with `a(0)=1`
-/

namespace A081974.P18063214924747829748
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A081975 n : ℚ) / a (n - 1)

end

end A081974.P18063214924747829748

/-!
# A081975: Triangular number pertaining to A081974. a(n) = A081974(n)*A081974(n+1).

The programs for A081975, there is no canonical definition to state claims against.
-/

/-! ## A081975.P4207803170029410468

`A081974(n+1)*A081974(n+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081975.P4207803170029410468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081974 (n + 1) * A081974 (n + 2)

end

end A081975.P4207803170029410468

/-! ## A081975.P8068335835915887088

`A382245(n+1)*A382245(A187829(n+2))`
-/

namespace A081975.P8068335835915887088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382245 (n + 1) * A382245 (A187829 (n + 2)).toNat

end

end A081975.P8068335835915887088

/-! ## A081975.P11800855029694335367

`A382245(A077168(n+1))*A382245(n+1)`
-/

namespace A081975.P11800855029694335367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382245 (A077168 (n + 1)).toNat * A382245 (n + 1)

end

end A081975.P11800855029694335367

/-!
# A081976: For n > 2, a(n) is minimal so that the products of two adjacent terms are distinct Fibonacci numbers.

The programs for A081976, there is no canonical definition to state claims against.
-/

/-! ## A081976.P13849243396917607657

`A214914(2*n)`
-/

namespace A081976.P13849243396917607657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214914 (2 * n)

end

end A081976.P13849243396917607657

/-! ## A081976.P7937822903602405044

`record[A214914(n)^((n+1)%2)]`
-/

namespace A081976.P7937822903602405044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214914 n ^ ((n + 1) % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081976.P7937822903602405044

/-! ## A081976.P13673840569304159322

`record[A214914(A014681(n))]`
-/

namespace A081976.P13673840569304159322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214914 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081976.P13673840569304159322

/-! ## A081976.P8955918021970597077

`record[A214914(A000924(n+1))]`
-/

namespace A081976.P8955918021970597077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214914 (A000924 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081976.P8955918021970597077

/-! ## A081976.P10679190962265515081

`record[A214914(A026741(n)+1)]`
-/

namespace A081976.P10679190962265515081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214914 (A026741 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081976.P10679190962265515081

/-!
# A081977: Odd long legs of primitive Pythagorean triangles sorted on semiperimeter.

The programs for A081977, there is no canonical definition to state claims against.
-/

/-! ## A081977.P6272537911212504651

`filter[A081872(1+n), A039982(#)]`
-/

namespace A081977.P6272537911212504651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A039982 (f1 j).toNat = 1) n)

end

end A081977.P6272537911212504651

/-! ## A081977.P15189090053688100331

`filter[A081872(1+n), A098725(#)]`
-/

namespace A081977.P15189090053688100331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A098725 (f1 j).toNat = 1) n)

end

end A081977.P15189090053688100331

/-! ## A081977.P16236424527357247201

`filter[A081872(1+n), A166486(#)]`
-/

namespace A081977.P16236424527357247201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A166486 (f1 j).toNat = 1) n)

end

end A081977.P16236424527357247201

/-! ## A081977.P4701096599896898391

`filter[A081872(n+1), A000035(#)]`
-/

namespace A081977.P4701096599896898391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A081977.P4701096599896898391

/-! ## A081977.P16795321762884255425

`filter[A081872(n+1), A266070(#)]`
-/

namespace A081977.P16795321762884255425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A081977.P16795321762884255425

/-! ## A081977.P17671899610184739036

`filter[A081872(n+1), A266611(#)]`
-/

namespace A081977.P17671899610184739036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266611 (f1 j).toNat = 1) n)

end

end A081977.P17671899610184739036

/-! ## A081977.P12981729334783387527

`filter[A081872(n+1), A266719(#)]`
-/

namespace A081977.P12981729334783387527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266719 (f1 j).toNat = 1) n)

end

end A081977.P12981729334783387527

/-! ## A081977.P10430933495159343196

`filter[A081872(n+1), A272664(#)]`
-/

namespace A081977.P10430933495159343196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A272664 (f1 j).toNat = 1) n)

end

end A081977.P10430933495159343196

/-! ## A081977.P12226229342066870111

`filter[A081872(n+1), A296066(#)]`
-/

namespace A081977.P12226229342066870111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A296066 (f1 j).toNat = 1) n)

end

end A081977.P12226229342066870111

/-! ## A081977.P4252541123165295020

`filter[A081872(n+2), A266246(#)]`
-/

namespace A081977.P4252541123165295020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266246 (f1 j).toNat = 1) n)

end

end A081977.P4252541123165295020

/-! ## A081977.P13220903531526247382

`filter[A081872(n+2), A266444(#)]`
-/

namespace A081977.P13220903531526247382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266444 (f1 j).toNat = 1) n)

end

end A081977.P13220903531526247382

/-! ## A081977.P17403531697813973582

`filter[A081872(n+2), A266789(#)]`
-/

namespace A081977.P17403531697813973582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266789 (f1 j).toNat = 1) n)

end

end A081977.P17403531697813973582

/-! ## A081977.P16849882660980610360

`filter[A081872(n+2), A267155(#)]`
-/

namespace A081977.P16849882660980610360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267155 (f1 j).toNat = 1) n)

end

end A081977.P16849882660980610360

/-! ## A081977.P8358119062303732416

`filter[A081872(n+2), A267256(#)]`
-/

namespace A081977.P8358119062303732416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081872 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267256 (f1 j).toNat = 1) n)

end

end A081977.P8358119062303732416

/-!
# A081981: Primes p such that p+1 is divisible by every nonzero digit of p.

The programs for A081981, there is no canonical definition to state claims against.
-/

/-! ## A081981.P13447048128936399789

`p?[eq[A235049(n), A347323(n)]]`
-/

namespace A081981.P13447048128936399789
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235049 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347323 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A081981.P13447048128936399789

/-!
# A081982: Primes p such that p+1 is divisible by the digital product (of nonzero digits) of p.

The programs for A081982, there is no canonical definition to state claims against.
-/

/-! ## A081982.P9939178423689390582

`p?[lt[(n+1)%A051801(n), 1]]`
-/

namespace A081982.P9939178423689390582
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A051801 n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A081982.P9939178423689390582

/-! ## A081982.P12918063556091590754

`or(A081981(n+1), A245167(A000041(n)))`
-/

namespace A081982.P12918063556091590754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A081981 (n + 1)) (A245167 (A000041 n).toNat)

end

end A081982.P12918063556091590754

/-!
# A081983: Primes p such that p-1 is divisible by every nonzero digit of p.

The programs for A081983, there is no canonical definition to state claims against.
-/

/-! ## A081983.P13079790999555778283

`∩[A059637(n+1), A133506(n+1)]`
-/

namespace A081983.P13079790999555778283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059637 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133506 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081983.P13079790999555778283

/-! ## A081983.P4915634752369444115

`∩[A059308(n+1), A133506(n+1)]`
-/

namespace A081983.P4915634752369444115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059308 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133506 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081983.P4915634752369444115

/-! ## A081983.P11105382993337330352

`∩[A040150(n+1), A357929(n+1)]`
-/

namespace A081983.P11105382993337330352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040150 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357929 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081983.P11105382993337330352

/-! ## A081983.P287720955665115383

`∩[A045405(n+1), A357929(n+1)]`
-/

namespace A081983.P287720955665115383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045405 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357929 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081983.P287720955665115383

/-!
# A081984: Primes p such that p-1 is divisible by the digital product ( of nonzero digits) of p.

The programs for A081984, there is no canonical definition to state claims against.
-/

/-! ## A081984.P17232256866152724251

`p?[eq[0, (n-1)%A051801(n)]]`
-/

namespace A081984.P17232256866152724251
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - 1) (A051801 n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A081984.P17232256866152724251

/-! ## A081984.P17026345052335998225

`A081983(lt[A079955(n), A247143(n)])`
-/

namespace A081984.P17026345052335998225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079955 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247143 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081983 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A081984.P17026345052335998225

/-!
# A081985: Hypotenuses of primitive Pythagorean triangles with even short leg (or odd long leg) sorted on semiperimeter.

The programs for A081985, there is no canonical definition to state claims against.
-/

/-! ## A081985.P9623059399225175855

`record[A128006(n+5)%A127956(n+1)]`
-/

namespace A081985.P9623059399225175855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A128006 (n + 5)) (A127956 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081985.P9623059399225175855

/-! ## A081985.P3224903779949248955

`A004016(A079385(n+1))+A002144(n+3)`
-/

namespace A081985.P3224903779949248955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 (A079385 (n + 1)).toNat + A002144 (n + 3)

end

end A081985.P3224903779949248955

/-! ## A081985.P16850461799838025783

`record[A128006(n+5)-A034542(n+1)]`
-/

namespace A081985.P16850461799838025783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128006 (n + 5) - A034542 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081985.P16850461799838025783

/-! ## A081985.P1128390934042973443

`A301682(3*n+4)-A319099(A032443(n))`
-/

namespace A081985.P1128390934042973443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301682 (3 * n + 4) - A319099 (A032443 n).toNat

end

end A081985.P1128390934042973443

/-!
# A081987: a(n) = {A081982(n)+1}/d, where d is the product of nonzero digits of A081982(n).

The programs for A081987, there is no canonical definition to state claims against.
-/

/-! ## A081987.P18017306225826229544

`A000203(A081982(n+1))/A051801(A081982(n+1))`
-/

namespace A081987.P18017306225826229544
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (A081982 (n + 1)).toNat : ℚ) / (A051801 (A081982 (n + 1)).toNat : ℚ)

end

end A081987.P18017306225826229544

/-!
# A081988: Product of digits + 1 is a prime.

The programs for A081988, the canonical program `A081988.P13950426844741901832` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081988 has offset 1).

The definition of A081988 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3124 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081988.P17331846450774172590

`eq[1, A001222(∏{digits}[n, #]+1)]`
-/

namespace A081988.P17331846450774172590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).prod + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P17331846450774172590

namespace A081988

/-- `eq[1, A001222(∏{digits}[n, #]+1)]` -/
def P17331846450774172590.Spec : Prop :=
  ∀ n, (P17331846450774172590.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P10969526245461884527

`eq[A000010(∏{digits}[n, #]+1), ∏{digits}[n, #]]`
-/

namespace A081988.P10969526245461884527
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).prod + 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f4 n)).map fun (x : ℕ) => x).prod

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f3 j : ℤ)) n

end

end A081988.P10969526245461884527

namespace A081988

/-- `eq[A000010(∏{digits}[n, #]+1), ∏{digits}[n, #]]` -/
def P10969526245461884527.Spec : Prop :=
  ∀ n, (P10969526245461884527.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P9419551441423227797

`eq[0, A056897(A007954(n))]`
-/

namespace A081988.P9419551441423227797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056897 (A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P9419551441423227797

namespace A081988

/-- `eq[0, A056897(A007954(n))]` -/
def P9419551441423227797.Spec : Prop :=
  ∀ n, (P9419551441423227797.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P6104319974188155115

`eq[0, A094830(A007954(n)+1)]`
-/

namespace A081988.P6104319974188155115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094830 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P6104319974188155115

namespace A081988

/-- `eq[0, A094830(A007954(n)+1)]` -/
def P6104319974188155115.Spec : Prop :=
  ∀ n, (P6104319974188155115.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P13950426844741901832

`eq[1, A001065(A007954(n)+1)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A081988

/-- `eq[1, A001065(A007954(n)+1)]` -/
def P13950426844741901832.Spec : Prop :=
  ∀ n, (P13950426844741901832.a n : ℤ) = A081988 (n + 1)

theorem P13950426844741901832.correct : P13950426844741901832.Spec := by
  intro n
  simp only [A081988, Nat.add_sub_cancel]

end A081988

/-! ## A081988.P11785971545579170161

`eq[1, A001222(A007954(n)+1)]`
-/

namespace A081988.P11785971545579170161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P11785971545579170161

namespace A081988

/-- `eq[1, A001222(A007954(n)+1)]` -/
def P11785971545579170161.Spec : Prop :=
  ∀ n, (P11785971545579170161.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P15719677933640179273

`eq[1, A003415(A007954(n)+1)]`
-/

namespace A081988.P15719677933640179273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P15719677933640179273

namespace A081988

/-- `eq[1, A003415(A007954(n)+1)]` -/
def P15719677933640179273.Spec : Prop :=
  ∀ n, (P15719677933640179273.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P17409947690334870512

`eq[1, A010051(A007954(n)+1)]`
-/

namespace A081988.P17409947690334870512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P17409947690334870512

namespace A081988

/-- `eq[1, A010051(A007954(n)+1)]` -/
def P17409947690334870512.Spec : Prop :=
  ∀ n, (P17409947690334870512.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P1300041697533239762

`eq[1, A032741(A007954(n)+1)]`
-/

namespace A081988.P1300041697533239762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P1300041697533239762

namespace A081988

/-- `eq[1, A032741(A007954(n)+1)]` -/
def P1300041697533239762.Spec : Prop :=
  ∀ n, (P1300041697533239762.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P11314959644081605447

`eq[1, A054024(A007954(n)+1)]`
-/

namespace A081988.P11314959644081605447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054024 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P11314959644081605447

namespace A081988

/-- `eq[1, A054024(A007954(n)+1)]` -/
def P11314959644081605447.Spec : Prop :=
  ∀ n, (P11314959644081605447.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P5374574737985759591

`eq[1, A095112(A007954(n)+1)]`
-/

namespace A081988.P5374574737985759591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095112 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P5374574737985759591

namespace A081988

/-- `eq[1, A095112(A007954(n)+1)]` -/
def P5374574737985759591.Spec : Prop :=
  ∀ n, (P5374574737985759591.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P13342078419098411775

`eq[1, A105700(A007954(n)+1)]`
-/

namespace A081988.P13342078419098411775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P13342078419098411775

namespace A081988

/-- `eq[1, A105700(A007954(n)+1)]` -/
def P13342078419098411775.Spec : Prop :=
  ∀ n, (P13342078419098411775.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P1479154671477953440

`eq[1, A318827(A007954(n)+1)]`
-/

namespace A081988.P1479154671477953440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318827 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P1479154671477953440

namespace A081988

/-- `eq[1, A318827(A007954(n)+1)]` -/
def P1479154671477953440.Spec : Prop :=
  ∀ n, (P1479154671477953440.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P5961253191119133700

`eq[1, A340070(A007954(n)+1)]`
-/

namespace A081988.P5961253191119133700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340070 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P5961253191119133700

namespace A081988

/-- `eq[1, A340070(A007954(n)+1)]` -/
def P5961253191119133700.Spec : Prop :=
  ∀ n, (P5961253191119133700.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P2035315362137020184

`eq[2, A000005(A007954(n)+1)]`
-/

namespace A081988.P2035315362137020184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P2035315362137020184

namespace A081988

/-- `eq[2, A000005(A007954(n)+1)]` -/
def P2035315362137020184.Spec : Prop :=
  ∀ n, (P2035315362137020184.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P9113558631874339703

`eq[2, A073855(A007954(n)+1)]`
-/

namespace A081988.P9113558631874339703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073855 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P9113558631874339703

namespace A081988

/-- `eq[2, A073855(A007954(n)+1)]` -/
def P9113558631874339703.Spec : Prop :=
  ∀ n, (P9113558631874339703.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P2103261458345503977

`eq[2, A217895(A007954(n)+1)]`
-/

namespace A081988.P2103261458345503977
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217895 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P2103261458345503977

namespace A081988

/-- `eq[2, A217895(A007954(n)+1)]` -/
def P2103261458345503977.Spec : Prop :=
  ∀ n, (P2103261458345503977.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P8306685684567455673

`eq[1, A001222(A230099(n)+1-n)]`
-/

namespace A081988.P8306685684567455673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A230099 n + (1 - (n : ℤ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P8306685684567455673

namespace A081988

/-- `eq[1, A001222(A230099(n)+1-n)]` -/
def P8306685684567455673.Spec : Prop :=
  ∀ n, (P8306685684567455673.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P8050066318456152845

`eq[A055641(n), A072670(A007954(n))]`
-/

namespace A081988.P8050066318456152845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072670 (A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081988.P8050066318456152845

namespace A081988

/-- `eq[A055641(n), A072670(A007954(n))]` -/
def P8050066318456152845.Spec : Prop :=
  ∀ n, (P8050066318456152845.a n : ℤ) = A081988 (n + 1)

end A081988

/-! ## A081988.P16057720504447283563

`eq[A000010(A007954(n)+1), A007954(n)]`
-/

namespace A081988.P16057720504447283563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A007954 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007954 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081988.P16057720504447283563

namespace A081988

/-- `eq[A000010(A007954(n)+1), A007954(n)]` -/
def P16057720504447283563.Spec : Prop :=
  ∀ n, (P16057720504447283563.a n : ℤ) = A081988 (n + 1)

end A081988

/-!
# A081989: Numbers k such that 1 + product of digits of k is a square greater than 1.

The programs for A081989, the canonical program `A081989.P12347566630486416426` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081989 has offset 1).

The definition of A081989 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 998 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081989.P12347566630486416426

`eq[0, A267866(A007954(n))]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A081989

/-- `eq[0, A267866(A007954(n))]` -/
def P12347566630486416426.Spec : Prop :=
  ∀ n, (P12347566630486416426.a n : ℤ) = A081989 (n + 1)

theorem P12347566630486416426.correct : P12347566630486416426.Spec := by
  intro n
  simp only [A081989, Nat.add_sub_cancel]

end A081989

/-! ## A081989.P7144806562423058533

`eq[A055641(n), A082375(A007954(n))]`
-/

namespace A081989.P7144806562423058533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082375 (A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081989.P7144806562423058533

namespace A081989

/-- `eq[A055641(n), A082375(A007954(n))]` -/
def P7144806562423058533.Spec : Prop :=
  ∀ n, (P7144806562423058533.a n : ℤ) = A081989 (n + 1)

end A081989

/-! ## A081989.P16153306037171598052

`eq[A067898(n), A082375(A007954(n))]`
-/

namespace A081989.P16153306037171598052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067898 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082375 (A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081989.P16153306037171598052

namespace A081989

/-- `eq[A067898(n), A082375(A007954(n))]` -/
def P16153306037171598052.Spec : Prop :=
  ∀ n, (P16153306037171598052.a n : ℤ) = A081989 (n + 1)

end A081989

/-! ## A081989.P6489014482029210641

`eq[A168046(n), A275437(A007954(n))]`
-/

namespace A081989.P6489014482029210641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168046 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275437 (A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081989.P6489014482029210641

namespace A081989

/-- `eq[A168046(n), A275437(A007954(n))]` -/
def P6489014482029210641.Spec : Prop :=
  ∀ n, (P6489014482029210641.a n : ℤ) = A081989 (n + 1)

end A081989

/-! ## A081989.P10193134928285392120

`eq[A168046(n), A275437(A051801(n))]`
-/

namespace A081989.P10193134928285392120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168046 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275437 (A051801 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081989.P10193134928285392120

namespace A081989

/-- `eq[A168046(n), A275437(A051801(n))]` -/
def P10193134928285392120.Spec : Prop :=
  ∀ n, (P10193134928285392120.a n : ℤ) = A081989 (n + 1)

end A081989

/-! ## A081989.P4474278359269749488

`eq[A010052(A007954(n)+1), A168046(n)]`
-/

namespace A081989.P4474278359269749488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A007954 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081989.P4474278359269749488

namespace A081989

/-- `eq[A010052(A007954(n)+1), A168046(n)]` -/
def P4474278359269749488.Spec : Prop :=
  ∀ n, (P4474278359269749488.a n : ℤ) = A081989 (n + 1)

end A081989

/-! ## A081989.P8281147272048909696

`eq[A002828(A051801(n)+1), A168046(n)]`
-/

namespace A081989.P8281147272048909696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 (A051801 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081989.P8281147272048909696

namespace A081989

/-- `eq[A002828(A051801(n)+1), A168046(n)]` -/
def P8281147272048909696.Spec : Prop :=
  ∀ n, (P8281147272048909696.a n : ℤ) = A081989 (n + 1)

end A081989

/-! ## A081989.P7891500531700323709

`eq[A055641(n), A341862(A007954(n)+1)]`
-/

namespace A081989.P7891500531700323709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341862 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081989.P7891500531700323709

namespace A081989

/-- `eq[A055641(n), A341862(A007954(n)+1)]` -/
def P7891500531700323709.Spec : Prop :=
  ∀ n, (P7891500531700323709.a n : ℤ) = A081989 (n + 1)

end A081989

/-!
# A081990: Numbers k that have no zero digits and such that both k+1 and (product of digits of k) + 1 are squares.

The programs for A081990, there is no canonical definition to state claims against.
-/

/-! ## A081990.P555628783668409347

`∩[n²-1, A081989(n+1)]`
-/

namespace A081990.P555628783668409347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081989 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081990.P555628783668409347

/-! ## A081990.P382052480293213709

`∩[A081989(n+1), A005563(n)]`
-/

namespace A081990.P382052480293213709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081990.P382052480293213709

/-! ## A081990.P1277212601691695417

`∩[A081989(n+1), A132411(n)]`
-/

namespace A081990.P1277212601691695417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132411 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081990.P1277212601691695417

/-!
# A081991: Numbers in ascending order formed by using all the digits of the next n numbers.

The programs for A081991, there is no canonical definition to state claims against.
-/

/-! ## A081991.P1653274542509776696

`eq[A014681(A086066(n)), A139337(n)]`
-/

namespace A081991.P1653274542509776696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A086066 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139337 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081991.P1653274542509776696

/-! ## A081991.P10353603244174980477

`eq[A107128(A086066(n)), A136400(n)]`
-/

namespace A081991.P10353603244174980477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107128 (A086066 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136400 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081991.P10353603244174980477

/-!
# A081992: a(n) = count of numbers formed using the digits of next n numbers.

The programs for A081992, there is no canonical definition to state claims against.
-/

/-! ## A081992.P11315121782304828579

`A094348(A133025(n+1))*A198888(n)`
-/

namespace A081992.P11315121782304828579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094348 (A133025 (n + 1)).toNat * A198888 n

end

end A081992.P11315121782304828579

/-!
# A081995: Diagonal of triangle A081994.

The programs for A081995, there is no canonical definition to state claims against.
-/

/-! ## A081995.P9790620826535834210

`A081994(∑[1+n])`
-/

namespace A081995.P9790620826535834210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081994 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081995.P9790620826535834210

/-!
# A081996: First column of triangle A081994.

The programs for A081996, there is no canonical definition to state claims against.
-/

/-! ## A081996.P245584026934640477

`A081994(1+∑[n])`
-/

namespace A081996.P245584026934640477
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081994 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081996.P245584026934640477

/-! ## A081996.P12260000487765200800

`record[A010054(n)*A081994(n+1)]`
-/

namespace A081996.P12260000487765200800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A081994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081996.P12260000487765200800

/-! ## A081996.P17194777236799624931

`record[A081994(n+1)/A008949(n)]`
-/

namespace A081996.P17194777236799624931
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081994 (n + 1) : ℚ) / (A008949 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081996.P17194777236799624931

/-!
# A081997: Row sums in triangle A081994.

The programs for A081997, there is no canonical definition to state claims against.
-/

/-! ## A081997.P12395192812728496115

`∑[A328674(∑[A081118(n+1)])]`
-/

namespace A081997.P12395192812728496115
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081118 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328674 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081997.P12395192812728496115

/-! ## A081997.P7637373452763026740

`∑[A328674(∑[A247648(n+1)])]`
-/

namespace A081997.P7637373452763026740
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247648 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328674 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081997.P7637373452763026740

/-! ## A081997.P11568223724674722288

`∑[A328674(∑[A272872(n+1)])]`
-/

namespace A081997.P11568223724674722288
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272872 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328674 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081997.P11568223724674722288

/-!
# A081998: Square array read by antidiagonals, alternating upwards and downwards: T(i, j) is the least number that is greater than the previous term and coprime to every number on the same row or column.

The programs for A081998, there is no canonical definition to state claims against.
-/

/-! ## A081998.P10534051144790941954

`lt[A013599(A018783(n)), A002024(3*n+1)]`
-/

namespace A081998.P10534051144790941954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013599 (A018783 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (3 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A081998.P10534051144790941954

/-! ## A081998.P10907612044651000212

`record[A093875(A333337(n+1))]`
-/

namespace A081998.P10907612044651000212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093875 (A333337 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081998.P10907612044651000212

/-! ## A081998.P318098423624503090

`record[A093875(or(1, A333337(n)))]`
-/

namespace A081998.P318098423624503090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093875 (Int.lor 1 (A333337 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081998.P318098423624503090

/-! ## A081998.P8502934097480430877

`∑[A160520(A002260(A027988(n)))]`
-/

namespace A081998.P8502934097480430877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160520 (A002260 (A027988 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081998.P8502934097480430877

/-! ## A081998.P14597404040052107250

`record[A093875(A109613(A333337(n)))]`
-/

namespace A081998.P14597404040052107250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093875 (A109613 (A333337 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081998.P14597404040052107250

/-!
# A081999: First row of array in A081998.

The programs for A081999, there is no canonical definition to state claims against.
-/

/-! ## A081999.P14717332165652250655

`A081998(A266304(n))`
-/

namespace A081999.P14717332165652250655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081998 (A266304 n).toNat

end

end A081999.P14717332165652250655

