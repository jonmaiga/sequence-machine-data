import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C011
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C027
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C046
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C011
import Seq.B002.C000
import Seq.B002.C003
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C011
import Seq.Opaque.C014
import Seq.Opaque.C016
import Seq.Opaque.C018
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C023
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A042101: Denominators of continued fraction convergents to sqrt(574).

The programs for A042101, there is no canonical definition to state claims against.
-/

/-! ## A042101.P14103170017412678923

`A004525(A042103(n))`
-/

namespace A042101.P14103170017412678923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A042103 n).toNat

end

end A042101.P14103170017412678923

/-!
# A042102: Numerators of continued fraction convergents to sqrt(575).

The programs for A042102, the canonical program `A042102.P3419314884133079675` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042102 has offset 0).

The definition of A042102 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042102.P3419314884133079675

`ogf((23+24x+23x^2-x^3)/(1-48x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042102

/-- `ogf((23+24x+23x^2-x^3)/(1-48x^2+x^4))` -/
def P3419314884133079675.Spec : Prop :=
  ∀ n, P3419314884133079675.a n = A042102 n

theorem P3419314884133079675.correct : P3419314884133079675.Spec := by
  intro n
  simp only [A042102]

end A042102

/-! ## A042102.P17267403583004917864

`∪[A114051(n+1), Δ[A114051(n)]]`
-/

namespace A042102.P17267403583004917864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114051 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114051 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A042102.P17267403583004917864

namespace A042102

/-- `∪[A114051(n+1), Δ[A114051(n)]]` -/
def P17267403583004917864.Spec : Prop :=
  ∀ n, (P17267403583004917864.a n : ℤ) = A042102 n

end A042102

/-!
# A042103: Denominators of continued fraction convergents to sqrt(575).

The programs for A042103, the canonical program `A042103.P1497681573511559934` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042103 has offset 0).

The definition of A042103 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042103.P8304544766896028480

`ogf((1+x-x^2)/(1-48x^2+x^4))`
-/

namespace A042103.P8304544766896028480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, 0, -48, 0, 1] n

end

end A042103.P8304544766896028480

namespace A042103

/-- `ogf((1+x-x^2)/(1-48x^2+x^4))` -/
def P8304544766896028480.Spec : Prop :=
  ∀ n, P8304544766896028480.a n = A042103 n

/-- Found by the tactic `generating_function`. -/
theorem P8304544766896028480.correct : P8304544766896028480.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A042103, Nat.add_sub_cancel, A042103.P8304544766896028480.a, A042103.P1497681573511559934.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A042103

/-! ## A042103.P1497681573511559934

`48*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=47, a(3)=48`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042103

/-- `48*a(n-2)-a(n-4)` -/
def P1497681573511559934.Spec : Prop :=
  ∀ n, P1497681573511559934.a n = A042103 n

theorem P1497681573511559934.correct : P1497681573511559934.Spec := by
  intro n
  simp only [A042103]

end A042103

/-!
# A042104: Numerators of continued fraction convergents to sqrt(577).

The programs for A042104, the canonical program `A042104.P11014654839049650762` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042104 has offset 0).

The definition of A042104 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042104.P11014654839049650762

`ogf((24+x)/(1-48x-x^2))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042104

/-- `ogf((24+x)/(1-48x-x^2))` -/
def P11014654839049650762.Spec : Prop :=
  ∀ n, P11014654839049650762.a n = A042104 n

theorem P11014654839049650762.correct : P11014654839049650762.Spec := by
  intro n
  simp only [A042104]

end A042104

/-!
# A042105: Denominators of continued fraction convergents to sqrt(577).

The programs for A042105, the canonical program `A042105.P17037170167803502363` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042105 has offset 0).

The definition of A042105 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042105.P3017034057785259217

`ogf(1/(1-48x-x^2))`
-/

namespace A042105.P3017034057785259217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -48, -1] n

end

end A042105.P3017034057785259217

namespace A042105

/-- `ogf(1/(1-48x-x^2))` -/
def P3017034057785259217.Spec : Prop :=
  ∀ n, P3017034057785259217.a n = A042105 n

/-- Found by the tactic `generating_function`. -/
theorem P3017034057785259217.correct : P3017034057785259217.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A042105, Nat.add_sub_cancel, A042105.P3017034057785259217.a, A042105.P17037170167803502363.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A042105

/-! ## A042105.P17037170167803502363

`48*a(n-1)+a(n-2)` with `a(0)=1, a(1)=48`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042105

/-- `48*a(n-1)+a(n-2)` -/
def P17037170167803502363.Spec : Prop :=
  ∀ n, (P17037170167803502363.a n : ℤ) = A042105 n

theorem P17037170167803502363.correct : P17037170167803502363.Spec := by
  intro n
  simp only [A042105]

end A042105

/-! ## A042105.P8347979528656152387

`xor(1, a(n-1)²)/a(n-2)` with `a(0)=1, a(1)=48`
-/

namespace A042105.P8347979528656152387
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 48] fun n a =>
  (Int.xor 1 (SequenceMachineLib.roundAway (a (n - 1) ^ 2)) : ℚ) / a (n - 2)

end

end A042105.P8347979528656152387

namespace A042105

/-- `xor(1, a(n-1)²)/a(n-2)` -/
def P8347979528656152387.Spec : Prop :=
  ∀ n, P8347979528656152387.a n = (A042105 n : ℚ)

end A042105

/-! ## A042105.P15457243864292728990

`floor((a(n-1)²+1)/a(n-2))` with `a(0)=1, a(1)=48`
-/

namespace A042105.P15457243864292728990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 48] fun n a =>
  ⌊(a (n - 1) ^ 2 + 1 : ℚ) / (a (n - 2) : ℚ)⌋

end

end A042105.P15457243864292728990

namespace A042105

/-- `floor((a(n-1)²+1)/a(n-2))` -/
def P15457243864292728990.Spec : Prop :=
  ∀ n, P15457243864292728990.a n = A042105 n

end A042105

/-!
# A042106: Numerators of continued fraction convergents to sqrt(578).

The programs for A042106, there is no canonical definition to state claims against.
-/

/-! ## A042106.P4681999752433536075

`A119016(∑[A033999(n)+8])`
-/

namespace A042106.P4681999752433536075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n + 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119016 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A042106.P4681999752433536075

/-! ## A042106.P13291829434724238484

`A331115(A059841(n)+6*n+5)`
-/

namespace A042106.P13291829434724238484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331115 (A059841 n + (6 * n + 5 : ℤ)).toNat

end

end A042106.P13291829434724238484

/-! ## A042106.P15920211093860223341

`A143607(A059841(n)+8*n+6)`
-/

namespace A042106.P15920211093860223341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143607 (A059841 n + (8 * n + 6 : ℤ)).toNat

end

end A042106.P15920211093860223341

/-! ## A042106.P7809235520119854338

`A082766(A004768(n)-A000035(n))`
-/

namespace A042106.P7809235520119854338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082766 (A004768 n - A000035 n).toNat

end

end A042106.P7809235520119854338

/-!
# A042108: Numerators of continued fraction convergents to sqrt(579).

The programs for A042108, the canonical program `A042108.P4036205183530622258` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042108 has offset 0).

The definition of A042108 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042108.P4036205183530622258

`ogf((24+385x+24x^2-x^3)/(1-770x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042108

/-- `ogf((24+385x+24x^2-x^3)/(1-770x^2+x^4))` -/
def P4036205183530622258.Spec : Prop :=
  ∀ n, P4036205183530622258.a n = A042108 n

theorem P4036205183530622258.correct : P4036205183530622258.Spec := by
  intro n
  simp only [A042108]

end A042108

/-!
# A042109: Denominators of continued fraction convergents to sqrt(579).

The programs for A042109, the canonical program `A042109.P1272833986943775657` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042109 has offset 0).

The definition of A042109 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042109.P1272833986943775657

`ogf((1+16x-x^2)/(1-770x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042109

/-- `ogf((1+16x-x^2)/(1-770x^2+x^4))` -/
def P1272833986943775657.Spec : Prop :=
  ∀ n, P1272833986943775657.a n = A042109 n

theorem P1272833986943775657.correct : P1272833986943775657.Spec := by
  intro n
  simp only [A042109]

end A042109

/-!
# A042110: Numerators of continued fraction convergents to sqrt(580).

The programs for A042110, the canonical program `A042110.P9634201192680252497` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042110 has offset 0).

The definition of A042110 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042110.P9634201192680252497

`ogf((24+289x+24x^2-x^3)/(1-578x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042110

/-- `ogf((24+289x+24x^2-x^3)/(1-578x^2+x^4))` -/
def P9634201192680252497.Spec : Prop :=
  ∀ n, P9634201192680252497.a n = A042110 n

theorem P9634201192680252497.correct : P9634201192680252497.Spec := by
  intro n
  simp only [A042110]

end A042110

/-! ## A042110.P9633425303762976853

`gcd(2, n)*A041264(n)`
-/

namespace A042110.P9633425303762976853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A041264 n

end

end A042110.P9633425303762976853

namespace A042110

/-- `gcd(2, n)*A041264(n)` -/
def P9633425303762976853.Spec : Prop :=
  ∀ n, P9633425303762976853.a n = A042110 n

end A042110

/-! ## A042110.P4195819646587524089

`A000034(1+n)*A041264(n)`
-/

namespace A042110.P4195819646587524089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (1 + n) * A041264 n

end

end A042110.P4195819646587524089

namespace A042110

/-- `A000034(1+n)*A041264(n)` -/
def P4195819646587524089.Spec : Prop :=
  ∀ n, P4195819646587524089.a n = A042110 n

end A042110

/-! ## A042110.P16201940204903323847

`A090316(n+1)/A000034(n)`
-/

namespace A042110.P16201940204903323847
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090316 (n + 1) : ℚ) / (A000034 n : ℚ)

end

end A042110.P16201940204903323847

namespace A042110

/-- `A090316(n+1)/A000034(n)` -/
def P16201940204903323847.Spec : Prop :=
  ∀ n, P16201940204903323847.a n = (A042110 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16201940204903323847.correct : P16201940204903323847.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A042110] [A042110.P16201940204903323847.a, A042110.P9634201192680252497.a] [A000034, A000034.P10773112074177680709.a, A090316, A090316.P8294252785946216393.a]

end A042110

/-! ## A042110.P3693525379827933199

`(3-A000034(n))*A041264(n)`
-/

namespace A042110.P3693525379827933199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - A000034 n) * A041264 n

end

end A042110.P3693525379827933199

namespace A042110

/-- `(3-A000034(n))*A041264(n)` -/
def P3693525379827933199.Spec : Prop :=
  ∀ n, P3693525379827933199.a n = A042110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3693525379827933199.correct : P3693525379827933199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042110] [A042110.P3693525379827933199.a, A042110.P9634201192680252497.a] [A000034, A000034.P10773112074177680709.a, A041264, A041264.P15008732142144828960.a]

end A042110

/-! ## A042110.P11895386468709535320

`A010124(3*n+1)*A041264(n)`
-/

namespace A042110.P11895386468709535320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010124 (3 * n + 1) * A041264 n

end

end A042110.P11895386468709535320

namespace A042110

/-- `A010124(3*n+1)*A041264(n)` -/
def P11895386468709535320.Spec : Prop :=
  ∀ n, P11895386468709535320.a n = A042110 n

end A042110

/-! ## A042110.P2259260972149448252

`A125916(A016861(n+1))*A041264(n)`
-/

namespace A042110.P2259260972149448252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125916 (A016861 (n + 1)).toNat * A041264 n

end

end A042110.P2259260972149448252

namespace A042110

/-- `A125916(A016861(n+1))*A041264(n)` -/
def P2259260972149448252.Spec : Prop :=
  ∀ n, P2259260972149448252.a n = A042110 n

end A042110

/-! ## A042110.P13969375774709638492

`A090316(n+1)/A125916(A016861(n))`
-/

namespace A042110.P13969375774709638492
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090316 (n + 1) : ℚ) / (A125916 (A016861 n).toNat : ℚ)

end

end A042110.P13969375774709638492

namespace A042110

/-- `A090316(n+1)/A125916(A016861(n))` -/
def P13969375774709638492.Spec : Prop :=
  ∀ n, P13969375774709638492.a n = (A042110 n : ℚ)

end A042110

/-! ## A042110.P10419099826137133491

`2/A125916(A016861(n))*A041264(n)`
-/

namespace A042110.P10419099826137133491
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A125916 (A016861 n).toNat : ℚ) * (A041264 n : ℚ)

end

end A042110.P10419099826137133491

namespace A042110

/-- `2/A125916(A016861(n))*A041264(n)` -/
def P10419099826137133491.Spec : Prop :=
  ∀ n, P10419099826137133491.a n = (A042110 n : ℚ)

end A042110

/-!
# A042111: Denominators of continued fraction convergents to sqrt(580).

The programs for A042111, the canonical program `A042111.P4827572744601733187` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042111 has offset 0).

The definition of A042111 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042111.P4827572744601733187

`ogf((1+12x-x^2)/(1-578x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042111

/-- `ogf((1+12x-x^2)/(1-578x^2+x^4))` -/
def P4827572744601733187.Spec : Prop :=
  ∀ n, P4827572744601733187.a n = A042111 n

theorem P4827572744601733187.correct : P4827572744601733187.Spec := by
  intro n
  simp only [A042111]

end A042111

/-! ## A042111.P6059645266077162211

`lcm(2, A041265(n))/2`
-/

namespace A042111.P6059645266077162211
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A041265 n) : ℚ) / 2

end

end A042111.P6059645266077162211

namespace A042111

/-- `lcm(2, A041265(n))/2` -/
def P6059645266077162211.Spec : Prop :=
  ∀ n, P6059645266077162211.a n = (A042111 n : ℚ)

end A042111

/-! ## A042111.P15686743775972180109

`A041265(n)/A000034(n)`
-/

namespace A042111.P15686743775972180109
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041265 n : ℚ) / (A000034 n : ℚ)

end

end A042111.P15686743775972180109

namespace A042111

/-- `A041265(n)/A000034(n)` -/
def P15686743775972180109.Spec : Prop :=
  ∀ n, P15686743775972180109.a n = (A042111 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15686743775972180109.correct : P15686743775972180109.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042111] [A042111.P15686743775972180109.a, A042111.P4827572744601733187.a] [A000034, A000034.P10773112074177680709.a, A041265, A041265.P4867592435535228165.a]

end A042111

/-! ## A042111.P7165353729894926006

`A041265(n)/Δ[A032766(n)]`
-/

namespace A042111.P7165353729894926006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041265 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A042111.P7165353729894926006

namespace A042111

/-- `A041265(n)/Δ[A032766(n)]` -/
def P7165353729894926006.Spec : Prop :=
  ∀ n, P7165353729894926006.a n = (A042111 n : ℚ)

end A042111

/-! ## A042111.P6319078972514855805

`A041265(n)/Δ[A001651(n+1)]`
-/

namespace A042111.P6319078972514855805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041265 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A042111.P6319078972514855805

namespace A042111

/-- `A041265(n)/Δ[A001651(n+1)]` -/
def P6319078972514855805.Spec : Prop :=
  ∀ n, P6319078972514855805.a n = (A042111 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P6319078972514855805.correct : P6319078972514855805.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A042111] [A042111.P6319078972514855805.f1, A042111.P6319078972514855805.a, A042111.P4827572744601733187.a] [A001651, A001651.P13723075172717705446.a, A041265, A041265.P4867592435535228165.a]

end A042111

/-! ## A042111.P9620249834421558558

`A041265(n)/A125916(A016861(n))`
-/

namespace A042111.P9620249834421558558
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041265 n : ℚ) / (A125916 (A016861 n).toNat : ℚ)

end

end A042111.P9620249834421558558

namespace A042111

/-- `A041265(n)/A125916(A016861(n))` -/
def P9620249834421558558.Spec : Prop :=
  ∀ n, P9620249834421558558.a n = (A042111 n : ℚ)

end A042111

/-!
# A042113: Denominators of continued fraction convergents to sqrt(581).

The programs for A042113, there is no canonical definition to state claims against.
-/

/-! ## A042113.P12844477127598657706

`A348553(A042112(n))-A042112(n)`
-/

namespace A042113.P12844477127598657706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348553 (A042112 n).toNat - A042112 n

end

end A042113.P12844477127598657706

/-!
# A042114: Numerators of continued fraction convergents to sqrt(582).

The programs for A042114, the canonical program `A042114.P8966457274020470853` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042114 has offset 0).

The definition of A042114 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042114.P8966457274020470853

`ogf((24+193x+24x^2-x^3)/(1-386x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042114

/-- `ogf((24+193x+24x^2-x^3)/(1-386x^2+x^4))` -/
def P8966457274020470853.Spec : Prop :=
  ∀ n, P8966457274020470853.a n = A042114 n

theorem P8966457274020470853.correct : P8966457274020470853.Spec := by
  intro n
  simp only [A042114]

end A042114

/-!
# A042115: Denominators of continued fraction convergents to sqrt(582).

The programs for A042115, the canonical program `A042115.P18221875790379452786` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042115 has offset 0).

The definition of A042115 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042115.P18221875790379452786

`ogf((1+8x-x^2)/(1-386x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042115

/-- `ogf((1+8x-x^2)/(1-386x^2+x^4))` -/
def P18221875790379452786.Spec : Prop :=
  ∀ n, P18221875790379452786.a n = A042115 n

theorem P18221875790379452786.correct : P18221875790379452786.Spec := by
  intro n
  simp only [A042115]

end A042115

/-!
# A042118: Numerators of continued fraction convergents to sqrt(584).

The programs for A042118, the canonical program `A042118.P2769299304279573123` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042118 has offset 0).

The definition of A042118 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042118.P2769299304279573123

`ogf((24+145x+24x^2-x^3)/(1-290x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042118

/-- `ogf((24+145x+24x^2-x^3)/(1-290x^2+x^4))` -/
def P2769299304279573123.Spec : Prop :=
  ∀ n, P2769299304279573123.a n = A042118 n

theorem P2769299304279573123.correct : P2769299304279573123.Spec := by
  intro n
  simp only [A042118]

end A042118

/-! ## A042118.P3639242446514670385

`gcd(2, n)*A041266(n)`
-/

namespace A042118.P3639242446514670385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A041266 n

end

end A042118.P3639242446514670385

namespace A042118

/-- `gcd(2, n)*A041266(n)` -/
def P3639242446514670385.Spec : Prop :=
  ∀ n, P3639242446514670385.a n = A042118 n

end A042118

/-! ## A042118.P11951152909299887729

`Δ[A007494(n)]*A041266(n)`
-/

namespace A042118.P11951152909299887729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041266 n

end

end A042118.P11951152909299887729

namespace A042118

/-- `Δ[A007494(n)]*A041266(n)` -/
def P11951152909299887729.Spec : Prop :=
  ∀ n, P11951152909299887729.a n = A042118 n

end A042118

/-! ## A042118.P7757960923041599996

`A000034(1+n)*A041266(n)`
-/

namespace A042118.P7757960923041599996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (1 + n) * A041266 n

end

end A042118.P7757960923041599996

namespace A042118

/-- `A000034(1+n)*A041266(n)` -/
def P7757960923041599996.Spec : Prop :=
  ∀ n, P7757960923041599996.a n = A042118 n

end A042118

/-! ## A042118.P18201081966718288850

`A040001(n+2)*A041266(n)`
-/

namespace A042118.P18201081966718288850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (n + 2) * A041266 n

end

end A042118.P18201081966718288850

namespace A042118

/-- `A040001(n+2)*A041266(n)` -/
def P18201081966718288850.Spec : Prop :=
  ∀ n, P18201081966718288850.a n = A042118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18201081966718288850.correct : P18201081966718288850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042118] [A042118.P18201081966718288850.a, A042118.P2769299304279573123.a] [A040001, A040001.P3736219326973752799.a, A041266, A041266.P9642868391504910974.a]

end A042118

/-! ## A042118.P6741683944154180167

`2/A000034(n)*A041266(n)`
-/

namespace A042118.P6741683944154180167
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A000034 n : ℚ) * (A041266 n : ℚ)

end

end A042118.P6741683944154180167

namespace A042118

/-- `2/A000034(n)*A041266(n)` -/
def P6741683944154180167.Spec : Prop :=
  ∀ n, P6741683944154180167.a n = (A042118 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6741683944154180167.correct : P6741683944154180167.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042118] [A042118.P6741683944154180167.a, A042118.P2769299304279573123.a] [A000034, A000034.P10773112074177680709.a, A041266, A041266.P9642868391504910974.a]

end A042118

/-! ## A042118.P7555931602007458144

`A041266(n)*A080425(A001651(n+1))`
-/

namespace A042118.P7555931602007458144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041266 n * A080425 (A001651 (n + 1)).toNat

end

end A042118.P7555931602007458144

namespace A042118

/-- `A041266(n)*A080425(A001651(n+1))` -/
def P7555931602007458144.Spec : Prop :=
  ∀ n, P7555931602007458144.a n = A042118 n

end A042118

/-!
# A042119: Denominators of continued fraction convergents to sqrt(584).

The programs for A042119, the canonical program `A042119.P14332724601761209707` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042119 has offset 0).

The definition of A042119 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042119.P14332724601761209707

`ogf((1+6x-x^2)/(1-290x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042119

/-- `ogf((1+6x-x^2)/(1-290x^2+x^4))` -/
def P14332724601761209707.Spec : Prop :=
  ∀ n, P14332724601761209707.a n = A042119 n

theorem P14332724601761209707.correct : P14332724601761209707.Spec := by
  intro n
  simp only [A042119]

end A042119

/-! ## A042119.P7413760131379794720

`lcm(2, A041267(n))/2`
-/

namespace A042119.P7413760131379794720
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A041267 n) : ℚ) / 2

end

end A042119.P7413760131379794720

namespace A042119

/-- `lcm(2, A041267(n))/2` -/
def P7413760131379794720.Spec : Prop :=
  ∀ n, P7413760131379794720.a n = (A042119 n : ℚ)

end A042119

/-! ## A042119.P18219782888328765552

`A041267(n)/A000034(n)`
-/

namespace A042119.P18219782888328765552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041267 n : ℚ) / (A000034 n : ℚ)

end

end A042119.P18219782888328765552

namespace A042119

/-- `A041267(n)/A000034(n)` -/
def P18219782888328765552.Spec : Prop :=
  ∀ n, P18219782888328765552.a n = (A042119 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P18219782888328765552.correct : P18219782888328765552.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042119] [A042119.P18219782888328765552.a, A042119.P14332724601761209707.a] [A000034, A000034.P10773112074177680709.a, A041267, A041267.P10511550520485210102.a]

end A042119

/-! ## A042119.P5052038807888355826

`A041267(n)/(A000035(n)+1)`
-/

namespace A042119.P5052038807888355826
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041267 n : ℚ) / (A000035 n + 1 : ℚ)

end

end A042119.P5052038807888355826

namespace A042119

/-- `A041267(n)/(A000035(n)+1)` -/
def P5052038807888355826.Spec : Prop :=
  ∀ n, P5052038807888355826.a n = (A042119 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5052038807888355826.correct : P5052038807888355826.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042119] [A042119.P5052038807888355826.a, A042119.P14332724601761209707.a] [A000035, A000035.P2023072528413494694.a, A041267, A041267.P10511550520485210102.a]

end A042119

/-! ## A042119.P11505725362292110937

`A041267(n)/A036447(n)%3`
-/

namespace A042119.P11505725362292110937
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041267 n : ℚ) / (Int.tmod (A036447 n) 3 : ℚ)

end

end A042119.P11505725362292110937

namespace A042119

/-- `A041267(n)/A036447(n)%3` -/
def P11505725362292110937.Spec : Prop :=
  ∀ n, P11505725362292110937.a n = (A042119 n : ℚ)

end A042119

/-! ## A042119.P14639975403393584668

`A041267(n)/A006519(n²+1)`
-/

namespace A042119.P14639975403393584668
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041267 n : ℚ) / (A006519 (n ^ 2 + 1) : ℚ)

end

end A042119.P14639975403393584668

namespace A042119

/-- `A041267(n)/A006519(n²+1)` -/
def P14639975403393584668.Spec : Prop :=
  ∀ n, P14639975403393584668.a n = (A042119 n : ℚ)

end A042119

/-! ## A042119.P15561503913567878172

`A041267(n)/A340346(n²+1)`
-/

namespace A042119.P15561503913567878172
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041267 n : ℚ) / (A340346 (n ^ 2 + 1) : ℚ)

end

end A042119.P15561503913567878172

namespace A042119

/-- `A041267(n)/A340346(n²+1)` -/
def P15561503913567878172.Spec : Prop :=
  ∀ n, P15561503913567878172.a n = (A042119 n : ℚ)

end A042119

/-! ## A042119.P10649716942554658169

`A041267(n)/Δ[A001651(n+1)]`
-/

namespace A042119.P10649716942554658169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041267 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A042119.P10649716942554658169

namespace A042119

/-- `A041267(n)/Δ[A001651(n+1)]` -/
def P10649716942554658169.Spec : Prop :=
  ∀ n, P10649716942554658169.a n = (A042119 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10649716942554658169.correct : P10649716942554658169.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042119] [A042119.P10649716942554658169.f1, A042119.P10649716942554658169.a, A042119.P14332724601761209707.a] [A001651, A001651.P13723075172717705446.a, A041267, A041267.P10511550520485210102.a]

end A042119

/-! ## A042119.P4259682132812542863

`A041267(n)/A014963(A006519(n+1))`
-/

namespace A042119.P4259682132812542863
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041267 n : ℚ) / (A014963 (A006519 (n + 1)).toNat : ℚ)

end

end A042119.P4259682132812542863

namespace A042119

/-- `A041267(n)/A014963(A006519(n+1))` -/
def P4259682132812542863.Spec : Prop :=
  ∀ n, P4259682132812542863.a n = (A042119 n : ℚ)

end A042119

/-! ## A042119.P14811734206911375478

`A041267(n)/A020639(A340346(n+1))`
-/

namespace A042119.P14811734206911375478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041267 n : ℚ) / (A020639 (A340346 (n + 1)).toNat : ℚ)

end

end A042119.P14811734206911375478

namespace A042119

/-- `A041267(n)/A020639(A340346(n+1))` -/
def P14811734206911375478.Spec : Prop :=
  ∀ n, P14811734206911375478.a n = (A042119 n : ℚ)

end A042119

/-!
# A042126: Numerators of continued fraction convergents to sqrt(588).

The programs for A042126, the canonical program `A042126.P7405003624613542575` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042126 has offset 0).

The definition of A042126 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042126.P7405003624613542575

`ogf((24+97x+24x^2-x^3)/(1-194x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042126

/-- `ogf((24+97x+24x^2-x^3)/(1-194x^2+x^4))` -/
def P7405003624613542575.Spec : Prop :=
  ∀ n, P7405003624613542575.a n = A042126 n

theorem P7405003624613542575.correct : P7405003624613542575.Spec := by
  intro n
  simp only [A042126]

end A042126

/-! ## A042126.P9174151363904581594

`Δ[A007494(n)]*A041268(n)`
-/

namespace A042126.P9174151363904581594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041268 n

end

end A042126.P9174151363904581594

namespace A042126

/-- `Δ[A007494(n)]*A041268(n)` -/
def P9174151363904581594.Spec : Prop :=
  ∀ n, P9174151363904581594.a n = A042126 n

end A042126

/-! ## A042126.P8119881489469355379

`ratio[A060546(n)]*A041268(n)`
-/

namespace A042126.P8119881489469355379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060546 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A041268 n : ℚ)

end

end A042126.P8119881489469355379

namespace A042126

/-- `ratio[A060546(n)]*A041268(n)` -/
def P8119881489469355379.Spec : Prop :=
  ∀ n, P8119881489469355379.a n = (A042126 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8119881489469355379.correct : P8119881489469355379.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042126] [A042126.P8119881489469355379.f1, A042126.P8119881489469355379.a, A042126.P7405003624613542575.a] [A041268, A041268.P5768421299421949927.a, A060546, A060546.P1654444225821562750.a, A016116, A016116.P661627231399665482.a]

end A042126

/-! ## A042126.P17442041230234919728

`A000034(1+n)*A041268(n)`
-/

namespace A042126.P17442041230234919728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (1 + n) * A041268 n

end

end A042126.P17442041230234919728

namespace A042126

/-- `A000034(1+n)*A041268(n)` -/
def P17442041230234919728.Spec : Prop :=
  ∀ n, P17442041230234919728.a n = A042126 n

end A042126

/-! ## A042126.P5117566263922950126

`2/A000034(n)*A041268(n)`
-/

namespace A042126.P5117566263922950126
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A000034 n : ℚ) * (A041268 n : ℚ)

end

end A042126.P5117566263922950126

namespace A042126

/-- `2/A000034(n)*A041268(n)` -/
def P5117566263922950126.Spec : Prop :=
  ∀ n, P5117566263922950126.a n = (A042126 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5117566263922950126.correct : P5117566263922950126.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042126] [A042126.P5117566263922950126.a, A042126.P7405003624613542575.a] [A000034, A000034.P10773112074177680709.a, A041268, A041268.P5768421299421949927.a]

end A042126

/-! ## A042126.P3511327501652802221

`A014695((n+1)²)*A041268(n)`
-/

namespace A042126.P3511327501652802221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014695 ((n + 1) ^ 2) * A041268 n

end

end A042126.P3511327501652802221

namespace A042126

/-- `A014695((n+1)²)*A041268(n)` -/
def P3511327501652802221.Spec : Prop :=
  ∀ n, P3511327501652802221.a n = A042126 n

end A042126

/-! ## A042126.P198070920283125366

`A010673(n+1)!*A041268(n)`
-/

namespace A042126.P198070920283125366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A010673 (n + 1)).toNat : ℤ) * A041268 n

end

end A042126.P198070920283125366

namespace A042126

/-- `A010673(n+1)!*A041268(n)` -/
def P198070920283125366.Spec : Prop :=
  ∀ n, P198070920283125366.a n = A042126 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P198070920283125366.correct : P198070920283125366.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042126] [A042126.P198070920283125366.a, A042126.P7405003624613542575.a] [A010673, A010673.P315411129155871031.a, A041268, A041268.P5768421299421949927.a]

end A042126

/-!
# A042127: Denominators of continued fraction convergents to sqrt(588).

The programs for A042127, the canonical program `A042127.P11072726425988701643` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042127 has offset 0).

The definition of A042127 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042127.P12362868258113027280

`ogf((1+4x-x^2)/(1-194x^2+x^4))`
-/

namespace A042127.P12362868258113027280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -1] [1, 0, -194, 0, 1] n

end

end A042127.P12362868258113027280

namespace A042127

/-- `ogf((1+4x-x^2)/(1-194x^2+x^4))` -/
def P12362868258113027280.Spec : Prop :=
  ∀ n, P12362868258113027280.a n = A042127 n

/-- Found by the tactic `generating_function`. -/
theorem P12362868258113027280.correct : P12362868258113027280.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A042127, Nat.add_sub_cancel, A042127.P12362868258113027280.a, A042127.P11072726425988701643.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A042127

/-! ## A042127.P11072726425988701643

`194*a(n-2)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=193, a(3)=776`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042127

/-- `194*a(n-2)-a(n-4)` -/
def P11072726425988701643.Spec : Prop :=
  ∀ n, P11072726425988701643.a n = A042127 n

theorem P11072726425988701643.correct : P11072726425988701643.Spec := by
  intro n
  simp only [A042127]

end A042127

/-! ## A042127.P5021267762476192107

`lcm(2, A041269(n))/2`
-/

namespace A042127.P5021267762476192107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A041269 n) : ℚ) / 2

end

end A042127.P5021267762476192107

namespace A042127

/-- `lcm(2, A041269(n))/2` -/
def P5021267762476192107.Spec : Prop :=
  ∀ n, P5021267762476192107.a n = (A042127 n : ℚ)

end A042127

/-! ## A042127.P7031015450441370605

`A041269(n)/A000034(n)`
-/

namespace A042127.P7031015450441370605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041269 n : ℚ) / (A000034 n : ℚ)

end

end A042127.P7031015450441370605

namespace A042127

/-- `A041269(n)/A000034(n)` -/
def P7031015450441370605.Spec : Prop :=
  ∀ n, P7031015450441370605.a n = (A042127 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7031015450441370605.correct : P7031015450441370605.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042127] [A042127.P7031015450441370605.a, A042127.P11072726425988701643.a] [A000034, A000034.P10773112074177680709.a, A041269, A041269.P17218386020100786549.a]

end A042127

/-! ## A042127.P6604720449551906131

`A041269(n)/A010673(n)!`
-/

namespace A042127.P6604720449551906131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041269 n : ℚ) / (Nat.factorial (A010673 n).toNat : ℚ)

end

end A042127.P6604720449551906131

namespace A042127

/-- `A041269(n)/A010673(n)!` -/
def P6604720449551906131.Spec : Prop :=
  ∀ n, P6604720449551906131.a n = (A042127 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6604720449551906131.correct : P6604720449551906131.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042127] [A042127.P6604720449551906131.a, A042127.P11072726425988701643.a] [A010673, A010673.P315411129155871031.a, A041269, A041269.P17218386020100786549.a]

end A042127

/-! ## A042127.P6819658707886973973

`A041269(n)/Δ[A032766(n)]`
-/

namespace A042127.P6819658707886973973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041269 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A042127.P6819658707886973973

namespace A042127

/-- `A041269(n)/Δ[A032766(n)]` -/
def P6819658707886973973.Spec : Prop :=
  ∀ n, P6819658707886973973.a n = (A042127 n : ℚ)

end A042127

/-! ## A042127.P18411831029597010197

`A041269(n)/A001075(n)%3`
-/

namespace A042127.P18411831029597010197
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041269 n : ℚ) / (Int.tmod (A001075 n) 3 : ℚ)

end

end A042127.P18411831029597010197

namespace A042127

/-- `A041269(n)/A001075(n)%3` -/
def P18411831029597010197.Spec : Prop :=
  ∀ n, P18411831029597010197.a n = (A042127 n : ℚ)

end A042127

/-! ## A042127.P10952691542812341352

`A041269(n)/A006519(n²+1)`
-/

namespace A042127.P10952691542812341352
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041269 n : ℚ) / (A006519 (n ^ 2 + 1) : ℚ)

end

end A042127.P10952691542812341352

namespace A042127

/-- `A041269(n)/A006519(n²+1)` -/
def P10952691542812341352.Spec : Prop :=
  ∀ n, P10952691542812341352.a n = (A042127 n : ℚ)

end A042127

/-! ## A042127.P5536803859730290341

`A041269(n)/A001221(A033476(n))`
-/

namespace A042127.P5536803859730290341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041269 n : ℚ) / (A001221 (A033476 n).toNat : ℚ)

end

end A042127.P5536803859730290341

namespace A042127

/-- `A041269(n)/A001221(A033476(n))` -/
def P5536803859730290341.Spec : Prop :=
  ∀ n, P5536803859730290341.a n = (A042127 n : ℚ)

end A042127

/-! ## A042127.P2314330780065841508

`A041269(n)/A000032(∑[A033999(n)])`
-/

namespace A042127.P2314330780065841508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041269 n : ℚ) / (A000032 (∑ j ∈ Finset.range (n + 1), f1 j).toNat : ℚ)

end

end A042127.P2314330780065841508

namespace A042127

/-- `A041269(n)/A000032(∑[A033999(n)])` -/
def P2314330780065841508.Spec : Prop :=
  ∀ n, P2314330780065841508.a n = (A042127 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2314330780065841508.correct : P2314330780065841508.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042127] [A042127.P2314330780065841508.f1, A042127.P2314330780065841508.a, A042127.P11072726425988701643.a] [A000032, A000032.P8352177345629330861.a, A033999, A033999.P17703899380244199787.a, A041269, A041269.P17218386020100786549.a]

end A042127

/-!
# A042129: Denominators of continued fraction convergents to sqrt(589).

The programs for A042129, there is no canonical definition to state claims against.
-/

/-! ## A042129.P4138504874922948324

`A346474(n)+A304716(A000079(n))`
-/

namespace A042129.P4138504874922948324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346474 n + A304716 (A000079 n).toNat

end

end A042129.P4138504874922948324

/-!
# A042131: Denominators of continued fraction convergents to sqrt(590).

The programs for A042131, there is no canonical definition to state claims against.
-/

/-! ## A042131.P2518634522971772698

`A352961(A329627(n+1))`
-/

namespace A042131.P2518634522971772698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352961 (A329627 (n + 1)).toNat

end

end A042131.P2518634522971772698

/-!
# A042133: Denominators of continued fraction convergents to sqrt(591).

The programs for A042133, there is no canonical definition to state claims against.
-/

/-! ## A042133.P11050693948166003066

`A007306(A123894(n)-A141310(n))`
-/

namespace A042133.P11050693948166003066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007306 (A123894 n - A141310 n).toNat

end

end A042133.P11050693948166003066

/-!
# A042134: Numerators of continued fraction convergents to sqrt(592).

The programs for A042134, the canonical program `A042134.P847948777312786986` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042134 has offset 0).

The definition of A042134 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042134.P847948777312786986

`ogf((24+73x+24x^2-x^3)/(1-146x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042134

/-- `ogf((24+73x+24x^2-x^3)/(1-146x^2+x^4))` -/
def P847948777312786986.Spec : Prop :=
  ∀ n, P847948777312786986.a n = A042134 n

theorem P847948777312786986.correct : P847948777312786986.Spec := by
  intro n
  simp only [A042134]

end A042134

/-! ## A042134.P7175190650957028824

`gcd(2, n)²*A041060(n)`
-/

namespace A042134.P7175190650957028824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n ^ 2 : ℤ) * A041060 n

end

end A042134.P7175190650957028824

namespace A042134

/-- `gcd(2, n)²*A041060(n)` -/
def P7175190650957028824.Spec : Prop :=
  ∀ n, P7175190650957028824.a n = A042134 n

end A042134

/-! ## A042134.P150299221458733774

`Δ[A007494(n)]*A041270(n)`
-/

namespace A042134.P150299221458733774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041270 n

end

end A042134.P150299221458733774

namespace A042134

/-- `Δ[A007494(n)]*A041270(n)` -/
def P150299221458733774.Spec : Prop :=
  ∀ n, P150299221458733774.a n = A042134 n

end A042134

/-! ## A042134.P6927120228592260054

`A000034(1+n)²*A041060(n)`
-/

namespace A042134.P6927120228592260054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (1 + n) ^ 2 * A041060 n

end

end A042134.P6927120228592260054

namespace A042134

/-- `A000034(1+n)²*A041060(n)` -/
def P6927120228592260054.Spec : Prop :=
  ∀ n, P6927120228592260054.a n = A042134 n

end A042134

/-! ## A042134.P12148740867324293025

`(2/A000034(n))²*A041060(n)`
-/

namespace A042134.P12148740867324293025
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 / (A000034 n : ℚ)) ^ 2 * (A041060 n : ℚ)

end

end A042134.P12148740867324293025

namespace A042134

/-- `(2/A000034(n))²*A041060(n)` -/
def P12148740867324293025.Spec : Prop :=
  ∀ n, P12148740867324293025.a n = (A042134 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12148740867324293025.correct : P12148740867324293025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042134] [A042134.P12148740867324293025.a, A042134.P847948777312786986.a] [A000034, A000034.P10773112074177680709.a, A041060, A041060.P17135726797736334604.a]

end A042134

/-! ## A042134.P10393855383099803716

`ratio[A000034(n)]*A086928(n+1)`
-/

namespace A042134.P10393855383099803716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A086928 (n + 1) : ℚ)

end

end A042134.P10393855383099803716

namespace A042134

/-- `ratio[A000034(n)]*A086928(n+1)` -/
def P10393855383099803716.Spec : Prop :=
  ∀ n, P10393855383099803716.a n = (A042134 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10393855383099803716.correct : P10393855383099803716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042134] [A042134.P10393855383099803716.f1, A042134.P10393855383099803716.a, A042134.P847948777312786986.a] [A000034, A000034.P10773112074177680709.a, A086928, A086928.P2240618517302853141.a]

end A042134

/-! ## A042134.P5887854257459304453

`A086928(n+1)/ratio[A000034(n+1)]`
-/

namespace A042134.P5887854257459304453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086928 (n + 1) : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A042134.P5887854257459304453

namespace A042134

/-- `A086928(n+1)/ratio[A000034(n+1)]` -/
def P5887854257459304453.Spec : Prop :=
  ∀ n, P5887854257459304453.a n = (A042134 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P5887854257459304453.correct : P5887854257459304453.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A042134] [A042134.P5887854257459304453.f1, A042134.P5887854257459304453.a, A042134.P847948777312786986.a] [A000034, A000034.P10773112074177680709.a, A086928, A086928.P2240618517302853141.a]

end A042134

/-! ## A042134.P12660022492456649303

`A106524(A106524(n))²*A041060(n)`
-/

namespace A042134.P12660022492456649303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106524 (A106524 n).toNat ^ 2 * A041060 n

end

end A042134.P12660022492456649303

namespace A042134

/-- `A106524(A106524(n))²*A041060(n)` -/
def P12660022492456649303.Spec : Prop :=
  ∀ n, P12660022492456649303.a n = A042134 n

end A042134

/-!
# A042135: Denominators of continued fraction convergents to sqrt(592).

The programs for A042135, the canonical program `A042135.P10074391598035256981` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042135 has offset 0).

The definition of A042135 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042135.P16114659312192671562

`ogf((1+3x-x^2)/(1-146x^2+x^4))`
-/

namespace A042135.P16114659312192671562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -1] [1, 0, -146, 0, 1] n

end

end A042135.P16114659312192671562

namespace A042135

/-- `ogf((1+3x-x^2)/(1-146x^2+x^4))` -/
def P16114659312192671562.Spec : Prop :=
  ∀ n, P16114659312192671562.a n = A042135 n

/-- Found by the tactic `generating_function`. -/
theorem P16114659312192671562.correct : P16114659312192671562.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A042135, Nat.add_sub_cancel, A042135.P16114659312192671562.a, A042135.P10074391598035256981.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A042135

/-! ## A042135.P10074391598035256981

`146*a(n-2)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=145, a(3)=438`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042135

/-- `146*a(n-2)-a(n-4)` -/
def P10074391598035256981.Spec : Prop :=
  ∀ n, P10074391598035256981.a n = A042135 n

theorem P10074391598035256981.correct : P10074391598035256981.Spec := by
  intro n
  simp only [A042135]

end A042135

/-! ## A042135.P16829694758188500809

`lcm(2, A041271(n))/2`
-/

namespace A042135.P16829694758188500809
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A041271 n) : ℚ) / 2

end

end A042135.P16829694758188500809

namespace A042135

/-- `lcm(2, A041271(n))/2` -/
def P16829694758188500809.Spec : Prop :=
  ∀ n, P16829694758188500809.a n = (A042135 n : ℚ)

end A042135

/-! ## A042135.P5155904259289242772

`A041271(n)/A000034(n)`
-/

namespace A042135.P5155904259289242772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041271 n : ℚ) / (A000034 n : ℚ)

end

end A042135.P5155904259289242772

namespace A042135

/-- `A041271(n)/A000034(n)` -/
def P5155904259289242772.Spec : Prop :=
  ∀ n, P5155904259289242772.a n = (A042135 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5155904259289242772.correct : P5155904259289242772.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042135] [A042135.P5155904259289242772.a, A042135.P10074391598035256981.a] [A000034, A000034.P10773112074177680709.a, A041271, A041271.P13733652415608658387.a]

end A042135

/-! ## A042135.P1425283962219557750

`A041061(n)/A000034(n)²`
-/

namespace A042135.P1425283962219557750
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041061 n : ℚ) / (A000034 n ^ 2 : ℚ)

end

end A042135.P1425283962219557750

namespace A042135

/-- `A041061(n)/A000034(n)²` -/
def P1425283962219557750.Spec : Prop :=
  ∀ n, P1425283962219557750.a n = (A042135 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1425283962219557750.correct : P1425283962219557750.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042135] [A042135.P1425283962219557750.a, A042135.P10074391598035256981.a] [A000034, A000034.P10773112074177680709.a, A041061, A041061.P6792001639751871967.a]

end A042135

/-! ## A042135.P8234568929068779250

`A041271(n)/(A000035(n)+1)`
-/

namespace A042135.P8234568929068779250
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041271 n : ℚ) / (A000035 n + 1 : ℚ)

end

end A042135.P8234568929068779250

namespace A042135

/-- `A041271(n)/(A000035(n)+1)` -/
def P8234568929068779250.Spec : Prop :=
  ∀ n, P8234568929068779250.a n = (A042135 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8234568929068779250.correct : P8234568929068779250.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042135] [A042135.P8234568929068779250.a, A042135.P10074391598035256981.a] [A000035, A000035.P2023072528413494694.a, A041271, A041271.P13733652415608658387.a]

end A042135

/-! ## A042135.P9084561342491773431

`A041271(n)/gcd(2, A016777(n))`
-/

namespace A042135.P9084561342491773431
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041271 n : ℚ) / (Int.gcd 2 (A016777 n) : ℚ)

end

end A042135.P9084561342491773431

namespace A042135

/-- `A041271(n)/gcd(2, A016777(n))` -/
def P9084561342491773431.Spec : Prop :=
  ∀ n, P9084561342491773431.a n = (A042135 n : ℚ)

end A042135

/-! ## A042135.P4469211528612531917

`A041061(n)/(A000035(n)+1)²`
-/

namespace A042135.P4469211528612531917
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041061 n : ℚ) / ((A000035 n + 1) ^ 2 : ℚ)

end

end A042135.P4469211528612531917

namespace A042135

/-- `A041061(n)/(A000035(n)+1)²` -/
def P4469211528612531917.Spec : Prop :=
  ∀ n, P4469211528612531917.a n = (A042135 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4469211528612531917.correct : P4469211528612531917.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042135] [A042135.P4469211528612531917.a, A042135.P10074391598035256981.a] [A000035, A000035.P2023072528413494694.a, A041061, A041061.P6792001639751871967.a]

end A042135

/-! ## A042135.P11844843551711188572

`A041271(n)/(Δ[A008619(n)]+1)`
-/

namespace A042135.P11844843551711188572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041271 n : ℚ) / (f1 (n + 1) - f1 n + 1 : ℚ)

end

end A042135.P11844843551711188572

namespace A042135

/-- `A041271(n)/(Δ[A008619(n)]+1)` -/
def P11844843551711188572.Spec : Prop :=
  ∀ n, P11844843551711188572.a n = (A042135 n : ℚ)

end A042135

/-! ## A042135.P2717479566784750898

`A041271(n)/gcd(2*n, A052410(n+1))`
-/

namespace A042135.P2717479566784750898
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041271 n : ℚ) / (Int.gcd (2 * n : ℤ) (A052410 (n + 1)) : ℚ)

end

end A042135.P2717479566784750898

namespace A042135

/-- `A041271(n)/gcd(2*n, A052410(n+1))` -/
def P2717479566784750898.Spec : Prop :=
  ∀ n, P2717479566784750898.a n = (A042135 n : ℚ)

end A042135

/-!
# A042139: Denominators of continued fraction convergents to sqrt(594).

The programs for A042139, there is no canonical definition to state claims against.
-/

/-! ## A042139.P18446094255897978947

`∑[A331742(A392192(n))]`
-/

namespace A042139.P18446094255897978947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331742 (A392192 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A042139.P18446094255897978947

/-!
# A042141: Denominators of continued fraction convergents to sqrt(595).

The programs for A042141, there is no canonical definition to state claims against.
-/

/-! ## A042141.P3923640951244625051

`A002260(A151323(n)+A002131(n+1))`
-/

namespace A042141.P3923640951244625051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A151323 n + A002131 (n + 1)).toNat

end

end A042141.P3923640951244625051

/-! ## A042141.P9655485167472398726

`A208233(A280084(n+1)+A105925(n))`
-/

namespace A042141.P9655485167472398726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208233 (A280084 (n + 1) + A105925 n).toNat

end

end A042141.P9655485167472398726

/-!
# A042145: Denominators of continued fraction convergents to sqrt(597).

The programs for A042145, there is no canonical definition to state claims against.
-/

/-! ## A042145.P9957660709463717524

`A284565(A016127(n)-1+n)`
-/

namespace A042145.P9957660709463717524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284565 (A016127 n - 1 + (n : ℤ)).toNat

end

end A042145.P9957660709463717524

/-!
# A042147: Denominators of continued fraction convergents to sqrt(598).

The programs for A042147, there is no canonical definition to state claims against.
-/

/-! ## A042147.P931291569955915578

`a(n-2)+a(n-1)*A040573(n)` with `a(0)=1, a(1)=2`
-/

namespace A042147.P931291569955915578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + a (n - 1) * A040573 n

end

end A042147.P931291569955915578

/-!
# A042150: Numerators of continued fraction convergents to sqrt(600).

The programs for A042150, the canonical program `A042150.P9356178181473127449` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042150 has offset 0).

The definition of A042150 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042150.P9356178181473127449

`ogf((24+49x+24x^2-x^3)/(1-98x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042150

/-- `ogf((24+49x+24x^2-x^3)/(1-98x^2+x^4))` -/
def P9356178181473127449.Spec : Prop :=
  ∀ n, P9356178181473127449.a n = A042150 n

theorem P9356178181473127449.correct : P9356178181473127449.Spec := by
  intro n
  simp only [A042150]

end A042150

/-! ## A042150.P826079135118870524

`gcd(2, n)*A041274(n)`
-/

namespace A042150.P826079135118870524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A041274 n

end

end A042150.P826079135118870524

namespace A042150

/-- `gcd(2, n)*A041274(n)` -/
def P826079135118870524.Spec : Prop :=
  ∀ n, P826079135118870524.a n = A042150 n

end A042150

/-! ## A042150.P9337642927961833811

`A000034(1+n)*A041274(n)`
-/

namespace A042150.P9337642927961833811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (1 + n) * A041274 n

end

end A042150.P9337642927961833811

namespace A042150

/-- `A000034(1+n)*A041274(n)` -/
def P9337642927961833811.Spec : Prop :=
  ∀ n, P9337642927961833811.a n = A042150 n

end A042150

/-! ## A042150.P236641488231084499

`2/A000034(n)*A041274(n)`
-/

namespace A042150.P236641488231084499
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A000034 n : ℚ) * (A041274 n : ℚ)

end

end A042150.P236641488231084499

namespace A042150

/-- `2/A000034(n)*A041274(n)` -/
def P236641488231084499.Spec : Prop :=
  ∀ n, P236641488231084499.a n = (A042150 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P236641488231084499.correct : P236641488231084499.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042150] [A042150.P236641488231084499.a, A042150.P9356178181473127449.a] [A000034, A000034.P10773112074177680709.a, A041274, A041274.P3447649029243336935.a]

end A042150

/-! ## A042150.P7204990416821473397

`A010144(A016789(n))*A041274(n)`
-/

namespace A042150.P7204990416821473397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010144 (A016789 n).toNat * A041274 n

end

end A042150.P7204990416821473397

namespace A042150

/-- `A010144(A016789(n))*A041274(n)` -/
def P7204990416821473397.Spec : Prop :=
  ∀ n, P7204990416821473397.a n = A042150 n

end A042150

/-! ## A042150.P5441009480608337625

`A041275(n+1)/A042151(n+1)*A041274(n)`
-/

namespace A042150.P5441009480608337625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041275 (n + 1) : ℚ) / (A042151 (n + 1) : ℚ) * (A041274 n : ℚ)

end

end A042150.P5441009480608337625

namespace A042150

/-- `A041275(n+1)/A042151(n+1)*A041274(n)` -/
def P5441009480608337625.Spec : Prop :=
  ∀ n, P5441009480608337625.a n = (A042150 n : ℚ)

end A042150

/-!
# A042151: Denominators of continued fraction convergents to sqrt(600).

The programs for A042151, the canonical program `A042151.P8442895041224723279` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042151 has offset 0).

The definition of A042151 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042151.P13036973589869585649

`ogf((1+2x-x^2)/(1-98x^2+x^4))`
-/

namespace A042151.P13036973589869585649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -1] [1, 0, -98, 0, 1] n

end

end A042151.P13036973589869585649

namespace A042151

/-- `ogf((1+2x-x^2)/(1-98x^2+x^4))` -/
def P13036973589869585649.Spec : Prop :=
  ∀ n, P13036973589869585649.a n = A042151 n

/-- Found by the tactic `generating_function`. -/
theorem P13036973589869585649.correct : P13036973589869585649.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A042151, Nat.add_sub_cancel, A042151.P13036973589869585649.a, A042151.P8442895041224723279.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A042151

/-! ## A042151.P8442895041224723279

`98*a(n-2)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=97, a(3)=196`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042151

/-- `98*a(n-2)-a(n-4)` -/
def P8442895041224723279.Spec : Prop :=
  ∀ n, P8442895041224723279.a n = A042151 n

theorem P8442895041224723279.correct : P8442895041224723279.Spec := by
  intro n
  simp only [A042151]

end A042151

/-! ## A042151.P2137300973245275744

`lcm(2, A041275(n))/2`
-/

namespace A042151.P2137300973245275744
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A041275 n) : ℚ) / 2

end

end A042151.P2137300973245275744

namespace A042151

/-- `lcm(2, A041275(n))/2` -/
def P2137300973245275744.Spec : Prop :=
  ∀ n, P2137300973245275744.a n = (A042151 n : ℚ)

end A042151

/-! ## A042151.P12809821330607087078

`A041275(n)/A000034(n)`
-/

namespace A042151.P12809821330607087078
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041275 n : ℚ) / (A000034 n : ℚ)

end

end A042151.P12809821330607087078

namespace A042151

/-- `A041275(n)/A000034(n)` -/
def P12809821330607087078.Spec : Prop :=
  ∀ n, P12809821330607087078.a n = (A042151 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12809821330607087078.correct : P12809821330607087078.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042151] [A042151.P12809821330607087078.a, A042151.P8442895041224723279.a] [A000034, A000034.P10773112074177680709.a, A041275, A041275.P8845619507041156250.a]

end A042151

/-! ## A042151.P58459202250944497

`A041275(n)/Δ[A032766(n)]`
-/

namespace A042151.P58459202250944497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041275 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A042151.P58459202250944497

namespace A042151

/-- `A041275(n)/Δ[A032766(n)]` -/
def P58459202250944497.Spec : Prop :=
  ∀ n, P58459202250944497.a n = (A042151 n : ℚ)

end A042151

/-! ## A042151.P1475579622920968998

`A041275(n)/Δ[A007494(n+1)]`
-/

namespace A042151.P1475579622920968998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041275 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A042151.P1475579622920968998

namespace A042151

/-- `A041275(n)/Δ[A007494(n+1)]` -/
def P1475579622920968998.Spec : Prop :=
  ∀ n, P1475579622920968998.a n = (A042151 n : ℚ)

end A042151

/-! ## A042151.P7839696071037572017

`Δ[A007494(n)/2]*A041275(n)`
-/

namespace A042151.P7839696071037572017
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007494 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (A041275 n : ℚ)

end

end A042151.P7839696071037572017

namespace A042151

/-- `Δ[A007494(n)/2]*A041275(n)` -/
def P7839696071037572017.Spec : Prop :=
  ∀ n, P7839696071037572017.a n = (A042151 n : ℚ)

end A042151

/-! ## A042151.P15304473362621706198

`A041275(n)/A130321(Δ[A007494(n)])`
-/

namespace A042151.P15304473362621706198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041275 n : ℚ) / (A130321 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A042151.P15304473362621706198

namespace A042151

/-- `A041275(n)/A130321(Δ[A007494(n)])` -/
def P15304473362621706198.Spec : Prop :=
  ∀ n, P15304473362621706198.a n = (A042151 n : ℚ)

end A042151

/-! ## A042151.P13731551851200467166

`A041275(n)/A001511(n²+1)`
-/

namespace A042151.P13731551851200467166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041275 n : ℚ) / (A001511 (n ^ 2 + 1) : ℚ)

end

end A042151.P13731551851200467166

namespace A042151

/-- `A041275(n)/A001511(n²+1)` -/
def P13731551851200467166.Spec : Prop :=
  ∀ n, P13731551851200467166.a n = (A042151 n : ℚ)

end A042151

/-! ## A042151.P6363685330994489430

`gcd(∑[A302330(n)], A041275(n))`
-/

namespace A042151.P6363685330994489430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302330 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∑ j ∈ Finset.range (n + 1), f1 j) (A041275 n)

end

end A042151.P6363685330994489430

namespace A042151

/-- `gcd(∑[A302330(n)], A041275(n))` -/
def P6363685330994489430.Spec : Prop :=
  ∀ n, (P6363685330994489430.a n : ℤ) = A042151 n

end A042151

/-!
# A042153: Denominators of continued fraction convergents to sqrt(601).

The programs for A042153, there is no canonical definition to state claims against.
-/

/-! ## A042153.P15601539980263046971

`A071507(∑[A055405(n)])+A000195(n+1)`
-/

namespace A042153.P15601539980263046971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055405 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071507 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + A000195 (n + 1)

end

end A042153.P15601539980263046971

/-!
# A042157: Denominators of continued fraction convergents to sqrt(603).

The programs for A042157, there is no canonical definition to state claims against.
-/

/-! ## A042157.P4563919385404168935

`A005843(A041453(n))-A041073(n)`
-/

namespace A042157.P4563919385404168935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A041453 n).toNat - A041073 n

end

end A042157.P4563919385404168935

/-!
# A042162: Numerators of continued fraction convergents to sqrt(606).

The programs for A042162, there is no canonical definition to state claims against.
-/

/-! ## A042162.P3673787849575019749

`A022394(∑[A033301(n)!])`
-/

namespace A042162.P3673787849575019749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A033301 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022394 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A042162.P3673787849575019749

/-!
# A042163: Denominators of continued fraction convergents to sqrt(606).

The programs for A042163, there is no canonical definition to state claims against.
-/

/-! ## A042163.P4685707713048939759

`a(n-2)+a(n-1)*A005136(a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A042163.P4685707713048939759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + a (n - 1) * A005136 (a (n - 2)).toNat

end

end A042163.P4685707713048939759

/-! ## A042163.P2026900338690207211

`A143694(A137402(n))`
-/

namespace A042163.P2026900338690207211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143694 (A137402 n).toNat

end

end A042163.P2026900338690207211

/-! ## A042163.P1472625247953371478

`A271315(A025737(n+1))`
-/

namespace A042163.P1472625247953371478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271315 (A025737 (n + 1)).toNat

end

end A042163.P1472625247953371478

/-!
# A042171: Denominators of continued fraction convergents to sqrt(610).

The programs for A042171, there is no canonical definition to state claims against.
-/

/-! ## A042171.P5290941907817249527

`A209007(∑[9*n]+1)+24*C(n, 4)`
-/

namespace A042171.P5290941907817249527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209007 (∑ j ∈ Finset.range (n + 1), f1 j + 1) + (24 * Nat.choose n 4 : ℤ)

end

end A042171.P5290941907817249527

/-!
# A042173: Denominators of continued fraction convergents to sqrt(611).

The programs for A042173, there is no canonical definition to state claims against.
-/

/-! ## A042173.P9472196559117353079

`A093873(abs(2-A099970(n)))`
-/

namespace A042173.P9472196559117353079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093873 |2 - A099970 n|.toNat

end

end A042173.P9472196559117353079

/-!
# A042174: Numerators of continued fraction convergents to sqrt(612).

The programs for A042174, there is no canonical definition to state claims against.
-/

/-! ## A042174.P1374548199158259197

`gcd(2, n)*A041280(n)`
-/

namespace A042174.P1374548199158259197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A041280 n

end

end A042174.P1374548199158259197

/-! ## A042174.P6283282882297362154

`(A059841(n)+1)*A041280(n)`
-/

namespace A042174.P6283282882297362154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A059841 n + 1) * A041280 n

end

end A042174.P6283282882297362154

/-! ## A042174.P3155974220531066006

`A041280(n)*A134451(n+2)`
-/

namespace A042174.P3155974220531066006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041280 n * A134451 (n + 2)

end

end A042174.P3155974220531066006

/-! ## A042174.P10613482366642610720

`(2-A000035(n))*A041280(n)`
-/

namespace A042174.P10613482366642610720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000035 n) * A041280 n

end

end A042174.P10613482366642610720

/-! ## A042174.P11084555835951226873

`A014963(A090088(n+1))*A041280(n)`
-/

namespace A042174.P11084555835951226873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A090088 (n + 1)).toNat * A041280 n

end

end A042174.P11084555835951226873

/-! ## A042174.P17290706474319028817

`A041280(n)*A155997(A000217(n))`
-/

namespace A042174.P17290706474319028817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041280 n * A155997 (A000217 n).toNat

end

end A042174.P17290706474319028817

/-!
# A042175: Denominators of continued fraction convergents to sqrt(612).

The programs for A042175, there is no canonical definition to state claims against.
-/

/-! ## A042175.P11758981464579539234

`lcm(2, A041281(n))/2`
-/

namespace A042175.P11758981464579539234
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A041281 n) : ℚ) / 2

end

end A042175.P11758981464579539234

/-! ## A042175.P6866963273363574959

`A041281(n)/A000034(n)`
-/

namespace A042175.P6866963273363574959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041281 n : ℚ) / (A000034 n : ℚ)

end

end A042175.P6866963273363574959

/-! ## A042175.P8280317191453642944

`A041281(n)/Δ[A032766(n)]`
-/

namespace A042175.P8280317191453642944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041281 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A042175.P8280317191453642944

/-! ## A042175.P172137499102709607

`A041281(n)/A014709(2*n)`
-/

namespace A042175.P172137499102709607
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041281 n : ℚ) / (A014709 (2 * n) : ℚ)

end

end A042175.P172137499102709607

/-! ## A042175.P3555626561061257404

`A041281(n)/(2-∑[A033999(n)])`
-/

namespace A042175.P3555626561061257404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041281 n : ℚ) / ((2 - ∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A042175.P3555626561061257404

/-! ## A042175.P12978190215771769027

`A041281(n)/(2-Δ[A110654(n)])`
-/

namespace A042175.P12978190215771769027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041281 n : ℚ) / (2 - (f1 (n + 1) - f1 n) : ℚ)

end

end A042175.P12978190215771769027

/-! ## A042175.P15937255406255327674

`A041281(n)/A006519(n²+1)`
-/

namespace A042175.P15937255406255327674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041281 n : ℚ) / (A006519 (n ^ 2 + 1) : ℚ)

end

end A042175.P15937255406255327674

/-!
# A042177: Denominators of continued fraction convergents to sqrt(613).

The programs for A042177, there is no canonical definition to state claims against.
-/

/-! ## A042177.P966683792936546342

`A248044(xor(6, A248028(n)))`
-/

namespace A042177.P966683792936546342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248044 (Int.xor 6 (A248028 n)).toNat

end

end A042177.P966683792936546342

/-!
# A042180: Numerators of continued fraction convergents to sqrt(615).

The programs for A042180, the canonical program `A042180.P8407029292545271439` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042180 has offset 0).

The definition of A042180 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042180.P8407029292545271439

`ogf((24+25x+99x^2+124x^3+99x^4-25x^5+24x^6-x^7)/(1-248x^4+x^8))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042180

/-- `ogf((24+25x+99x^2+124x^3+99x^4-25x^5+24x^6-x^7)/(1-248x^4+x^8))` -/
def P8407029292545271439.Spec : Prop :=
  ∀ n, P8407029292545271439.a n = A042180 n

theorem P8407029292545271439.correct : P8407029292545271439.Spec := by
  intro n
  simp only [A042180]

end A042180

/-!
# A042181: Denominators of continued fraction convergents to sqrt(615).

The programs for A042181, the canonical program `A042181.P6888673851440906051` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042181 has offset 0).

The definition of A042181 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042181.P6888673851440906051

`ogf((1+x+4x^2+5x^3-4x^4+x^5-x^6)/(1-248x^4+x^8))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042181

/-- `ogf((1+x+4x^2+5x^3-4x^4+x^5-x^6)/(1-248x^4+x^8))` -/
def P6888673851440906051.Spec : Prop :=
  ∀ n, P6888673851440906051.a n = A042181 n

theorem P6888673851440906051.correct : P6888673851440906051.Spec := by
  intro n
  simp only [A042181]

end A042181

/-! ## A042181.P15025054356985209981

`A004277(A041409(n))-A041037(n)`
-/

namespace A042181.P15025054356985209981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A041409 n).toNat - A041037 n

end

end A042181.P15025054356985209981

namespace A042181

/-- `A004277(A041409(n))-A041037(n)` -/
def P15025054356985209981.Spec : Prop :=
  ∀ n, P15025054356985209981.a n = A042181 n

end A042181

/-!
# A042189: Denominators of continued fraction convergents to sqrt(619).

The programs for A042189, there is no canonical definition to state claims against.
-/

/-! ## A042189.P2085800574342077979

`A245489(n)+A065717(A274073(n))`
-/

namespace A042189.P2085800574342077979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245489 n + A065717 (A274073 n).toNat

end

end A042189.P2085800574342077979

/-!
# A042190: Numerators of continued fraction convergents to sqrt(620).

The programs for A042190, the canonical program `A042190.P8992155008555515520` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042190 has offset 0).

The definition of A042190 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042190.P8992155008555515520

`ogf((24+25x+224x^2+249x^3+224x^4-25x^5+24x^6-x^7)/(1-498x^4+x^8))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042190

/-- `ogf((24+25x+224x^2+249x^3+224x^4-25x^5+24x^6-x^7)/(1-498x^4+x^8))` -/
def P8992155008555515520.Spec : Prop :=
  ∀ n, P8992155008555515520.a n = A042190 n

theorem P8992155008555515520.correct : P8992155008555515520.Spec := by
  intro n
  simp only [A042190]

end A042190

/-! ## A042190.P2042237523197906917

`gcd(2, n)*A041284(n)`
-/

namespace A042190.P2042237523197906917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A041284 n

end

end A042190.P2042237523197906917

namespace A042190

/-- `gcd(2, n)*A041284(n)` -/
def P2042237523197906917.Spec : Prop :=
  ∀ n, P2042237523197906917.a n = A042190 n

end A042190

/-! ## A042190.P15913292031157558951

`A000034(n+1)*A041284(n)`
-/

namespace A042190.P15913292031157558951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (n + 1) * A041284 n

end

end A042190.P15913292031157558951

namespace A042190

/-- `A000034(n+1)*A041284(n)` -/
def P15913292031157558951.Spec : Prop :=
  ∀ n, P15913292031157558951.a n = A042190 n

end A042190

/-! ## A042190.P7630025097302971094

`A041284(n)*A134451(n+2)`
-/

namespace A042190.P7630025097302971094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041284 n * A134451 (n + 2)

end

end A042190.P7630025097302971094

namespace A042190

/-- `A041284(n)*A134451(n+2)` -/
def P7630025097302971094.Spec : Prop :=
  ∀ n, P7630025097302971094.a n = A042190 n

end A042190

/-! ## A042190.P12208407779370614870

`A014710(2*n)*A041284(n)`
-/

namespace A042190.P12208407779370614870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014710 (2 * n) * A041284 n

end

end A042190.P12208407779370614870

namespace A042190

/-- `A014710(2*n)*A041284(n)` -/
def P12208407779370614870.Spec : Prop :=
  ∀ n, P12208407779370614870.a n = A042190 n

end A042190

/-! ## A042190.P6112052418684017900

`2/A000034(n)*A041284(n)`
-/

namespace A042190.P6112052418684017900
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A000034 n : ℚ) * (A041284 n : ℚ)

end

end A042190.P6112052418684017900

namespace A042190

/-- `2/A000034(n)*A041284(n)` -/
def P6112052418684017900.Spec : Prop :=
  ∀ n, P6112052418684017900.a n = (A042190 n : ℚ)

end A042190

/-! ## A042190.P15728950872571979900

`A010144(A016789(n))*A041284(n)`
-/

namespace A042190.P15728950872571979900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010144 (A016789 n).toNat * A041284 n

end

end A042190.P15728950872571979900

namespace A042190

/-- `A010144(A016789(n))*A041284(n)` -/
def P15728950872571979900.Spec : Prop :=
  ∀ n, P15728950872571979900.a n = A042190 n

end A042190

/-!
# A042191: Denominators of continued fraction convergents to sqrt(620).

The programs for A042191, the canonical program `A042191.P2427570105569801271` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042191 has offset 0).

The definition of A042191 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042191.P2427570105569801271

`ogf((1+x+9x^2+10x^3-9x^4+x^5-x^6)/(1-498x^4+x^8))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042191

/-- `ogf((1+x+9x^2+10x^3-9x^4+x^5-x^6)/(1-498x^4+x^8))` -/
def P2427570105569801271.Spec : Prop :=
  ∀ n, P2427570105569801271.a n = A042191 n

theorem P2427570105569801271.correct : P2427570105569801271.Spec := by
  intro n
  simp only [A042191]

end A042191

/-! ## A042191.P7838487830506815764

`A041285(n)/A000034(n)`
-/

namespace A042191.P7838487830506815764
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041285 n : ℚ) / (A000034 n : ℚ)

end

end A042191.P7838487830506815764

namespace A042191

/-- `A041285(n)/A000034(n)` -/
def P7838487830506815764.Spec : Prop :=
  ∀ n, P7838487830506815764.a n = (A042191 n : ℚ)

end A042191

/-! ## A042191.P9457966201895007081

`A041285(n)/A134451(n+1)`
-/

namespace A042191.P9457966201895007081
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041285 n : ℚ) / (A134451 (n + 1) : ℚ)

end

end A042191.P9457966201895007081

namespace A042191

/-- `A041285(n)/A134451(n+1)` -/
def P9457966201895007081.Spec : Prop :=
  ∀ n, P9457966201895007081.a n = (A042191 n : ℚ)

end A042191

/-! ## A042191.P4508359397014763364

`A041285(n)/Δ[A001651(n+1)]`
-/

namespace A042191.P4508359397014763364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041285 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A042191.P4508359397014763364

namespace A042191

/-- `A041285(n)/Δ[A001651(n+1)]` -/
def P4508359397014763364.Spec : Prop :=
  ∀ n, P4508359397014763364.a n = (A042191 n : ℚ)

end A042191

/-! ## A042191.P16430411767625474027

`A041285(n)/A014710(2*(n+1))`
-/

namespace A042191.P16430411767625474027
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041285 n : ℚ) / (A014710 (2 * (n + 1)) : ℚ)

end

end A042191.P16430411767625474027

namespace A042191

/-- `A041285(n)/A014710(2*(n+1))` -/
def P16430411767625474027.Spec : Prop :=
  ∀ n, P16430411767625474027.a n = (A042191 n : ℚ)

end A042191

/-! ## A042191.P15402175306674426668

`A041285(n)/A020639(A006519(n+1))`
-/

namespace A042191.P15402175306674426668
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041285 n : ℚ) / (A020639 (A006519 (n + 1)).toNat : ℚ)

end

end A042191.P15402175306674426668

namespace A042191

/-- `A041285(n)/A020639(A006519(n+1))` -/
def P15402175306674426668.Spec : Prop :=
  ∀ n, P15402175306674426668.a n = (A042191 n : ℚ)

end A042191

/-! ## A042191.P8942113728213537503

`A041285(n)/A020639(A333403(n+1))`
-/

namespace A042191.P8942113728213537503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041285 n : ℚ) / (A020639 (A333403 (n + 1)).toNat : ℚ)

end

end A042191.P8942113728213537503

namespace A042191

/-- `A041285(n)/A020639(A333403(n+1))` -/
def P8942113728213537503.Spec : Prop :=
  ∀ n, P8942113728213537503.a n = (A042191 n : ℚ)

end A042191

/-! ## A042191.P1336682268841523489

`A041285(n)/A263845(n²)`
-/

namespace A042191.P1336682268841523489
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041285 n : ℚ) / (A263845 (n ^ 2) : ℚ)

end

end A042191.P1336682268841523489

namespace A042191

/-- `A041285(n)/A263845(n²)` -/
def P1336682268841523489.Spec : Prop :=
  ∀ n, P1336682268841523489.a n = (A042191 n : ℚ)

end A042191

/-! ## A042191.P12806321391663086501

`A041285(n)/A006519(n²+1)`
-/

namespace A042191.P12806321391663086501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041285 n : ℚ) / (A006519 (n ^ 2 + 1) : ℚ)

end

end A042191.P12806321391663086501

namespace A042191

/-- `A041285(n)/A006519(n²+1)` -/
def P12806321391663086501.Spec : Prop :=
  ∀ n, P12806321391663086501.a n = (A042191 n : ℚ)

end A042191

/-!
# A042197: Denominators of continued fraction convergents to sqrt(623).

The programs for A042197, there is no canonical definition to state claims against.
-/

/-! ## A042197.P10909230566432006408

`A140106(A042199(n))+1`
-/

namespace A042197.P10909230566432006408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (A042199 n).toNat + 1

end

end A042197.P10909230566432006408

/-!
# A042198: Numerators of continued fraction convergents to sqrt(624).

The programs for A042198, the canonical program `A042198.P13208235600074893081` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042198 has offset 0).

The definition of A042198 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042198.P13208235600074893081

`ogf((24+25x+24x^2-x^3)/(1-50x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042198

/-- `ogf((24+25x+24x^2-x^3)/(1-50x^2+x^4))` -/
def P13208235600074893081.Spec : Prop :=
  ∀ n, P13208235600074893081.a n = A042198 n

theorem P13208235600074893081.correct : P13208235600074893081.Spec := by
  intro n
  simp only [A042198]

end A042198

/-! ## A042198.P8173798669793572454

`gcd(2, n)*A041286(n)`
-/

namespace A042198.P8173798669793572454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A041286 n

end

end A042198.P8173798669793572454

namespace A042198

/-- `gcd(2, n)*A041286(n)` -/
def P8173798669793572454.Spec : Prop :=
  ∀ n, P8173798669793572454.a n = A042198 n

end A042198

/-! ## A042198.P463228597097420229

`Δ[A007494(n)]*A041286(n)`
-/

namespace A042198.P463228597097420229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041286 n

end

end A042198.P463228597097420229

namespace A042198

/-- `Δ[A007494(n)]*A041286(n)` -/
def P463228597097420229.Spec : Prop :=
  ∀ n, P463228597097420229.a n = A042198 n

end A042198

/-! ## A042198.P14706923413613865437

`A000034(n+1)*A041286(n)`
-/

namespace A042198.P14706923413613865437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (n + 1) * A041286 n

end

end A042198.P14706923413613865437

namespace A042198

/-- `A000034(n+1)*A041286(n)` -/
def P14706923413613865437.Spec : Prop :=
  ∀ n, P14706923413613865437.a n = A042198 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14706923413613865437.correct : P14706923413613865437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042198] [A042198.P14706923413613865437.a, A042198.P13208235600074893081.a] [A000034, A000034.P10773112074177680709.a, A041286, A041286.P11594212536033238534.a]

end A042198

/-! ## A042198.P4786025449595653997

`A041286(n)*A134451(n+2)`
-/

namespace A042198.P4786025449595653997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041286 n * A134451 (n + 2)

end

end A042198.P4786025449595653997

namespace A042198

/-- `A041286(n)*A134451(n+2)` -/
def P4786025449595653997.Spec : Prop :=
  ∀ n, P4786025449595653997.a n = A042198 n

end A042198

/-! ## A042198.P6563639956263911014

`A014710(2*n)*A041286(n)`
-/

namespace A042198.P6563639956263911014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014710 (2 * n) * A041286 n

end

end A042198.P6563639956263911014

namespace A042198

/-- `A014710(2*n)*A041286(n)` -/
def P6563639956263911014.Spec : Prop :=
  ∀ n, P6563639956263911014.a n = A042198 n

end A042198

/-! ## A042198.P720075807934476172

`2/A000034(n)*A041286(n)`
-/

namespace A042198.P720075807934476172
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A000034 n : ℚ) * (A041286 n : ℚ)

end

end A042198.P720075807934476172

namespace A042198

/-- `2/A000034(n)*A041286(n)` -/
def P720075807934476172.Spec : Prop :=
  ∀ n, P720075807934476172.a n = (A042198 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P720075807934476172.correct : P720075807934476172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042198] [A042198.P720075807934476172.a, A042198.P13208235600074893081.a] [A000034, A000034.P10773112074177680709.a, A041286, A041286.P11594212536033238534.a]

end A042198

/-! ## A042198.P11940012517647281036

`Δ[A007494(n)]²*A041064(n)`
-/

namespace A042198.P11940012517647281036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 * A041064 n

end

end A042198.P11940012517647281036

namespace A042198

/-- `Δ[A007494(n)]²*A041064(n)` -/
def P11940012517647281036.Spec : Prop :=
  ∀ n, P11940012517647281036.a n = A042198 n

end A042198

/-! ## A042198.P10119236229768295400

`A000034(n+1)²*A041064(n)`
-/

namespace A042198.P10119236229768295400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (n + 1) ^ 2 * A041064 n

end

end A042198.P10119236229768295400

namespace A042198

/-- `A000034(n+1)²*A041064(n)` -/
def P10119236229768295400.Spec : Prop :=
  ∀ n, P10119236229768295400.a n = A042198 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10119236229768295400.correct : P10119236229768295400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042198] [A042198.P10119236229768295400.a, A042198.P13208235600074893081.a] [A000034, A000034.P10773112074177680709.a, A041064, A041064.P3467043553190381731.a]

end A042198

/-! ## A042198.P10070249020201506408

`(2/A000034(n))²*A041064(n)`
-/

namespace A042198.P10070249020201506408
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 / (A000034 n : ℚ)) ^ 2 * (A041064 n : ℚ)

end

end A042198.P10070249020201506408

namespace A042198

/-- `(2/A000034(n))²*A041064(n)` -/
def P10070249020201506408.Spec : Prop :=
  ∀ n, P10070249020201506408.a n = (A042198 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10070249020201506408.correct : P10070249020201506408.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042198] [A042198.P10070249020201506408.a, A042198.P13208235600074893081.a] [A000034, A000034.P10773112074177680709.a, A041064, A041064.P3467043553190381731.a]

end A042198

/-!
# A042199: Denominators of continued fraction convergents to sqrt(624).

The programs for A042199, the canonical program `A042199.P2237831472876385082` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042199 has offset 0).

The definition of A042199 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042199.P2237831472876385082

`ogf((1+x-x^2)/(1-50x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042199

/-- `ogf((1+x-x^2)/(1-50x^2+x^4))` -/
def P2237831472876385082.Spec : Prop :=
  ∀ n, P2237831472876385082.a n = A042199 n

theorem P2237831472876385082.correct : P2237831472876385082.Spec := by
  intro n
  simp only [A042199]

end A042199

/-! ## A042199.P9696894213873405834

`A041287(n)/A000034(n)`
-/

namespace A042199.P9696894213873405834
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041287 n : ℚ) / (A000034 n : ℚ)

end

end A042199.P9696894213873405834

namespace A042199

/-- `A041287(n)/A000034(n)` -/
def P9696894213873405834.Spec : Prop :=
  ∀ n, P9696894213873405834.a n = (A042199 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9696894213873405834.correct : P9696894213873405834.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042199] [A042199.P9696894213873405834.a, A042199.P2237831472876385082.a] [A000034, A000034.P10773112074177680709.a, A041287, A041287.P748369230420467140.a]

end A042199

/-! ## A042199.P15919282381530742456

`A041065(n)/A000034(n)²`
-/

namespace A042199.P15919282381530742456
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041065 n : ℚ) / (A000034 n ^ 2 : ℚ)

end

end A042199.P15919282381530742456

namespace A042199

/-- `A041065(n)/A000034(n)²` -/
def P15919282381530742456.Spec : Prop :=
  ∀ n, P15919282381530742456.a n = (A042199 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15919282381530742456.correct : P15919282381530742456.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042199] [A042199.P15919282381530742456.a, A042199.P2237831472876385082.a] [A000034, A000034.P10773112074177680709.a, A041065, A041065.P13304649898035522845.a]

end A042199

/-! ## A042199.P1811405148024245868

`A041287(n)/(A000035(n)+1)`
-/

namespace A042199.P1811405148024245868
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041287 n : ℚ) / (A000035 n + 1 : ℚ)

end

end A042199.P1811405148024245868

namespace A042199

/-- `A041287(n)/(A000035(n)+1)` -/
def P1811405148024245868.Spec : Prop :=
  ∀ n, P1811405148024245868.a n = (A042199 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1811405148024245868.correct : P1811405148024245868.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042199] [A042199.P1811405148024245868.a, A042199.P2237831472876385082.a] [A000035, A000035.P2023072528413494694.a, A041287, A041287.P748369230420467140.a]

end A042199

/-! ## A042199.P4967177042994094480

`A041287(n)/A134451(n+1)`
-/

namespace A042199.P4967177042994094480
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041287 n : ℚ) / (A134451 (n + 1) : ℚ)

end

end A042199.P4967177042994094480

namespace A042199

/-- `A041287(n)/A134451(n+1)` -/
def P4967177042994094480.Spec : Prop :=
  ∀ n, P4967177042994094480.a n = (A042199 n : ℚ)

end A042199

/-! ## A042199.P18172137294151392643

`A041065(n)/(A000035(n)+1)²`
-/

namespace A042199.P18172137294151392643
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041065 n : ℚ) / ((A000035 n + 1) ^ 2 : ℚ)

end

end A042199.P18172137294151392643

namespace A042199

/-- `A041065(n)/(A000035(n)+1)²` -/
def P18172137294151392643.Spec : Prop :=
  ∀ n, P18172137294151392643.a n = (A042199 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P18172137294151392643.correct : P18172137294151392643.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042199] [A042199.P18172137294151392643.a, A042199.P2237831472876385082.a] [A000035, A000035.P2023072528413494694.a, A041065, A041065.P13304649898035522845.a]

end A042199

/-! ## A042199.P11935678007526612698

`A041287(n)/A318454(n²+1)`
-/

namespace A042199.P11935678007526612698
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041287 n : ℚ) / (A318454 (n ^ 2 + 1) : ℚ)

end

end A042199.P11935678007526612698

namespace A042199

/-- `A041287(n)/A318454(n²+1)` -/
def P11935678007526612698.Spec : Prop :=
  ∀ n, P11935678007526612698.a n = (A042199 n : ℚ)

end A042199

/-! ## A042199.P15454352391025764352

`A041287(n)/A014710(2*(n+1))`
-/

namespace A042199.P15454352391025764352
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041287 n : ℚ) / (A014710 (2 * (n + 1)) : ℚ)

end

end A042199.P15454352391025764352

namespace A042199

/-- `A041287(n)/A014710(2*(n+1))` -/
def P15454352391025764352.Spec : Prop :=
  ∀ n, P15454352391025764352.a n = (A042199 n : ℚ)

end A042199

/-! ## A042199.P16514731089764970803

`A041287(n)/A034444(A006519(n+1))`
-/

namespace A042199.P16514731089764970803
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041287 n : ℚ) / (A034444 (A006519 (n + 1)).toNat : ℚ)

end

end A042199.P16514731089764970803

namespace A042199

/-- `A041287(n)/A034444(A006519(n+1))` -/
def P16514731089764970803.Spec : Prop :=
  ∀ n, P16514731089764970803.a n = (A042199 n : ℚ)

end A042199

/-! ## A042199.P2225737586565916149

`A041287(n)/A034444(A318454(n+1))`
-/

namespace A042199.P2225737586565916149
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041287 n : ℚ) / (A034444 (A318454 (n + 1)).toNat : ℚ)

end

end A042199.P2225737586565916149

namespace A042199

/-- `A041287(n)/A034444(A318454(n+1))` -/
def P2225737586565916149.Spec : Prop :=
  ∀ n, P2225737586565916149.a n = (A042199 n : ℚ)

end A042199

/-! ## A042199.P4704510309495218017

`A041065(n)/A014963(A006519(n+1))²`
-/

namespace A042199.P4704510309495218017
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041065 n : ℚ) / (A014963 (A006519 (n + 1)).toNat ^ 2 : ℚ)

end

end A042199.P4704510309495218017

namespace A042199

/-- `A041065(n)/A014963(A006519(n+1))²` -/
def P4704510309495218017.Spec : Prop :=
  ∀ n, P4704510309495218017.a n = (A042199 n : ℚ)

end A042199

/-! ## A042199.P12180480890202909247

`A041287(n)/A006519(n²+1)`
-/

namespace A042199.P12180480890202909247
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041287 n : ℚ) / (A006519 (n ^ 2 + 1) : ℚ)

end

end A042199.P12180480890202909247

namespace A042199

/-- `A041287(n)/A006519(n²+1)` -/
def P12180480890202909247.Spec : Prop :=
  ∀ n, P12180480890202909247.a n = (A042199 n : ℚ)

end A042199

/-! ## A042199.P12836615971894515294

`A041065(n)/A006519(n²+3)`
-/

namespace A042199.P12836615971894515294
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041065 n : ℚ) / (A006519 (n ^ 2 + 3) : ℚ)

end

end A042199.P12836615971894515294

namespace A042199

/-- `A041065(n)/A006519(n²+3)` -/
def P12836615971894515294.Spec : Prop :=
  ∀ n, P12836615971894515294.a n = (A042199 n : ℚ)

end A042199

