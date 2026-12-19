import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C012
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C023
import Seq.B000.C028
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C047
import Seq.B001.C000
import Seq.B001.C005
import Seq.B001.C009
import Seq.B001.C012
import Seq.B003.C002
import Seq.B004.C002
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C010
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C024
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A042200: Numerators of continued fraction convergents to sqrt(626).

The programs for A042200, the canonical program `A042200.P15125977422861060687` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042200 has offset 0).

The definition of A042200 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042200.P15125977422861060687

`ogf((25+x)/(1-50x-x^2))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042200

/-- `ogf((25+x)/(1-50x-x^2))` -/
def P15125977422861060687.Spec : Prop :=
  ∀ n, P15125977422861060687.a n = A042200 n

theorem P15125977422861060687.correct : P15125977422861060687.Spec := by
  intro n
  simp only [A042200]

end A042200

/-!
# A042201: Denominators of continued fraction convergents to sqrt(626).

The programs for A042201, the canonical program `A042201.P6551765343286267054` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042201 has offset 0).

The definition of A042201 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042201.P11857426631445583049

`ogf(1/(1-50x-x^2))`
-/

namespace A042201.P11857426631445583049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -50, -1] n

end

end A042201.P11857426631445583049

namespace A042201

/-- `ogf(1/(1-50x-x^2))` -/
def P11857426631445583049.Spec : Prop :=
  ∀ n, P11857426631445583049.a n = A042201 n

/-- Found by the tactic `generating_function`. -/
theorem P11857426631445583049.correct : P11857426631445583049.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A042201, Nat.add_sub_cancel, A042201.P11857426631445583049.a, A042201.P6551765343286267054.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A042201

/-! ## A042201.P6551765343286267054

`50*a(n-1)+a(n-2)` with `a(0)=1, a(1)=50`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042201

/-- `50*a(n-1)+a(n-2)` -/
def P6551765343286267054.Spec : Prop :=
  ∀ n, (P6551765343286267054.a n : ℤ) = A042201 n

theorem P6551765343286267054.correct : P6551765343286267054.Spec := by
  intro n
  simp only [A042201]

end A042201

/-! ## A042201.P5750479672068854432

`xor(1, a(n-1)²)/a(n-2)` with `a(0)=1, a(1)=50`
-/

namespace A042201.P5750479672068854432
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 50] fun n a =>
  (Int.xor 1 (SequenceMachineLib.roundAway (a (n - 1) ^ 2)) : ℚ) / a (n - 2)

end

end A042201.P5750479672068854432

namespace A042201

/-- `xor(1, a(n-1)²)/a(n-2)` -/
def P5750479672068854432.Spec : Prop :=
  ∀ n, P5750479672068854432.a n = (A042201 n : ℚ)

end A042201

/-! ## A042201.P5307769727860013708

`floor((a(n-1)²+1)/a(n-2))` with `a(0)=1, a(1)=50`
-/

namespace A042201.P5307769727860013708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 50] fun n a =>
  ⌊(a (n - 1) ^ 2 + 1 : ℚ) / (a (n - 2) : ℚ)⌋

end

end A042201.P5307769727860013708

namespace A042201

/-- `floor((a(n-1)²+1)/a(n-2))` -/
def P5307769727860013708.Spec : Prop :=
  ∀ n, P5307769727860013708.a n = A042201 n

end A042201

/-!
# A042208: Numerators of continued fraction convergents to sqrt(630).

The programs for A042208, the canonical program `A042208.P1395915853810881561` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042208 has offset 0).

The definition of A042208 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042208.P1395915853810881561

`ogf((25+251x+25x^2-x^3)/(1-502x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042208

/-- `ogf((25+251x+25x^2-x^3)/(1-502x^2+x^4))` -/
def P1395915853810881561.Spec : Prop :=
  ∀ n, P1395915853810881561.a n = A042208 n

theorem P1395915853810881561.correct : P1395915853810881561.Spec := by
  intro n
  simp only [A042208]

end A042208

/-! ## A042208.P17687761557056359579

`A041122(3*n+2)`
-/

namespace A042208.P17687761557056359579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041122 (3 * n + 2)

end

end A042208.P17687761557056359579

namespace A042208

/-- `A041122(3*n+2)` -/
def P17687761557056359579.Spec : Prop :=
  ∀ n, P17687761557056359579.a n = A042208 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17687761557056359579.correct : P17687761557056359579.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042208] [A042208.P17687761557056359579.a, A042208.P1395915853810881561.a] [A041122, A041122.P1721460581939703360.a]

end A042208

/-! ## A042208.P15653084946046621614

`record[A041122(A004483(n))]`
-/

namespace A042208.P15653084946046621614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041122 (A004483 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A042208.P15653084946046621614

namespace A042208

/-- `record[A041122(A004483(n))]` -/
def P15653084946046621614.Spec : Prop :=
  ∀ n, P15653084946046621614.a n = A042208 n

end A042208

/-! ## A042208.P11141406381600529170

`record[A041122(A166517(n))]`
-/

namespace A042208.P11141406381600529170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041122 (A166517 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A042208.P11141406381600529170

namespace A042208

/-- `record[A041122(A166517(n))]` -/
def P11141406381600529170.Spec : Prop :=
  ∀ n, P11141406381600529170.a n = A042208 n

end A042208

/-! ## A042208.P10468744083542211678

`A041526(3*n+2)/Δ[A007494(n)]`
-/

namespace A042208.P10468744083542211678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041526 (3 * n + 2) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A042208.P10468744083542211678

namespace A042208

/-- `A041526(3*n+2)/Δ[A007494(n)]` -/
def P10468744083542211678.Spec : Prop :=
  ∀ n, P10468744083542211678.a n = (A042208 n : ℚ)

end A042208

/-!
# A042209: Denominators of continued fraction convergents to sqrt(630).

The programs for A042209, the canonical program `A042209.P5180196350011835105` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042209 has offset 0).

The definition of A042209 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042209.P5180196350011835105

`ogf((1+10x-x^2)/(1-502x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042209

/-- `ogf((1+10x-x^2)/(1-502x^2+x^4))` -/
def P5180196350011835105.Spec : Prop :=
  ∀ n, P5180196350011835105.a n = A042209 n

theorem P5180196350011835105.correct : P5180196350011835105.Spec := by
  intro n
  simp only [A042209]

end A042209

/-! ## A042209.P12732384361565082650

`A041123(3*n+2)/3`
-/

namespace A042209.P12732384361565082650
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041123 (3 * n + 2) : ℚ) / 3

end

end A042209.P12732384361565082650

namespace A042209

/-- `A041123(3*n+2)/3` -/
def P12732384361565082650.Spec : Prop :=
  ∀ n, P12732384361565082650.a n = (A042209 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12732384361565082650.correct : P12732384361565082650.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042209] [A042209.P12732384361565082650.a, A042209.P5180196350011835105.a] [A041123, A041123.P1083013270198307775.a]

end A042209

/-!
# A042210: Numerators of continued fraction convergents to sqrt(631).

The programs for A042210, there is no canonical definition to state claims against.
-/

/-! ## A042210.P9785639538078269761

`A212112(n)+25*A341307(25*A212112(n))`
-/

namespace A042210.P9785639538078269761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212112 n + 25 * A341307 (25 * A212112 n).toNat

end

end A042210.P9785639538078269761

/-!
# A042211: Denominators of continued fraction convergents to sqrt(631).

The programs for A042211, there is no canonical definition to state claims against.
-/

/-! ## A042211.P6922261621773754578

`A341307(25*A212112(n))`
-/

namespace A042211.P6922261621773754578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341307 (25 * A212112 n).toNat

end

end A042211.P6922261621773754578

/-!
# A042215: Denominators of continued fraction convergents to sqrt(633).

The programs for A042215, there is no canonical definition to state claims against.
-/

/-! ## A042215.P6642979382652193713

`a(n-2)+a(n-1)*A005136(a(n-2))` with `a(0)=1, a(1)=6, a(2)=19`
-/

namespace A042215.P6642979382652193713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 19] fun n a =>
  a (n - 2) + a (n - 1) * A005136 (a (n - 2)).toNat

end

end A042215.P6642979382652193713

/-!
# A042218: Numerators of continued fraction convergents to sqrt(635).

The programs for A042218, the canonical program `A042218.P1931147165895418292` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042218 has offset 0).

The definition of A042218 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042218.P1931147165895418292

`ogf((25+126x+25x^2-x^3)/(1-252x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042218

/-- `ogf((25+126x+25x^2-x^3)/(1-252x^2+x^4))` -/
def P1931147165895418292.Spec : Prop :=
  ∀ n, P1931147165895418292.a n = A042218 n

theorem P1931147165895418292.correct : P1931147165895418292.Spec := by
  intro n
  simp only [A042218]

end A042218

/-!
# A042219: Denominators of continued fraction convergents to sqrt(635).

The programs for A042219, the canonical program `A042219.P2911627882861437895` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042219 has offset 0).

The definition of A042219 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042219.P2911627882861437895

`ogf((1+5x-x^2)/(1-252x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042219

/-- `ogf((1+5x-x^2)/(1-252x^2+x^4))` -/
def P2911627882861437895.Spec : Prop :=
  ∀ n, P2911627882861437895.a n = A042219 n

theorem P2911627882861437895.correct : P2911627882861437895.Spec := by
  intro n
  simp only [A042219]

end A042219

/-!
# A042221: Denominators of continued fraction convergents to sqrt(636).

The programs for A042221, there is no canonical definition to state claims against.
-/

/-! ## A042221.P18160251853805064100

`A258251(A339782(n))`
-/

namespace A042221.P18160251853805064100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258251 (A339782 n).toNat

end

end A042221.P18160251853805064100

/-!
# A042225: Denominators of continued fraction convergents to sqrt(638).

The programs for A042225, there is no canonical definition to state claims against.
-/

/-! ## A042225.P17253836428234686438

`A190353(A133594(n)*A133619(n))`
-/

namespace A042225.P17253836428234686438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190353 (A133594 n * A133619 n).toNat

end

end A042225.P17253836428234686438

/-!
# A042227: Denominators of continued fraction convergents to sqrt(639).

The programs for A042227, there is no canonical definition to state claims against.
-/

/-! ## A042227.P895857191914323746

`A277914(A277967(n+1)+A277871(n))`
-/

namespace A042227.P895857191914323746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277914 (A277967 (n + 1) + A277871 n).toNat

end

end A042227.P895857191914323746

/-!
# A042233: Denominators of continued fraction convergents to sqrt(642).

The programs for A042233, there is no canonical definition to state claims against.
-/

/-! ## A042233.P4720358662246598562

`A353825(A041953(n))`
-/

namespace A042233.P4720358662246598562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353825 (A041953 n).toNat

end

end A042233.P4720358662246598562

/-!
# A042235: Denominators of continued fraction convergents to sqrt(643).

The programs for A042235, there is no canonical definition to state claims against.
-/

/-! ## A042235.P3962635189405837797

`A238710(A369682(n))`
-/

namespace A042235.P3962635189405837797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238710 (A369682 n).toNat

end

end A042235.P3962635189405837797

/-!
# A042239: Denominators of continued fraction convergents to sqrt(645).

The programs for A042239, there is no canonical definition to state claims against.
-/

/-! ## A042239.P3369754946230168473

`A362500(A238720(n+1))`
-/

namespace A042239.P3369754946230168473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362500 (A238720 (n + 1)).toNat

end

end A042239.P3369754946230168473

/-!
# A042240: Numerators of continued fraction convergents to sqrt(646).

The programs for A042240, the canonical program `A042240.P14801595671602948773` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042240 has offset 0).

The definition of A042240 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042240.P14801595671602948773

`ogf((25+51x+127x^2+305x^3+127x^4-51x^5+25x^6-x^7)/(1-610x^4+x^8))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042240

/-- `ogf((25+51x+127x^2+305x^3+127x^4-51x^5+25x^6-x^7)/(1-610x^4+x^8))` -/
def P14801595671602948773.Spec : Prop :=
  ∀ n, P14801595671602948773.a n = A042240 n

theorem P14801595671602948773.correct : P14801595671602948773.Spec := by
  intro n
  simp only [A042240]

end A042240

/-!
# A042241: Denominators of continued fraction convergents to sqrt(646).

The programs for A042241, the canonical program `A042241.P10541506499898557005` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042241 has offset 0).

The definition of A042241 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042241.P10541506499898557005

`ogf((1+2x+5x^2+12x^3-5x^4+2x^5-x^6)/(1-610x^4+x^8))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042241

/-- `ogf((1+2x+5x^2+12x^3-5x^4+2x^5-x^6)/(1-610x^4+x^8))` -/
def P10541506499898557005.Spec : Prop :=
  ∀ n, P10541506499898557005.a n = A042241 n

theorem P10541506499898557005.correct : P10541506499898557005.Spec := by
  intro n
  simp only [A042241]

end A042241

/-!
# A042248: Numerators of continued fraction convergents to sqrt(650).

The programs for A042248, the canonical program `A042248.P12125518418890555003` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042248 has offset 0).

The definition of A042248 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042248.P12125518418890555003

`ogf((25+51x+25x^2-x^3)/(1-102x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042248

/-- `ogf((25+51x+25x^2-x^3)/(1-102x^2+x^4))` -/
def P12125518418890555003.Spec : Prop :=
  ∀ n, P12125518418890555003.a n = A042248 n

theorem P12125518418890555003.correct : P12125518418890555003.Spec := by
  intro n
  simp only [A042248]

end A042248

/-! ## A042248.P3473291805086514773

`gcd(5, A001078(n))*A041040(n)`
-/

namespace A042248.P3473291805086514773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 5 (A001078 n) : ℤ) * A041040 n

end

end A042248.P3473291805086514773

namespace A042248

/-- `gcd(5, A001078(n))*A041040(n)` -/
def P3473291805086514773.Spec : Prop :=
  ∀ n, P3473291805086514773.a n = A042248 n

end A042248

/-! ## A042248.P16517257822266504554

`A041040(n)*A132400((n+1)²)`
-/

namespace A042248.P16517257822266504554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041040 n * A132400 ((n + 1) ^ 2)

end

end A042248.P16517257822266504554

namespace A042248

/-- `A041040(n)*A132400((n+1)²)` -/
def P16517257822266504554.Spec : Prop :=
  ∀ n, P16517257822266504554.a n = A042248 n

end A042248

/-! ## A042248.P6074003584606837145

`A007599(A020639(3*(n+1))²)*A041040(n)`
-/

namespace A042248.P6074003584606837145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007599 (A020639 (3 * (n + 1)) ^ 2).toNat * A041040 n

end

end A042248.P6074003584606837145

namespace A042248

/-- `A007599(A020639(3*(n+1))²)*A041040(n)` -/
def P6074003584606837145.Spec : Prop :=
  ∀ n, P6074003584606837145.a n = A042248 n

end A042248

/-! ## A042248.P6602246311857605881

`A088320(∑[A062157(n+1)])*A088320(n+1)`
-/

namespace A042248.P6602246311857605881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088320 (∑ j ∈ Finset.range (n + 1), f1 j).toNat * A088320 (n + 1)

end

end A042248.P6602246311857605881

namespace A042248

/-- `A088320(∑[A062157(n+1)])*A088320(n+1)` -/
def P6602246311857605881.Spec : Prop :=
  ∀ n, P6602246311857605881.a n = A042248 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P6602246311857605881.correct : P6602246311857605881.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A042248] [A042248.P6602246311857605881.f1, A042248.P6602246311857605881.a, A042248.P12125518418890555003.a] [A062157, A062157.P13834877263571195293.a, A088320, A088320.P965863681850005009.a]

end A042248

/-!
# A042249: Denominators of continued fraction convergents to sqrt(650).

The programs for A042249, the canonical program `A042249.P11205344450646246908` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042249 has offset 0).

The definition of A042249 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042249.P18119646128644925040

`ogf((1+2x-x^2)/(1-102x^2+x^4))`
-/

namespace A042249.P18119646128644925040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -1] [1, 0, -102, 0, 1] n

end

end A042249.P18119646128644925040

namespace A042249

/-- `ogf((1+2x-x^2)/(1-102x^2+x^4))` -/
def P18119646128644925040.Spec : Prop :=
  ∀ n, P18119646128644925040.a n = A042249 n

/-- Found by the tactic `generating_function`. -/
theorem P18119646128644925040.correct : P18119646128644925040.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A042249, Nat.add_sub_cancel, A042249.P18119646128644925040.a, A042249.P11205344450646246908.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A042249

/-! ## A042249.P11205344450646246908

`102*a(n-2)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=101, a(3)=204`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042249

/-- `102*a(n-2)-a(n-4)` -/
def P11205344450646246908.Spec : Prop :=
  ∀ n, P11205344450646246908.a n = A042249 n

theorem P11205344450646246908.correct : P11205344450646246908.Spec := by
  intro n
  simp only [A042249]

end A042249

/-! ## A042249.P9852021428195847880

`A041041(n)/(A010673(n)²+1)`
-/

namespace A042249.P9852021428195847880
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041041 n : ℚ) / (A010673 n ^ 2 + 1 : ℚ)

end

end A042249.P9852021428195847880

namespace A042249

/-- `A041041(n)/(A010673(n)²+1)` -/
def P9852021428195847880.Spec : Prop :=
  ∀ n, P9852021428195847880.a n = (A042249 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9852021428195847880.correct : P9852021428195847880.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042249] [A042249.P9852021428195847880.a, A042249.P11205344450646246908.a] [A010673, A010673.P315411129155871031.a, A041041, A041041.P520631316830593483.a]

end A042249

/-! ## A042249.P6157139097622945196

`A041041(n)/floor(sqrt(A000034(n)^5))`
-/

namespace A042249.P6157139097622945196
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041041 n : ℚ) / (Int.sqrt (A000034 n ^ 5) : ℚ)

end

end A042249.P6157139097622945196

namespace A042249

/-- `A041041(n)/floor(sqrt(A000034(n)^5))` -/
def P6157139097622945196.Spec : Prop :=
  ∀ n, P6157139097622945196.a n = (A042249 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6157139097622945196.correct : P6157139097622945196.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042249] [A042249.P6157139097622945196.a, A042249.P11205344450646246908.a] [A000034, A000034.P10773112074177680709.a, A041041, A041041.P520631316830593483.a]

end A042249

/-! ## A042249.P13071609217769611688

`A041041(n)/A105738(gcd(n+1, 2*n))`
-/

namespace A042249.P13071609217769611688
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041041 n : ℚ) / (A105738 (Nat.gcd (n + 1) (2 * n)) : ℚ)

end

end A042249.P13071609217769611688

namespace A042249

/-- `A041041(n)/A105738(gcd(n+1, 2*n))` -/
def P13071609217769611688.Spec : Prop :=
  ∀ n, P13071609217769611688.a n = (A042249 n : ℚ)

end A042249

/-! ## A042249.P13555370612691162768

`A041041(n)/Δ[A014681(A016777(n))]`
-/

namespace A042249.P13555370612691162768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A016777 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041041 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A042249.P13555370612691162768

namespace A042249

/-- `A041041(n)/Δ[A014681(A016777(n))]` -/
def P13555370612691162768.Spec : Prop :=
  ∀ n, P13555370612691162768.a n = (A042249 n : ℚ)

end A042249

/-! ## A042249.P11891358498614727131

`A041041(n)/A042948(Δ[A042948(n)])`
-/

namespace A042249.P11891358498614727131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041041 n : ℚ) / (A042948 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A042249.P11891358498614727131

namespace A042249

/-- `A041041(n)/A042948(Δ[A042948(n)])` -/
def P11891358498614727131.Spec : Prop :=
  ∀ n, P11891358498614727131.a n = (A042249 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11891358498614727131.correct : P11891358498614727131.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042249] [A042249.P11891358498614727131.f1, A042249.P11891358498614727131.a, A042249.P11205344450646246908.a] [A041041, A041041.P520631316830593483.a, A042948, A042948.P9013836715611112494.a]

end A042249

/-! ## A042249.P16864186255738221358

`A041041(n)/A001651(Δ[A001651(n+1)]²)`
-/

namespace A042249.P16864186255738221358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041041 n : ℚ) / (A001651 ((f1 (n + 1) - f1 n) ^ 2).toNat : ℚ)

end

end A042249.P16864186255738221358

namespace A042249

/-- `A041041(n)/A001651(Δ[A001651(n+1)]²)` -/
def P16864186255738221358.Spec : Prop :=
  ∀ n, P16864186255738221358.a n = (A042249 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16864186255738221358.correct : P16864186255738221358.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A042249] [A042249.P16864186255738221358.f1, A042249.P16864186255738221358.a, A042249.P11205344450646246908.a] [A001651, A001651.P13723075172717705446.a, A041041, A041041.P520631316830593483.a]

end A042249

/-! ## A042249.P94315012693702115

`gcd(∑[2*A099374(n)], A041041(n))`
-/

namespace A042249.P94315012693702115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A099374 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∑ j ∈ Finset.range (n + 1), f1 j) (A041041 n)

end

end A042249.P94315012693702115

namespace A042249

/-- `gcd(∑[2*A099374(n)], A041041(n))` -/
def P94315012693702115.Spec : Prop :=
  ∀ n, (P94315012693702115.a n : ℤ) = A042249 n

end A042249

/-!
# A042255: Denominators of continued fraction convergents to sqrt(653).

The programs for A042255, there is no canonical definition to state claims against.
-/

/-! ## A042255.P12429173206184463508

`A087504(A322442(n))`
-/

namespace A042255.P12429173206184463508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087504 (A322442 n).toNat

end

end A042255.P12429173206184463508

/-!
# A042259: Denominators of continued fraction convergents to sqrt(655).

The programs for A042259, there is no canonical definition to state claims against.
-/

/-! ## A042259.P617247937688775585

`A060749(A239836(n)+A022896(n+3))`
-/

namespace A042259.P617247937688775585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060749 (A239836 n + A022896 (n + 3)).toNat

end

end A042259.P617247937688775585

/-!
# A042260: Numerators of continued fraction convergents to sqrt(656).

The programs for A042260, there is no canonical definition to state claims against.
-/

/-! ## A042260.P16048847067709057799

`A022395(comp[a(n-2)+6^(n%2)])` with `a(0)=8, a(1)=0`
-/

namespace A042260.P16048847067709057799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8, 0] fun n f1 =>
  f1 (n - 2) + 6 ^ (n % 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022395 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A042260.P16048847067709057799

/-!
# A042261: Denominators of continued fraction convergents to sqrt(656).

The programs for A042261, there is no canonical definition to state claims against.
-/

/-! ## A042261.P13793968974512478013

`A351870(A308822(n))+A266773(n)`
-/

namespace A042261.P13793968974512478013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351870 (A308822 n).toNat + A266773 n

end

end A042261.P13793968974512478013

/-! ## A042261.P9703395331658218983

`A123492(A308867(n+1))+A000041(n)`
-/

namespace A042261.P9703395331658218983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123492 (A308867 (n + 1)).toNat + A000041 n

end

end A042261.P9703395331658218983

/-! ## A042261.P1648382499915215051

`A351870(n*A026811(n))+A266773(n)`
-/

namespace A042261.P1648382499915215051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351870 ((n : ℤ) * A026811 n).toNat + A266773 n

end

end A042261.P1648382499915215051

/-! ## A042261.P1623640245140187990

`A266773(n)+A161511(A000225(n)*A033301(n))`
-/

namespace A042261.P1623640245140187990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266773 n + A161511 (A000225 n * A033301 n).toNat

end

end A042261.P1623640245140187990

/-!
# A042263: Denominators of continued fraction convergents to sqrt(657).

The programs for A042263, there is no canonical definition to state claims against.
-/

/-! ## A042263.P6150041083537398110

`filter[A113873(n), A304569(#)]`
-/

namespace A042263.P6150041083537398110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113873 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A304569 (f1 j).toNat = 1) n)

end

end A042263.P6150041083537398110

/-! ## A042263.P13398374084833509138

`A004736(or(A026590(n), A126120(n)))`
-/

namespace A042263.P13398374084833509138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (Int.lor (A026590 n) (A126120 n)).toNat

end

end A042263.P13398374084833509138

/-! ## A042263.P1824449027161235840

`A227050(n+1)+A205558(A000112(n))`
-/

namespace A042263.P1824449027161235840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227050 (n + 1) + A205558 (A000112 n).toNat

end

end A042263.P1824449027161235840

/-!
# A042267: Denominators of continued fraction convergents to sqrt(659).

The programs for A042267, there is no canonical definition to state claims against.
-/

/-! ## A042267.P3428718571282444944

`A008676(A041734(n))-A287337(n+1)`
-/

namespace A042267.P3428718571282444944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008676 (A041734 n).toNat - A287337 (n + 1)

end

end A042267.P3428718571282444944

/-!
# A042271: Denominators of continued fraction convergents to sqrt(661).

The programs for A042271, there is no canonical definition to state claims against.
-/

/-! ## A042271.P3961371300095890440

`A294674(∏[floor(n/2)+1])`
-/

namespace A042271.P3961371300095890440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294674 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A042271.P3961371300095890440

/-!
# A042274: Numerators of continued fraction convergents to sqrt(663).

The programs for A042274, the canonical program `A042274.P11902962462473746711` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042274 has offset 0).

The definition of A042274 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042274.P11902962462473746711

`ogf((25+26x+77x^2+103x^3+77x^4-26x^5+25x^6-x^7)/(1-206x^4+x^8))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042274

/-- `ogf((25+26x+77x^2+103x^3+77x^4-26x^5+25x^6-x^7)/(1-206x^4+x^8))` -/
def P11902962462473746711.Spec : Prop :=
  ∀ n, P11902962462473746711.a n = A042274 n

theorem P11902962462473746711.correct : P11902962462473746711.Spec := by
  intro n
  simp only [A042274]

end A042274

/-!
# A042275: Denominators of continued fraction convergents to sqrt(663).

The programs for A042275, the canonical program `A042275.P1030660677313211527` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042275 has offset 0).

The definition of A042275 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042275.P1030660677313211527

`206*a(n-4)-a(n-8)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=4, a(4)=203, a(5)=207, a(6)=617, a(7)=824`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042275

/-- `206*a(n-4)-a(n-8)` -/
def P1030660677313211527.Spec : Prop :=
  ∀ n, P1030660677313211527.a n = A042275 n

theorem P1030660677313211527.correct : P1030660677313211527.Spec := by
  intro n
  simp only [A042275]

end A042275

/-! ## A042275.P7579610554278382054

`ogf((1+x+3x^2+4x^3-3x^4+x^5-x^6)/(1-206x^4+x^8))`
-/

namespace A042275.P7579610554278382054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 3, 4, -3, 1, -1] [1, 0, 0, 0, -206, 0, 0, 0, 1] n

end

end A042275.P7579610554278382054

namespace A042275

/-- `ogf((1+x+3x^2+4x^3-3x^4+x^5-x^6)/(1-206x^4+x^8))` -/
def P7579610554278382054.Spec : Prop :=
  ∀ n, P7579610554278382054.a n = A042275 n

/-- Found by the tactic `generating_function`. -/
theorem P7579610554278382054.correct : P7579610554278382054.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A042275, Nat.add_sub_cancel, A042275.P7579610554278382054.a, A042275.P1030660677313211527.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A042275

/-! ## A042275.P6090939200794500189

`A055643(A041465(n))`
-/

namespace A042275.P6090939200794500189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055643 (A041465 n).toNat

end

end A042275.P6090939200794500189

namespace A042275

/-- `A055643(A041465(n))` -/
def P6090939200794500189.Spec : Prop :=
  ∀ n, P6090939200794500189.a n = A042275 n

end A042275

/-!
# A042277: Denominators of continued fraction convergents to sqrt(664).

The programs for A042277, there is no canonical definition to state claims against.
-/

/-! ## A042277.P4847041982147978070

`∑{d}[A261898(n), A262357(#)]`
-/

namespace A042277.P4847041982147978070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261898 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A262357 d

end

end A042277.P4847041982147978070

/-!
# A042283: Denominators of continued fraction convergents to sqrt(667).

The programs for A042283, there is no canonical definition to state claims against.
-/

/-! ## A042283.P5441082344329565213

`a(n-2)+a(n-1)*A335458(a(n-1))` with `a(0)=1, a(1)=1, a(2)=5, a(3)=6`
-/

namespace A042283.P5441082344329565213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 5, 6] fun n a =>
  a (n - 2) + a (n - 1) * A335458 (a (n - 1)).toNat

end

end A042283.P5441082344329565213

/-!
# A042285: Denominators of continued fraction convergents to sqrt(668).

The programs for A042285, there is no canonical definition to state claims against.
-/

/-! ## A042285.P14098068869944892888

`a(n-2)+a(n-1)*A040642(n)` with `a(0)=1, a(1)=1`
-/

namespace A042285.P14098068869944892888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + a (n - 1) * A040642 n

end

end A042285.P14098068869944892888

/-!
# A042287: Denominators of continued fraction convergents to sqrt(669).

The programs for A042287, there is no canonical definition to state claims against.
-/

/-! ## A042287.P8027402840167764879

`A397176(A189589(n+2))`
-/

namespace A042287.P8027402840167764879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397176 (A189589 (n + 2)).toNat

end

end A042287.P8027402840167764879

/-!
# A042289: Denominators of continued fraction convergents to sqrt(670).

The programs for A042289, there is no canonical definition to state claims against.
-/

/-! ## A042289.P9204833754481755677

`A005206(A042288(n))/16`
-/

namespace A042289.P9204833754481755677
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005206 (A042288 n).toNat : ℚ) / 16

end

end A042289.P9204833754481755677

/-!
# A042292: Numerators of continued fraction convergents to sqrt(672).

The programs for A042292, the canonical program `A042292.P12070654491539107967` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042292 has offset 0).

The definition of A042292 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042292.P12070654491539107967

`ogf((25+26x+311x^2+337x^3+311x^4-26x^5+25x^6-x^7)/(1-674x^4+x^8))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042292

/-- `ogf((25+26x+311x^2+337x^3+311x^4-26x^5+25x^6-x^7)/(1-674x^4+x^8))` -/
def P12070654491539107967.Spec : Prop :=
  ∀ n, P12070654491539107967.a n = A042292 n

theorem P12070654491539107967.correct : P12070654491539107967.Spec := by
  intro n
  simp only [A042292]

end A042292

/-!
# A042293: Denominators of continued fraction convergents to sqrt(672).

The programs for A042293, the canonical program `A042293.P4094815422030730018` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042293 has offset 0).

The definition of A042293 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042293.P4094815422030730018

`ogf((1+x+12x^2+13x^3-12x^4+x^5-x^6)/(1-674x^4+x^8))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042293

/-- `ogf((1+x+12x^2+13x^3-12x^4+x^5-x^6)/(1-674x^4+x^8))` -/
def P4094815422030730018.Spec : Prop :=
  ∀ n, P4094815422030730018.a n = A042293 n

theorem P4094815422030730018.correct : P4094815422030730018.Spec := by
  intro n
  simp only [A042293]

end A042293

/-!
# A042297: Denominators of continued fraction convergents to sqrt(674).

The programs for A042297, there is no canonical definition to state claims against.
-/

/-! ## A042297.P12245732475678933886

`A004525(A042299(n))`
-/

namespace A042297.P12245732475678933886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A042299 n).toNat

end

end A042297.P12245732475678933886

/-!
# A042298: Numerators of continued fraction convergents to sqrt(675).

The programs for A042298, the canonical program `A042298.P6560677371426732849` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042298 has offset 0).

The definition of A042298 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042298.P6560677371426732849

`ogf((25+26x+25x^2-x^3)/(1-52x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042298

/-- `ogf((25+26x+25x^2-x^3)/(1-52x^2+x^4))` -/
def P6560677371426732849.Spec : Prop :=
  ∀ n, P6560677371426732849.a n = A042298 n

theorem P6560677371426732849.correct : P6560677371426732849.Spec := by
  intro n
  simp only [A042298]

end A042298

/-! ## A042298.P10529342092092574903

`gcd(5, A041048(n))*A041042(n)`
-/

namespace A042298.P10529342092092574903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 5 (A041048 n) : ℤ) * A041042 n

end

end A042298.P10529342092092574903

namespace A042298

/-- `gcd(5, A041048(n))*A041042(n)` -/
def P10529342092092574903.Spec : Prop :=
  ∀ n, P10529342092092574903.a n = A042298 n

end A042298

/-! ## A042298.P7801498169362555510

`A041042(n)*A132400(2*n+1)`
-/

namespace A042298.P7801498169362555510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041042 n * A132400 (2 * n + 1)

end

end A042298.P7801498169362555510

namespace A042298

/-- `A041042(n)*A132400(2*n+1)` -/
def P7801498169362555510.Spec : Prop :=
  ∀ n, P7801498169362555510.a n = A042298 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7801498169362555510.correct : P7801498169362555510.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042298] [A042298.P7801498169362555510.a, A042298.P6560677371426732849.a] [A041042, A041042.P7596851359913791338.a, A132400, A132400.P3460378576876306140.a]

end A042298

/-! ## A042298.P14114238006067593945

`A001519(A000032(gcd(n, n+2)))*A041042(n)`
-/

namespace A042298.P14114238006067593945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 (A000032 (Nat.gcd n (n + 2))).toNat * A041042 n

end

end A042298.P14114238006067593945

namespace A042298

/-- `A001519(A000032(gcd(n, n+2)))*A041042(n)` -/
def P14114238006067593945.Spec : Prop :=
  ∀ n, P14114238006067593945.a n = A042298 n

end A042298

/-! ## A042298.P13055730635345348383

`A002531(A008585(n+1))*A132400(2*n+1)`
-/

namespace A042298.P13055730635345348383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 (A008585 (n + 1)).toNat * A132400 (2 * n + 1)

end

end A042298.P13055730635345348383

namespace A042298

/-- `A002531(A008585(n+1))*A132400(2*n+1)` -/
def P13055730635345348383.Spec : Prop :=
  ∀ n, P13055730635345348383.a n = A042298 n

end A042298

/-! ## A042298.P10925303938754340268

`A002531(3*(n+1))*A190173(A102457(3*n+4))`
-/

namespace A042298.P10925303938754340268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 (3 * (n + 1)) * A190173 (A102457 (3 * n + 4)).toNat

end

end A042298.P10925303938754340268

namespace A042298

/-- `A002531(3*(n+1))*A190173(A102457(3*n+4))` -/
def P10925303938754340268.Spec : Prop :=
  ∀ n, P10925303938754340268.a n = A042298 n

end A042298

/-!
# A042299: Denominators of continued fraction convergents to sqrt(675).

The programs for A042299, the canonical program `A042299.P6682768256537634380` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042299 has offset 0).

The definition of A042299 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042299.P11055309369807942852

`ogf((1+x-x^2)/(1-52x^2+x^4))`
-/

namespace A042299.P11055309369807942852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, 0, -52, 0, 1] n

end

end A042299.P11055309369807942852

namespace A042299

/-- `ogf((1+x-x^2)/(1-52x^2+x^4))` -/
def P11055309369807942852.Spec : Prop :=
  ∀ n, P11055309369807942852.a n = A042299 n

/-- Found by the tactic `generating_function`. -/
theorem P11055309369807942852.correct : P11055309369807942852.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A042299, Nat.add_sub_cancel, A042299.P11055309369807942852.a, A042299.P6682768256537634380.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A042299

/-! ## A042299.P6682768256537634380

`52*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=51, a(3)=52`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042299

/-- `52*a(n-2)-a(n-4)` -/
def P6682768256537634380.Spec : Prop :=
  ∀ n, P6682768256537634380.a n = A042299 n

theorem P6682768256537634380.correct : P6682768256537634380.Spec := by
  intro n
  simp only [A042299]

end A042299

/-! ## A042299.P11693672075861423499

`A041043(n)/A132400(A004273(n))`
-/

namespace A042299.P11693672075861423499
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041043 n : ℚ) / (A132400 (A004273 n).toNat : ℚ)

end

end A042299.P11693672075861423499

namespace A042299

/-- `A041043(n)/A132400(A004273(n))` -/
def P11693672075861423499.Spec : Prop :=
  ∀ n, P11693672075861423499.a n = (A042299 n : ℚ)

end A042299

/-! ## A042299.P8951833214640042663

`A041043(n)/A348747(Δ[A212161(n)])`
-/

namespace A042299.P8951833214640042663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212161 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041043 n : ℚ) / (A348747 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A042299.P8951833214640042663

namespace A042299

/-- `A041043(n)/A348747(Δ[A212161(n)])` -/
def P8951833214640042663.Spec : Prop :=
  ∀ n, P8951833214640042663.a n = (A042299 n : ℚ)

end A042299

/-! ## A042299.P16095221958563700310

`A041043(n)/A132400(n²)`
-/

namespace A042299.P16095221958563700310
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041043 n : ℚ) / (A132400 (n ^ 2) : ℚ)

end

end A042299.P16095221958563700310

namespace A042299

/-- `A041043(n)/A132400(n²)` -/
def P16095221958563700310.Spec : Prop :=
  ∀ n, P16095221958563700310.a n = (A042299 n : ℚ)

end A042299

/-! ## A042299.P10859171804588498909

`gcd(∑[A041043(2*n)], A041043(n))`
-/

namespace A042299.P10859171804588498909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041043 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∑ j ∈ Finset.range (n + 1), f1 j) (A041043 n)

end

end A042299.P10859171804588498909

namespace A042299

/-- `gcd(∑[A041043(2*n)], A041043(n))` -/
def P10859171804588498909.Spec : Prop :=
  ∀ n, (P10859171804588498909.a n : ℤ) = A042299 n

end A042299

