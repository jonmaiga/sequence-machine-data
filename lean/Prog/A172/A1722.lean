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
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A172200: Number of ways to place 2 nonattacking amazons (superqueens) on an n X n board.

The programs for A172200, the canonical program `A172200.P15233650065592332388` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172200 has offset 1).

The definition of A172200 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172200.P15233650065592332388

`C(n, 3)*(3*(n+1)+8)`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172200

/-- `C(n, 3)*(3*(n+1)+8)` -/
def P15233650065592332388.Spec : Prop :=
  ∀ n, (P15233650065592332388.a n : ℤ) = A172200 (n + 1)

theorem P15233650065592332388.correct : P15233650065592332388.Spec := by
  intro n
  simp only [A172200, Nat.add_sub_cancel]

end A172200

/-! ## A172200.P7127350195057065690

`ogf((20x^3-8x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A172200.P7127350195057065690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 20, -8] [1, -5, 10, -10, 5, -1] n

end

end A172200.P7127350195057065690

namespace A172200

/-- `ogf((20x^3-8x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P7127350195057065690.Spec : Prop :=
  ∀ n, P7127350195057065690.a n = A172200 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7127350195057065690.correct : P7127350195057065690.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A172200, Nat.add_sub_cancel, A172200.P7127350195057065690.a, A172200.P15233650065592332388.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A172200

/-! ## A172200.P9105560075747678300

`n*(n-1)*(n-2)*(3*(n+1)+8)/6`
-/

namespace A172200.P9105560075747678300
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * (3 * (n + 1) + 8 : ℤ) : ℚ) / 6

end

end A172200.P9105560075747678300

namespace A172200

/-- `n*(n-1)*(n-2)*(3*(n+1)+8)/6` -/
def P9105560075747678300.Spec : Prop :=
  ∀ n, P9105560075747678300.a n = (A172200 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9105560075747678300.correct : P9105560075747678300.Spec := by
  intro n
  simp only [A172200, Nat.add_sub_cancel, A172200.P9105560075747678300.a, A172200.P15233650065592332388.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A172200

/-! ## A172200.P11639160097385796759

`(3*n+11)*C(n, 3)`
-/

namespace A172200.P11639160097385796759
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n + 11) * Nat.choose n 3

end

end A172200.P11639160097385796759

namespace A172200

/-- `(3*n+11)*C(n, 3)` -/
def P11639160097385796759.Spec : Prop :=
  ∀ n, (P11639160097385796759.a n : ℤ) = A172200 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P11639160097385796759.correct : P11639160097385796759.Spec := by
  intro n
  simp only [A172200, Nat.add_sub_cancel, A172200.P11639160097385796759.a, A172200.P15233650065592332388.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A172200

/-! ## A172200.P6802297231637145005

`a(n-1)+(n-1)*2*(n²-4)` with `a(0)=0`
-/

namespace A172200.P6802297231637145005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + ((n : ℤ) - 1) * (2 * ((n ^ 2 : ℤ) - 4))

end

end A172200.P6802297231637145005

namespace A172200

/-- `a(n-1)+(n-1)*2*(n²-4)` -/
def P6802297231637145005.Spec : Prop :=
  ∀ n, P6802297231637145005.a n = A172200 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6802297231637145005.correct : P6802297231637145005.Spec := by
  sequence_tactic Tactics.keepers_merged [A172200] [A172200.P6802297231637145005.a, A172200.P15233650065592332388.a] []

end A172200

/-! ## A172200.P9786039495570464497

`A212560(n)-A051682(n)`
-/

namespace A172200.P9786039495570464497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212560 n - A051682 n

end

end A172200.P9786039495570464497

namespace A172200

/-- `A212560(n)-A051682(n)` -/
def P9786039495570464497.Spec : Prop :=
  ∀ n, P9786039495570464497.a n = A172200 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9786039495570464497.correct : P9786039495570464497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172200] [A172200.P9786039495570464497.a, A172200.P15233650065592332388.a] [A051682, A051682.P17765818912879362649.a, A212560, A212560.P14721854543436764219.a]

end A172200

/-! ## A172200.P13637324040648552493

`A387525(n)-A161702(n)`
-/

namespace A172200.P13637324040648552493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387525 n - A161702 n

end

end A172200.P13637324040648552493

namespace A172200

/-- `A387525(n)-A161702(n)` -/
def P13637324040648552493.Spec : Prop :=
  ∀ n, P13637324040648552493.a n = A172200 (n + 1)

end A172200

/-! ## A172200.P3071670683034936177

`A172132(n+1)-A144945(n+1)`
-/

namespace A172200.P3071670683034936177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172132 (n + 1) - A144945 (n + 1)

end

end A172200.P3071670683034936177

namespace A172200

/-- `A172132(n+1)-A144945(n+1)` -/
def P3071670683034936177.Spec : Prop :=
  ∀ n, P3071670683034936177.a n = A172200 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3071670683034936177.correct : P3071670683034936177.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172200] [A172200.P3071670683034936177.a, A172200.P15233650065592332388.a] [A144945, A144945.P8746808505094753282.a, A172132, A172132.P8243132994273783104.a]

end A172200

/-! ## A172200.P2299935431547111018

`n-A006325(n+1)+A060783(n)+A006325(n)`
-/

namespace A172200.P2299935431547111018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A006325 (n + 1) + (A060783 n + A006325 n)

end

end A172200.P2299935431547111018

namespace A172200

/-- `n-A006325(n+1)+A060783(n)+A006325(n)` -/
def P2299935431547111018.Spec : Prop :=
  ∀ n, P2299935431547111018.a n = A172200 (n + 1)

end A172200

/-! ## A172200.P1672689616519863822

`∑[(n+2)*A325689(2*n)]`
-/

namespace A172200.P1672689616519863822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A325689 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172200.P1672689616519863822

namespace A172200

/-- `∑[(n+2)*A325689(2*n)]` -/
def P1672689616519863822.Spec : Prop :=
  ∀ n, P1672689616519863822.a n = A172200 (n + 1)

end A172200

/-!
# A172201: Number of ways to place 3 nonattacking amazons (superqueens) on an n X n board.

The programs for A172201, the canonical program `A172201.P12350888832791560705` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172201 has offset 1).

The definition of A172201 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172201.P12350888832791560705

`ogf((48x^4+184x^5+240x^6+128x^7-92x^8-52x^9+28x^10-4x^11)/(1-5x+8x^2-14x^4+14x^5-8x^7+5x^8-x^9))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172201

/-- `ogf((48x^4+184x^5+240x^6+128x^7-92x^8-52x^9+28x^10-4x^11)/(1-5x+8x^2-14x^4+14x^5-8x^7+5x^8-x^9))` -/
def P12350888832791560705.Spec : Prop :=
  ∀ n, P12350888832791560705.a n = A172201 (n + 1)

theorem P12350888832791560705.correct : P12350888832791560705.Spec := by
  intro n
  simp only [A172201, Nat.add_sub_cancel]

end A172201

/-! ## A172201.P1179967981554245968

`and(-8, A330474(n))`
-/

namespace A172201.P1179967981554245968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-8) (A330474 n)

end

end A172201.P1179967981554245968

namespace A172201

/-- `and(-8, A330474(n))` -/
def P1179967981554245968.Spec : Prop :=
  ∀ n, P1179967981554245968.a n = A172201 (n + 1)

end A172201

/-!
# A172202: Number of ways to place 3 nonattacking kings on a 3 X n board.

The programs for A172202, the canonical program `A172202.P1984436861549684869` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172202 has offset 1).

The definition of A172202 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172202.P1984436861549684869

`ogf((8x^2+2x^3+17x^4)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172202

/-- `ogf((8x^2+2x^3+17x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P1984436861549684869.Spec : Prop :=
  ∀ n, P1984436861549684869.a n = A172202 (n + 1)

theorem P1984436861549684869.correct : P1984436861549684869.Spec := by
  intro n
  simp only [A172202, Nat.add_sub_cancel]

end A172202

/-! ## A172202.P5580729124809475358

`A390158(A141214(n)+1)`
-/

namespace A172202.P5580729124809475358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390158 (A141214 n + 1).toNat

end

end A172202.P5580729124809475358

namespace A172202

/-- `A390158(A141214(n)+1)` -/
def P5580729124809475358.Spec : Prop :=
  ∀ n, P5580729124809475358.a n = A172202 (n + 1)

end A172202

/-!
# A172203: Number of ways to place 4 nonattacking kings on a 4 X n board.

The programs for A172203, the canonical program `A172203.P10449637362465941996` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172203 has offset 1).

The definition of A172203 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172203.P10449637362465941996

`ogf((9x^2+34x^3+149x^4-4x^5+68x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172203

/-- `ogf((9x^2+34x^3+149x^4-4x^5+68x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P10449637362465941996.Spec : Prop :=
  ∀ n, P10449637362465941996.a n = A172203 (n + 1)

theorem P10449637362465941996.correct : P10449637362465941996.Spec := by
  intro n
  simp only [A172203, Nat.add_sub_cancel]

end A172203

/-! ## A172203.P7189785145098791236

`A390158(A141214(n+1))`
-/

namespace A172203.P7189785145098791236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390158 (A141214 (n + 1)).toNat

end

end A172203.P7189785145098791236

namespace A172203

/-- `A390158(A141214(n+1))` -/
def P7189785145098791236.Spec : Prop :=
  ∀ n, P7189785145098791236.a n = A172203 (n + 1)

end A172203

/-!
# A172204: Number of ways to place 5 nonattacking kings on a 5 X n board.

The programs for A172204, there is no canonical definition to state claims against.
-/

/-! ## A172204.P12124538394470843457

`A390158(A000217(n+4)+n+1)`
-/

namespace A172204.P12124538394470843457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390158 (A000217 (n + 4) + (n + 1 : ℤ)).toNat

end

end A172204.P12124538394470843457

/-!
# A172205: Number of ways to place 6 nonattacking kings on a 6 X n board.

The programs for A172205, there is no canonical definition to state claims against.
-/

/-! ## A172205.P10053314359045678901

`A390158(A141214(n+3)-2)`
-/

namespace A172205.P10053314359045678901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390158 (A141214 (n + 3) - 2).toNat

end

end A172205.P10053314359045678901

/-!
# A172207: Number of ways to place 3 nonattacking bishops on a 3 X n board.

The programs for A172207, the canonical program `A172207.P9758039909950005955` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172207 has offset 1).

The definition of A172207 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172207.P9758039909950005955

`ogf((1+2x+8x^2+14x^3+2x^6)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172207

/-- `ogf((1+2x+8x^2+14x^3+2x^6)/(1-4x+6x^2-4x^3+x^4))` -/
def P9758039909950005955.Spec : Prop :=
  ∀ n, P9758039909950005955.a n = A172207 (n + 1)

theorem P9758039909950005955.correct : P9758039909950005955.Spec := by
  intro n
  simp only [A172207, Nat.add_sub_cancel]

end A172207

/-! ## A172207.P10820888323363623419

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=6, a(2)=26, a(3)=86, a(4)=211, a(5)=426, a(6)=758`
-/

namespace A172207.P10820888323363623419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 26, 86, 211, 426, 758] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A172207.P10820888323363623419

namespace A172207

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P10820888323363623419.Spec : Prop :=
  ∀ n, P10820888323363623419.a n = A172207 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10820888323363623419.correct : P10820888323363623419.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A172207, Nat.add_sub_cancel, A172207.P10820888323363623419.a, A172207.P9758039909950005955.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A172207

/-!
# A172208: Number of ways to place 4 nonattacking bishops on a 4 X n board.

The programs for A172208, the canonical program `A172208.P10278087618499843116` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172208 has offset 1).

The definition of A172208 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172208.P10278087618499843116

`ogf((1+4x+26x^2+35x^3+152x^4-23x^5+41x^6-10x^7+50x^8-24x^9+4x^10-2x^11+2x^12)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172208

/-- `ogf((1+4x+26x^2+35x^3+152x^4-23x^5+41x^6-10x^7+50x^8-24x^9+4x^10-2x^11+2x^12)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P10278087618499843116.Spec : Prop :=
  ∀ n, P10278087618499843116.a n = A172208 (n + 1)

theorem P10278087618499843116.correct : P10278087618499843116.Spec := by
  intro n
  simp only [A172208, Nat.add_sub_cancel]

end A172208

/-!
# A172212: Number of ways to place 3 nonattacking knights on a 3 X n board.

The programs for A172212, the canonical program `A172212.P8270321186802023501` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172212 has offset 1).

The definition of A172212 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172212.P8270321186802023501

`ogf((1+8x-6x^2+24x^3+2x^4-8x^5+6x^6)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172212

/-- `ogf((1+8x-6x^2+24x^3+2x^4-8x^5+6x^6)/(1-4x+6x^2-4x^3+x^4))` -/
def P8270321186802023501.Spec : Prop :=
  ∀ n, P8270321186802023501.a n = A172212 (n + 1)

theorem P8270321186802023501.correct : P8270321186802023501.Spec := by
  intro n
  simp only [A172212, Nat.add_sub_cancel]

end A172212

/-! ## A172212.P17320037885046267858

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=12, a(2)=36, a(3)=100, a(4)=233, a(5)=456, a(6)=796`
-/

namespace A172212.P17320037885046267858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12, 36, 100, 233, 456, 796] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A172212.P17320037885046267858

namespace A172212

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P17320037885046267858.Spec : Prop :=
  ∀ n, P17320037885046267858.a n = A172212 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17320037885046267858.correct : P17320037885046267858.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A172212, Nat.add_sub_cancel, A172212.P17320037885046267858.a, A172212.P8270321186802023501.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A172212

/-! ## A172212.P14694295318003902033

`A390160(∑[n+3]+1)`
-/

namespace A172212.P14694295318003902033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390160 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A172212.P14694295318003902033

namespace A172212

/-- `A390160(∑[n+3]+1)` -/
def P14694295318003902033.Spec : Prop :=
  ∀ n, P14694295318003902033.a n = A172212 (n + 1)

end A172212

/-!
# A172213: Number of ways to place 4 nonattacking knights on a 4 X n board.

The programs for A172213, the canonical program `A172213.P5274081745479331384` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172213 has offset 1).

The definition of A172213 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172213.P5274081745479331384

`ogf((1+11x+14x^2+142x^3+41x^4-81x^5+172x^6-40x^7-20x^8+16x^9)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172213

/-- `ogf((1+11x+14x^2+142x^3+41x^4-81x^5+172x^6-40x^7-20x^8+16x^9)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P5274081745479331384.Spec : Prop :=
  ∀ n, P5274081745479331384.a n = A172213 (n + 1)

theorem P5274081745479331384.correct : P5274081745479331384.Spec := by
  intro n
  simp only [A172213, Nat.add_sub_cancel]

end A172213

/-! ## A172213.P9227148519315404427

`A390160(A141214(n+1))`
-/

namespace A172213.P9227148519315404427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390160 (A141214 (n + 1)).toNat

end

end A172213.P9227148519315404427

namespace A172213

/-- `A390160(A141214(n+1))` -/
def P9227148519315404427.Spec : Prop :=
  ∀ n, P9227148519315404427.a n = A172213 (n + 1)

end A172213

/-!
# A172214: Number of ways to place 5 nonattacking knights on a 5 X n board.

The programs for A172214, there is no canonical definition to state claims against.
-/

/-! ## A172214.P3215628033415678760

`A390160(A141214(n+2)-1)`
-/

namespace A172214.P3215628033415678760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390160 (A141214 (n + 2) - 1).toNat

end

end A172214.P3215628033415678760

/-!
# A172215: Number of ways to place 6 nonattacking knights on a 6 X n board.

The programs for A172215, there is no canonical definition to state claims against.
-/

/-! ## A172215.P4693846866345671791

`A390160(A141214(n+3)-2)`
-/

namespace A172215.P4693846866345671791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390160 (A141214 (n + 3) - 2).toNat

end

end A172215.P4693846866345671791

/-!
# A172216: Smallest k such that sum of digits of prime(n)^k is prime.

The programs for A172216, there is no canonical definition to state claims against.
-/

/-! ## A172216.P13179430340927165479

`A172035(n+1)^A001221(A001222(A007605(n+1)))`
-/

namespace A172216.P13179430340927165479
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A172035 (n + 1) : ℚ) ^ (A001221 (A001222 (A007605 (n + 1)).toNat).toNat : ℤ)

end

end A172216.P13179430340927165479

/-!
# A172217: Number of ways to place 7 nonattacking knights on a 7 X n board.

The programs for A172217, there is no canonical definition to state claims against.
-/

/-! ## A172217.P10374017716883650260

`A390160(A141214(n+4)-3)`
-/

namespace A172217.P10374017716883650260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390160 (A141214 (n + 4) - 3).toNat

end

end A172217.P10374017716883650260

/-!
# A172218: Number of ways to place 3 nonattacking nightriders on a 3 X n board.

The programs for A172218, the canonical program `A172218.P2063317452921297133` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172218 has offset 1).

The definition of A172218 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172218.P2063317452921297133

`ogf((1+8x-6x^2+24x^3-18x^4+24x^5-6x^6-4x^7+6x^8-4x^9+2x^10)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172218

/-- `ogf((1+8x-6x^2+24x^3-18x^4+24x^5-6x^6-4x^7+6x^8-4x^9+2x^10)/(1-4x+6x^2-4x^3+x^4))` -/
def P2063317452921297133.Spec : Prop :=
  ∀ n, P2063317452921297133.a n = A172218 (n + 1)

theorem P2063317452921297133.correct : P2063317452921297133.Spec := by
  intro n
  simp only [A172218, Nat.add_sub_cancel]

end A172218

/-!
# A172219: Number of ways to place 4 nonattacking nightriders on a 4 X n board.

The programs for A172219, the canonical program `A172219.P11532086687705731135` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172219 has offset 1).

The definition of A172219 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172219.P11532086687705731135

`ogf((1+11x+14x^2+142x^3-249x^4+489x^5-517x^6+603x^7-207x^8-303x^9+526x^10-466x^11+364x^12-272x^13+162x^14-26x^15-30x^16+22x^17-14x^18+10x^19-6x^20+2x^21)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172219

/-- `ogf((1+11x+14x^2+142x^3-249x^4+489x^5-517x^6+603x^7-207x^8-303x^9+526x^10-466x^11+364x^12-272x^13+162x^14-26x^15-30x^16+22x^17-14x^18+10x^19-6x^20+2x^21)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P11532086687705731135.Spec : Prop :=
  ∀ n, P11532086687705731135.a n = A172219 (n + 1)

theorem P11532086687705731135.correct : P11532086687705731135.Spec := by
  intro n
  simp only [A172219, Nat.add_sub_cancel]

end A172219

/-!
# A172221: Number of ways to place 3 nonattacking zebras on a 3 X n board.

The programs for A172221, the canonical program `A172221.P154015306130458295` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172221 has offset 1).

The definition of A172221 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172221.P154015306130458295

`ogf((1+16x+10x^2-20x^3+28x^4-8x^5+2x^6-4x^7+2x^8)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172221

/-- `ogf((1+16x+10x^2-20x^3+28x^4-8x^5+2x^6-4x^7+2x^8)/(1-4x+6x^2-4x^3+x^4))` -/
def P154015306130458295.Spec : Prop :=
  ∀ n, P154015306130458295.a n = A172221 (n + 1)

theorem P154015306130458295.correct : P154015306130458295.Spec := by
  intro n
  simp only [A172221, Nat.add_sub_cancel]

end A172221

/-!
# A172222: Number of ways to place 4 nonattacking zebras on a 4 X n board.

The programs for A172222, the canonical program `A172222.P17474866724053739108` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172222 has offset 1).

The definition of A172222 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172222.P17474866724053739108

`ogf((1+65x+66x^2-172x^3+473x^4-195x^5+2x^6-88x^7+160x^8-52x^9-2x^10-6x^11+4x^12)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172222

/-- `ogf((1+65x+66x^2-172x^3+473x^4-195x^5+2x^6-88x^7+160x^8-52x^9-2x^10-6x^11+4x^12)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P17474866724053739108.Spec : Prop :=
  ∀ n, P17474866724053739108.a n = A172222 (n + 1)

theorem P17474866724053739108.correct : P17474866724053739108.Spec := by
  intro n
  simp only [A172222, Nat.add_sub_cancel]

end A172222

/-!
# A172225: Number of ways to place 2 nonattacking wazirs on an n X n board.

The programs for A172225, the canonical program `A172225.P14284643973012744032` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172225 has offset 1).

The definition of A172225 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172225.P10476482312477102946

`ogf((2x+14x^2-4x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A172225.P10476482312477102946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 14, -4] [1, -5, 10, -10, 5, -1] n

end

end A172225.P10476482312477102946

namespace A172225

/-- `ogf((2x+14x^2-4x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P10476482312477102946.Spec : Prop :=
  ∀ n, P10476482312477102946.a n = A172225 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10476482312477102946.correct : P10476482312477102946.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A172225, Nat.add_sub_cancel, A172225.P10476482312477102946.a, A172225.P14284643973012744032.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A172225

/-! ## A172225.P17701635663558347851

`(n+1)*n*((n+1)²+n+1-4)/2`
-/

namespace A172225.P17701635663558347851
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * n : ℤ) * (((n + 1) ^ 2 + (n + 1) : ℤ) - 4) : ℚ) / 2

end

end A172225.P17701635663558347851

namespace A172225

/-- `(n+1)*n*((n+1)²+n+1-4)/2` -/
def P17701635663558347851.Spec : Prop :=
  ∀ n, P17701635663558347851.a n = (A172225 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17701635663558347851.correct : P17701635663558347851.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A172225, Nat.add_sub_cancel, A172225.P17701635663558347851.a, A172225.P14284643973012744032.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A172225, Nat.add_sub_cancel, A172225.P17701635663558347851.a, A172225.P14284643973012744032.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A172225

/-! ## A172225.P14284643973012744032

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=24, a(3)=96, a(4)=260`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172225

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P14284643973012744032.Spec : Prop :=
  ∀ n, P14284643973012744032.a n = A172225 (n + 1)

theorem P14284643973012744032.correct : P14284643973012744032.Spec := by
  intro n
  simp only [A172225, Nat.add_sub_cancel]

end A172225

/-! ## A172225.P2510082016623850689

`2*A239352(n+1)`
-/

namespace A172225.P2510082016623850689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A239352 (n + 1)

end

end A172225.P2510082016623850689

namespace A172225

/-- `2*A239352(n+1)` -/
def P2510082016623850689.Spec : Prop :=
  ∀ n, P2510082016623850689.a n = A172225 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2510082016623850689.correct : P2510082016623850689.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172225] [A172225.P2510082016623850689.a, A172225.P14284643973012744032.a] [A239352, A239352.P15369118161266783106.a]

end A172225

/-! ## A172225.P5953841982101720272

`C((n+2)*n, 2)-n²`
-/

namespace A172225.P5953841982101720272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((n + 2) * n) 2 : ℤ) - (n ^ 2 : ℤ)

end

end A172225.P5953841982101720272

namespace A172225

/-- `C((n+2)*n, 2)-n²` -/
def P5953841982101720272.Spec : Prop :=
  ∀ n, P5953841982101720272.a n = A172225 (n + 1)

end A172225

/-! ## A172225.P1786236030735001758

`2*n+(n-1)*n*C(n+3, 2)`
-/

namespace A172225.P1786236030735001758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) + ((n : ℤ) - 1) * (n * Nat.choose (n + 3) 2 : ℤ)

end

end A172225.P1786236030735001758

namespace A172225

/-- `2*n+(n-1)*n*C(n+3, 2)` -/
def P1786236030735001758.Spec : Prop :=
  ∀ n, P1786236030735001758.a n = A172225 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1786236030735001758.correct : P1786236030735001758.Spec := by
  sequence_tactic Tactics.keepers_merged [A172225] [A172225.P1786236030735001758.a, A172225.P14284643973012744032.a] []

end A172225

/-! ## A172225.P16943613768553767996

`(n+2)*(n+3)*C(n, 2)+2*n`
-/

namespace A172225.P16943613768553767996
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * ((n + 3) * Nat.choose n 2) + 2 * n

end

end A172225.P16943613768553767996

namespace A172225

/-- `(n+2)*(n+3)*C(n, 2)+2*n` -/
def P16943613768553767996.Spec : Prop :=
  ∀ n, (P16943613768553767996.a n : ℤ) = A172225 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16943613768553767996.correct : P16943613768553767996.Spec := by
  sequence_tactic Tactics.keepers_merged [A172225] [A172225.P16943613768553767996.a, A172225.P14284643973012744032.a] []

end A172225

/-! ## A172225.P16180955795245462939

`(n+1)*A256857(n)`
-/

namespace A172225.P16180955795245462939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A256857 n

end

end A172225.P16180955795245462939

namespace A172225

/-- `(n+1)*A256857(n)` -/
def P16180955795245462939.Spec : Prop :=
  ∀ n, P16180955795245462939.a n = A172225 (n + 1)

end A172225

/-! ## A172225.P8511889536453707539

`n*(A393231(n+1)-1)`
-/

namespace A172225.P8511889536453707539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A393231 (n + 1) - 1)

end

end A172225.P8511889536453707539

namespace A172225

/-- `n*(A393231(n+1)-1)` -/
def P8511889536453707539.Spec : Prop :=
  ∀ n, P8511889536453707539.a n = A172225 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8511889536453707539.correct : P8511889536453707539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172225] [A172225.P8511889536453707539.a, A172225.P14284643973012744032.a] [A393231, A393231.P17955154013371398717.a]

end A172225

/-! ## A172225.P1779681170545421646

`A201243(n+1)-2*n`
-/

namespace A172225.P1779681170545421646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201243 (n + 1) - (2 * n : ℤ)

end

end A172225.P1779681170545421646

namespace A172225

/-- `A201243(n+1)-2*n` -/
def P1779681170545421646.Spec : Prop :=
  ∀ n, P1779681170545421646.a n = A172225 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1779681170545421646.correct : P1779681170545421646.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172225] [A172225.P1779681170545421646.a, A172225.P14284643973012744032.a] [A201243, A201243.P7871613985086963161.a]

end A172225

/-! ## A172225.P13439140352178267470

`n*(A077414(n+1)-(n+1))`
-/

namespace A172225.P13439140352178267470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A077414 (n + 1) - (n + 1 : ℤ))

end

end A172225.P13439140352178267470

namespace A172225

/-- `n*(A077414(n+1)-(n+1))` -/
def P13439140352178267470.Spec : Prop :=
  ∀ n, P13439140352178267470.a n = A172225 (n + 1)

end A172225

/-! ## A172225.P92560906084227891

`(n-1)*A127736(n+1)+n+1`
-/

namespace A172225.P92560906084227891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A127736 (n + 1) + (n + 1 : ℤ)

end

end A172225.P92560906084227891

namespace A172225

/-- `(n-1)*A127736(n+1)+n+1` -/
def P92560906084227891.Spec : Prop :=
  ∀ n, P92560906084227891.a n = A172225 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P92560906084227891.correct : P92560906084227891.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172225] [A172225.P92560906084227891.a, A172225.P14284643973012744032.a] [A127736, A127736.P1544195889050059924.a]

end A172225

/-! ## A172225.P17488832095150435931

`A037270(n)+A007588(n)`
-/

namespace A172225.P17488832095150435931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037270 n + A007588 n

end

end A172225.P17488832095150435931

namespace A172225

/-- `A037270(n)+A007588(n)` -/
def P17488832095150435931.Spec : Prop :=
  ∀ n, P17488832095150435931.a n = A172225 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17488832095150435931.correct : P17488832095150435931.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172225] [A172225.P17488832095150435931.a, A172225.P14284643973012744032.a] [A007588, A007588.P13302891266756921093.a, A037270, A037270.P2151832567254615611.a]

end A172225

/-! ## A172225.P3683457417065074206

`A103220(n)+A007585(n)`
-/

namespace A172225.P3683457417065074206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103220 n + A007585 n

end

end A172225.P3683457417065074206

namespace A172225

/-- `A103220(n)+A007585(n)` -/
def P3683457417065074206.Spec : Prop :=
  ∀ n, P3683457417065074206.a n = A172225 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3683457417065074206.correct : P3683457417065074206.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172225] [A172225.P3683457417065074206.a, A172225.P14284643973012744032.a] [A007585, A007585.P2735823859502521581.a, A103220, A103220.P7853158673666629718.a]

end A172225

/-! ## A172225.P7451402118498382871

`A100855(n)+A063522(n)`
-/

namespace A172225.P7451402118498382871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100855 n + A063522 n

end

end A172225.P7451402118498382871

namespace A172225

/-- `A100855(n)+A063522(n)` -/
def P7451402118498382871.Spec : Prop :=
  ∀ n, P7451402118498382871.a n = A172225 (n + 1)

end A172225

/-! ## A172225.P2339611085686338227

`A172073(n)+A027441(n)`
-/

namespace A172225.P2339611085686338227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172073 n + A027441 n

end

end A172225.P2339611085686338227

namespace A172225

/-- `A172073(n)+A027441(n)` -/
def P2339611085686338227.Spec : Prop :=
  ∀ n, P2339611085686338227.a n = A172225 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2339611085686338227.correct : P2339611085686338227.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172225] [A172225.P2339611085686338227.a, A172225.P14284643973012744032.a] [A027441, A027441.P15301790606305427808.a, A172073, A172073.P11123203697136420528.a]

end A172225

/-! ## A172225.P16291240978840417102

`A212560(n)+A007587(n)`
-/

namespace A172225.P16291240978840417102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212560 n + A007587 n

end

end A172225.P16291240978840417102

namespace A172225

/-- `A212560(n)+A007587(n)` -/
def P16291240978840417102.Spec : Prop :=
  ∀ n, P16291240978840417102.a n = A172225 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16291240978840417102.correct : P16291240978840417102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172225] [A172225.P16291240978840417102.a, A172225.P14284643973012744032.a] [A007587, A007587.P15660605891021761356.a, A212560, A212560.P14721854543436764219.a]

end A172225

/-! ## A172225.P6110898028136203806

`A220212(n)+A002413(n)`
-/

namespace A172225.P6110898028136203806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220212 n + A002413 n

end

end A172225.P6110898028136203806

namespace A172225

/-- `A220212(n)+A002413(n)` -/
def P6110898028136203806.Spec : Prop :=
  ∀ n, P6110898028136203806.a n = A172225 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6110898028136203806.correct : P6110898028136203806.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172225] [A172225.P6110898028136203806.a, A172225.P14284643973012744032.a] [A002413, A002413.P712612398417191463.a, A220212, A220212.P12962839179224411176.a]

end A172225

/-! ## A172225.P18035840572839555039

`A237616(n)+A101375(n)`
-/

namespace A172225.P18035840572839555039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237616 n + A101375 n

end

end A172225.P18035840572839555039

namespace A172225

/-- `A237616(n)+A101375(n)` -/
def P18035840572839555039.Spec : Prop :=
  ∀ n, P18035840572839555039.a n = A172225 (n + 1)

end A172225

/-! ## A172225.P7669296241043907920

`A255499(n)+A085490(n)`
-/

namespace A172225.P7669296241043907920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255499 n + A085490 n

end

end A172225.P7669296241043907920

namespace A172225

/-- `A255499(n)+A085490(n)` -/
def P7669296241043907920.Spec : Prop :=
  ∀ n, P7669296241043907920.a n = A172225 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7669296241043907920.correct : P7669296241043907920.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172225] [A172225.P7669296241043907920.a, A172225.P14284643973012744032.a] [A085490, A085490.P10919642999791457831.a, A255499, A255499.P9730518709992422601.a]

end A172225

/-!
# A172226: Number of ways to place 3 nonattacking wazirs on an n X n board.

The programs for A172226, the canonical program `A172226.P16553477729679395242` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172226 has offset 1).

The definition of A172226 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172226.P16553477729679395242

`ogf((22x^2+122x^3+4x^4-44x^5+18x^6-2x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172226

/-- `ogf((22x^2+122x^3+4x^4-44x^5+18x^6-2x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P16553477729679395242.Spec : Prop :=
  ∀ n, P16553477729679395242.a n = A172226 (n + 1)

theorem P16553477729679395242.correct : P16553477729679395242.Spec := by
  intro n
  simp only [A172226, Nat.add_sub_cancel]

end A172226

/-!
# A172228: Number of ways to place 5 nonattacking wazirs on an n X n board.

The programs for A172228, there is no canonical definition to state claims against.
-/

/-! ## A172228.P12341408882297129705

`A014778(A113228(n))%A224446(n)`
-/

namespace A172228.P12341408882297129705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014778 (A113228 n).toNat) (A224446 n)

end

end A172228.P12341408882297129705

/-!
# A172229: Number of ways to place 3 nonattacking wazirs on a 3 X n board.

The programs for A172229, the canonical program `A172229.P7514041131900649653` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172229 has offset 1).

The definition of A172229 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172229.P7514041131900649653

`ogf((2x+14x^2+8x^3+3x^4)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172229

/-- `ogf((2x+14x^2+8x^3+3x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P7514041131900649653.Spec : Prop :=
  ∀ n, P7514041131900649653.a n = A172229 (n + 1)

theorem P7514041131900649653.correct : P7514041131900649653.Spec := by
  intro n
  simp only [A172229, Nat.add_sub_cancel]

end A172229

/-! ## A172229.P5979111685500538455

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=2, a(2)=22, a(3)=84, a(4)=215`
-/

namespace A172229.P5979111685500538455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 22, 84, 215] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A172229.P5979111685500538455

namespace A172229

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P5979111685500538455.Spec : Prop :=
  ∀ n, P5979111685500538455.a n = A172229 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5979111685500538455.correct : P5979111685500538455.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A172229, Nat.add_sub_cancel, A172229.P5979111685500538455.a, A172229.P7514041131900649653.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A172229

/-! ## A172229.P6406971379391401100

`A211613(n)+A060354(n)`
-/

namespace A172229.P6406971379391401100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211613 n + A060354 n

end

end A172229.P6406971379391401100

namespace A172229

/-- `A211613(n)+A060354(n)` -/
def P6406971379391401100.Spec : Prop :=
  ∀ n, P6406971379391401100.a n = A172229 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P6406971379391401100.correct : P6406971379391401100.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A172229, Nat.add_sub_cancel, A172229.P6406971379391401100.a, A172229.P7514041131900649653.a, A060354, A060354.P5541652509067826457.a, A211613, A211613.P8741136128969728567.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 2, 14, 8, 3] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A172229

/-! ## A172229.P10120950594880912980

`A004273(n)+A289721(n)-A005897(n)`
-/

namespace A172229.P10120950594880912980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 n + (A289721 n - A005897 n)

end

end A172229.P10120950594880912980

namespace A172229

/-- `A004273(n)+A289721(n)-A005897(n)` -/
def P10120950594880912980.Spec : Prop :=
  ∀ n, P10120950594880912980.a n = A172229 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10120950594880912980.correct : P10120950594880912980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172229] [A172229.P10120950594880912980.a, A172229.P7514041131900649653.a] [A004273, A004273.P9524693812682207658.a, A005897, A005897.P17448091336519590882.a, A289721, A289721.P8756889637263718007.a]

end A172229

/-! ## A172229.P15857419374919789215

`A054602(A004273(n))-A226451(n)`
-/

namespace A172229.P15857419374919789215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054602 (A004273 n).toNat - A226451 n

end

end A172229.P15857419374919789215

namespace A172229

/-- `A054602(A004273(n))-A226451(n)` -/
def P15857419374919789215.Spec : Prop :=
  ∀ n, P15857419374919789215.a n = A172229 (n + 1)

end A172229

/-! ## A172229.P11487196545536263987

`record[A106617(n)]+A289721(n)-A005897(n)`
-/

namespace A172229.P11487196545536263987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106617 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (A289721 n - A005897 n)

end

end A172229.P11487196545536263987

namespace A172229

/-- `record[A106617(n)]+A289721(n)-A005897(n)` -/
def P11487196545536263987.Spec : Prop :=
  ∀ n, P11487196545536263987.a n = A172229 (n + 1)

end A172229

/-! ## A172229.P17418718583623629854

`A014681(2*n)+A289721(n)-A005897(n)`
-/

namespace A172229.P17418718583623629854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (2 * n) + (A289721 n - A005897 n)

end

end A172229.P17418718583623629854

namespace A172229

/-- `A014681(2*n)+A289721(n)-A005897(n)` -/
def P17418718583623629854.Spec : Prop :=
  ∀ n, P17418718583623629854.a n = A172229 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17418718583623629854.correct : P17418718583623629854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172229] [A172229.P17418718583623629854.a, A172229.P7514041131900649653.a] [A005897, A005897.P17448091336519590882.a, A014681, A014681.P5993139036264792398.a, A289721, A289721.P8756889637263718007.a]

end A172229

/-! ## A172229.P11127837149955222439

`A000096(A000567(n))/A028310(n)`
-/

namespace A172229.P11127837149955222439
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000096 (A000567 n).toNat : ℚ) / (A028310 n : ℚ)

end

end A172229.P11127837149955222439

namespace A172229

/-- `A000096(A000567(n))/A028310(n)` -/
def P11127837149955222439.Spec : Prop :=
  ∀ n, P11127837149955222439.a n = (A172229 (n + 1) : ℚ)

end A172229

/-! ## A172229.P7577644020640990997

`A028552(A000567(n))/A004277(n)`
-/

namespace A172229.P7577644020640990997
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028552 (A000567 n).toNat : ℚ) / (A004277 n : ℚ)

end

end A172229.P7577644020640990997

namespace A172229

/-- `A028552(A000567(n))/A004277(n)` -/
def P7577644020640990997.Spec : Prop :=
  ∀ n, P7577644020640990997.a n = (A172229 (n + 1) : ℚ)

end A172229

/-! ## A172229.P10510217043566389833

`A000096(A000567(n))/A007318(A000124(n))`
-/

namespace A172229.P10510217043566389833
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000096 (A000567 n).toNat : ℚ) / (A007318 (A000124 n).toNat : ℚ)

end

end A172229.P10510217043566389833

namespace A172229

/-- `A000096(A000567(n))/A007318(A000124(n))` -/
def P10510217043566389833.Spec : Prop :=
  ∀ n, P10510217043566389833.a n = (A172229 (n + 1) : ℚ)

end A172229

/-!
# A172230: Number of ways to place 4 nonattacking wazirs on a 4 X n board.

The programs for A172230, the canonical program `A172230.P3098049941851407846` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172230 has offset 1).

The definition of A172230 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172230.P3098049941851407846

`ogf((2x+51x^2+120x^3+67x^4+12x^5+4x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172230

/-- `ogf((2x+51x^2+120x^3+67x^4+12x^5+4x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P3098049941851407846.Spec : Prop :=
  ∀ n, P3098049941851407846.a n = A172230 (n + 1)

theorem P3098049941851407846.correct : P3098049941851407846.Spec := by
  intro n
  simp only [A172230, Nat.add_sub_cancel]

end A172230

/-! ## A172230.P10064699831176446911

`A390159(A141214(n+1))`
-/

namespace A172230.P10064699831176446911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390159 (A141214 (n + 1)).toNat

end

end A172230.P10064699831176446911

namespace A172230

/-- `A390159(A141214(n+1))` -/
def P10064699831176446911.Spec : Prop :=
  ∀ n, P10064699831176446911.a n = A172230 (n + 1)

end A172230

/-!
# A172231: Number of ways to place 5 nonattacking wazirs on a 5 X n board.

The programs for A172231, there is no canonical definition to state claims against.
-/

/-! ## A172231.P11980618591520968114

`A390159(A055999(n+2)+2)`
-/

namespace A172231.P11980618591520968114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390159 (A055999 (n + 2) + 2).toNat

end

end A172231.P11980618591520968114

/-!
# A172232: Number of ways to place 6 nonattacking wazirs on a 6 X n board.

The programs for A172232, there is no canonical definition to state claims against.
-/

/-! ## A172232.P10356415226797459068

`A390159(A141214(n+3)-2)`
-/

namespace A172232.P10356415226797459068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390159 (A141214 (n + 3) - 2).toNat

end

end A172232.P10356415226797459068

/-!
# A172233: Positive numbers of form 2^m - 2^l - 3*2^k, m>l>k>=0.

The programs for A172233, there is no canonical definition to state claims against.
-/

/-! ## A172233.P10140799645166130839

`eq[0, A037800(A331743(n))]`
-/

namespace A172233.P10140799645166130839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037800 (A331743 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A172233.P10140799645166130839

/-! ## A172233.P3578285575200304575

`eq[0, A037800(A103391(n+1))]`
-/

namespace A172233.P3578285575200304575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037800 (A103391 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A172233.P3578285575200304575

/-! ## A172233.P6046505898363869829

`eq[1, A125644(A331743(2*n))]`
-/

namespace A172233.P6046505898363869829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125644 (A331743 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A172233.P6046505898363869829

/-! ## A172233.P3052854928499810165

`eq[1, A069010(A103391(2*n+1))]`
-/

namespace A172233.P3052854928499810165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 (A103391 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A172233.P3052854928499810165

/-! ## A172233.P11736029574535006471

`eq[1, A125644(2*A103391(n+1))]`
-/

namespace A172233.P11736029574535006471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125644 (2 * A103391 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A172233.P11736029574535006471

/-! ## A172233.P11644383992364252308

`lt[A069010(2*A103391(n+1)), 2]`
-/

namespace A172233.P11644383992364252308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 (2 * A103391 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A172233.P11644383992364252308

/-! ## A172233.P14646935713585034857

`lt[A069010(lcm(2, A103391(n+1))), 2]`
-/

namespace A172233.P14646935713585034857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 (Int.lcm 2 (A103391 (n + 1)))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A172233.P14646935713585034857

/-! ## A172233.P10801025524262169894

`record[A025480(n)/A125644(A331743(n))]`
-/

namespace A172233.P10801025524262169894
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025480 n : ℚ) / (A125644 (A331743 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A172233.P10801025524262169894

/-!
# A172235: n-th partial sum of primes of the form 3*k+1/2+-1/2 minus n-th partial sum of primes of the form 3*m-1.

The programs for A172235, the canonical program `A172235.P14922142282495861337` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172235 has offset 1).

The definition of A172235 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A172113, A172188, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A172235.P14922142282495861337

`A172113(n+1)-A172188(n+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A172235

/-- `A172113(n+1)-A172188(n+1)` -/
def P14922142282495861337.Spec : Prop :=
  ∀ n, P14922142282495861337.a n = A172235 (n + 1)

theorem P14922142282495861337.correct : P14922142282495861337.Spec := by
  intro n
  simp only [A172235, Nat.add_sub_cancel]

end A172235

/-! ## A172235.P5894981768760519122

`∑[p?[or(1, 3*n)]-p?[3*n-1]]`
-/

namespace A172235.P5894981768760519122
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (3 * n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172235.P5894981768760519122

namespace A172235

/-- `∑[p?[or(1, 3*n)]-p?[3*n-1]]` -/
def P5894981768760519122.Spec : Prop :=
  ∀ n, P5894981768760519122.a n = A172235 (n + 1)

end A172235

/-! ## A172235.P13395601221897752352

`∑[A171715(1+n)]`
-/

namespace A172235.P13395601221897752352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171715 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172235.P13395601221897752352

namespace A172235

/-- `∑[A171715(1+n)]` -/
def P13395601221897752352.Spec : Prop :=
  ∀ n, P13395601221897752352.a n = A172235 (n + 1)

end A172235

/-! ## A172235.P18192152406179602486

`∑[A007645(n+1)-A003627(n+1)]`
-/

namespace A172235.P18192152406179602486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007645 (n + 1) - A003627 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172235.P18192152406179602486

namespace A172235

/-- `∑[A007645(n+1)-A003627(n+1)]` -/
def P18192152406179602486.Spec : Prop :=
  ∀ n, P18192152406179602486.a n = A172235 (n + 1)

end A172235

/-! ## A172235.P17123399691838567329

`∑[A007645(n+1)-(3*A088879(n+1)+5)]`
-/

namespace A172235.P17123399691838567329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007645 (n + 1) - (3 * A088879 (n + 1) + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172235.P17123399691838567329

namespace A172235

/-- `∑[A007645(n+1)-(3*A088879(n+1)+5)]` -/
def P17123399691838567329.Spec : Prop :=
  ∀ n, P17123399691838567329.a n = A172235 (n + 1)

end A172235

/-! ## A172235.P11590495514748855320

`∑[p?[lcm(3, n)-(n+1)]%p?[3*n-1]]`
-/

namespace A172235.P11590495514748855320
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 3 n : ℤ) - (n + 1 : ℤ)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)) (f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172235.P11590495514748855320

namespace A172235

/-- `∑[p?[lcm(3, n)-(n+1)]%p?[3*n-1]]` -/
def P11590495514748855320.Spec : Prop :=
  ∀ n, P11590495514748855320.a n = A172235 (n + 1)

end A172235

/-! ## A172235.P4456359935179798532

`∑[p?[floor(3*n/2)]-p?[3*n-1]]`
-/

namespace A172235.P4456359935179798532
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * ((n : ℚ) / 2)⌋

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) - f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172235.P4456359935179798532

namespace A172235

/-- `∑[p?[floor(3*n/2)]-p?[3*n-1]]` -/
def P4456359935179798532.Spec : Prop :=
  ∀ n, P4456359935179798532.a n = A172235 (n + 1)

end A172235

/-! ## A172235.P367238133467912607

`∑[record[A006530(9*n+3)]-p?[3*n-1]]`
-/

namespace A172235.P367238133467912607
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (9 * n + 3)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) - f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172235.P367238133467912607

namespace A172235

/-- `∑[record[A006530(9*n+3)]-p?[3*n-1]]` -/
def P367238133467912607.Spec : Prop :=
  ∀ n, P367238133467912607.a n = A172235 (n + 1)

end A172235

/-!
# A172236: Array A(n,k) = n*A(n,k-1) + A(n,k-2) read by upward antidiagonals, starting A(n,0) = 0, A(n,1) = 1.

The programs for A172236, there is no canonical definition to state claims against.
-/

/-! ## A172236.P13612326568682342308

`A157103(A038722(n+1)-A010054(n))-A010054(n)`
-/

namespace A172236.P13612326568682342308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157103 (A038722 (n + 1) - A010054 n).toNat - A010054 n

end

end A172236.P13612326568682342308

/-! ## A172236.P5236715948829304378

`A352361(comp[C(n, 2)]-1)`
-/

namespace A172236.P5236715948829304378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352361 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n - 1)

end

end A172236.P5236715948829304378

/-! ## A172236.P9623478810502362225

`A157103(A038722(n+1))-A010054(n)`
-/

namespace A172236.P9623478810502362225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157103 (A038722 (n + 1)).toNat - A010054 n

end

end A172236.P9623478810502362225

/-! ## A172236.P1499533676736233165

`A157103(A038722(n+1))-char[A000217(n)]`
-/

namespace A172236.P1499533676736233165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157103 (A038722 (n + 1)).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A172236.P1499533676736233165

/-! ## A172236.P12213299787020469182

`A157103(A038722(n+1))-char[A008795(n)]`
-/

namespace A172236.P12213299787020469182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008795 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157103 (A038722 (n + 1)).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A172236.P12213299787020469182

/-! ## A172236.P13114947797339475821

`A157103(A038722(n+1))-char[A057944(n)]`
-/

namespace A172236.P13114947797339475821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057944 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157103 (A038722 (n + 1)).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A172236.P13114947797339475821

/-! ## A172236.P4156154693189700264

`A157103(A038722(n+1))-A000007(A002262(n))`
-/

namespace A172236.P4156154693189700264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157103 (A038722 (n + 1)).toNat - A000007 (A002262 n).toNat

end

end A172236.P4156154693189700264

/-! ## A172236.P14724671006563305604

`A001221(A059268(n))*A157103(A038722(n+1))`
-/

namespace A172236.P14724671006563305604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A059268 n).toNat * A157103 (A038722 (n + 1)).toNat

end

end A172236.P14724671006563305604

/-! ## A172236.P7181242413554483637

`A157103(A038722(n+1))-A000007(A136431(n))`
-/

namespace A172236.P7181242413554483637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157103 (A038722 (n + 1)).toNat - A000007 (A136431 n).toNat

end

end A172236.P7181242413554483637

/-!
# A172237: T(n,k) = T(n-1,k) + k*T(n-2,k) for k >= 1 and n >= 3 with T(0,k) = 0 and T(1,k) = T(2,k) = 1 for all k >= 1; array T(n,k), read by descending antidiagonals, with n >= 0 and k >= 1.

The programs for A172237, there is no canonical definition to state claims against.
-/

/-! ## A172237.P2118541782361469748

`A083856(comp[∑[n-1]])`
-/

namespace A172237.P2118541782361469748
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083856 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A172237.P2118541782361469748

/-! ## A172237.P1019951702971567366

`A060959(A099375(n)+1+n)`
-/

namespace A172237.P1019951702971567366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060959 (A099375 n + 1 + (n : ℤ)).toNat

end

end A172237.P1019951702971567366

/-! ## A172237.P7866825769917282440

`A287866(A209766(n+1))`
-/

namespace A172237.P7866825769917282440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287866 (A209766 (n + 1)).toNat

end

end A172237.P7866825769917282440

/-! ## A172237.P13702852270707584405

`A109038(A395363(n+1))`
-/

namespace A172237.P13702852270707584405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109038 (A395363 (n + 1)).toNat

end

end A172237.P13702852270707584405

/-! ## A172237.P15557028000676201239

`A127322(A137593(n+1))`
-/

namespace A172237.P15557028000676201239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127322 (A137593 (n + 1)).toNat

end

end A172237.P15557028000676201239

/-!
# A172238: Primes p such that either p+5/2+-3/2 is prime.

The programs for A172238, there is no canonical definition to state claims against.
-/

/-! ## A172238.P11022877180027558173

`A067830(n+1)-A255176(n)`
-/

namespace A172238.P11022877180027558173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067830 (n + 1) - A255176 n

end

end A172238.P11022877180027558173

/-! ## A172238.P13949436166490824038

`∪[A007352(n+1), A015913(n+1)]`
-/

namespace A172238.P13949436166490824038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007352 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015913 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A172238.P13949436166490824038

/-! ## A172238.P15610420669467659787

`p?[abs(2-A040976(n+1))]`
-/

namespace A172238.P15610420669467659787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A040976 (n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172238.P15610420669467659787

/-! ## A172238.P4282113344561082064

`p?[A145025(n+1)-2]`
-/

namespace A172238.P4282113344561082064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145025 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172238.P4282113344561082064

/-! ## A172238.P9072245561336930440

`∩[A000040(n+1), A145025(n+1)-2]`
-/

namespace A172238.P9072245561336930440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145025 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172238.P9072245561336930440

/-! ## A172238.P5026447844108678209

`p?[∑[A290496(n+3)]]`
-/

namespace A172238.P5026447844108678209
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290496 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172238.P5026447844108678209

/-! ## A172238.P9735881385684553491

`p?[A001751(n+1)-4]`
-/

namespace A172238.P9735881385684553491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001751 (n + 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172238.P9735881385684553491

/-! ## A172238.P507366325390628687

`p?[∑[A211005(n+3)]]`
-/

namespace A172238.P507366325390628687
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211005 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172238.P507366325390628687

/-! ## A172238.P13297997101725195347

`p?[A173919(n+1)-3]`
-/

namespace A172238.P13297997101725195347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173919 (n + 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172238.P13297997101725195347

/-! ## A172238.P1298542038230471839

`∩[A045331(n+1), A124589(n+1)]`
-/

namespace A172238.P1298542038230471839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045331 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172238.P1298542038230471839

/-! ## A172238.P13197480769897976890

`∩[A057128(n+1), A124589(n+1)]`
-/

namespace A172238.P13197480769897976890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057128 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172238.P13197480769897976890

/-! ## A172238.P12971543750104875966

`∩[A097503(n+1), A124589(n+1)]`
-/

namespace A172238.P12971543750104875966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097503 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172238.P12971543750104875966

/-! ## A172238.P12653872751677656028

`∩[A100764(n+1), A124589(n+1)]`
-/

namespace A172238.P12653872751677656028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100764 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172238.P12653872751677656028

/-! ## A172238.P14585087024399296350

`∩[A035246(n+1), A124589(n+1)]`
-/

namespace A172238.P14585087024399296350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035246 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172238.P14585087024399296350

/-! ## A172238.P7372291203189513617

`∩[A047245(n+1), A124589(n+1)]`
-/

namespace A172238.P7372291203189513617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047245 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172238.P7372291203189513617

/-! ## A172238.P18082860545247481497

`∩[A124589(n+1), A225837(n+1)]`
-/

namespace A172238.P18082860545247481497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124589 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225837 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172238.P18082860545247481497

/-! ## A172238.P2738300468212986155

`p?[A030173(n+1)-2]`
-/

namespace A172238.P2738300468212986155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030173 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172238.P2738300468212986155

/-! ## A172238.P12346838499728014366

`∩[A047227(n+1), A124589(n+1)]`
-/

namespace A172238.P12346838499728014366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047227 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172238.P12346838499728014366

/-! ## A172238.P2621216635955530636

`∩[A047246(n+1), A124589(n+1)]`
-/

namespace A172238.P2621216635955530636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047246 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172238.P2621216635955530636

/-! ## A172238.P9415576072535077901

`p?[n-A204897(n+1)]`
-/

namespace A172238.P9415576072535077901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A204897 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172238.P9415576072535077901

/-!
# A172239: Partial sums of primorial primes A018239.

The programs for A172239, there is no canonical definition to state claims against.
-/

/-! ## A172239.P2785691859844551805

`∑[record[A051342(n)]]`
-/

namespace A172239.P2785691859844551805
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051342 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172239.P2785691859844551805

/-! ## A172239.P5664782914946526446

`∑[A018239(1+n)]`
-/

namespace A172239.P5664782914946526446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018239 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172239.P5664782914946526446

/-! ## A172239.P12449941204202109674

`∑[record[A305400(n)+1]]`
-/

namespace A172239.P12449941204202109674
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305400 n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172239.P12449941204202109674

/-!
# A172240: Odd primes not in A181669.

The programs for A172240, there is no canonical definition to state claims against.
-/

/-! ## A172240.P7654835379019336380

`p?[A005408(comp[A265764(n+1)])]`
-/

namespace A172240.P7654835379019336380
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265764 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172240.P7654835379019336380

/-! ## A172240.P16712856466460914625

`A172260(n)-a(n-1)` with `a(0)=3`
-/

namespace A172240.P16712856466460914625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A172260 n - a (n - 1)

end

end A172240.P16712856466460914625

/-! ## A172240.P13556067146772113191

`p?[A091703(n*A175597(n+1))]`
-/

namespace A172240.P13556067146772113191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091703 ((n : ℤ) * A175597 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172240.P13556067146772113191

/-! ## A172240.P15471579252997706973

`A000040(lt[A341828(3*n+1), A211110(2*(n+2))])`
-/

namespace A172240.P15471579252997706973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341828 (3 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211110 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A172240.P15471579252997706973

/-! ## A172240.P17970858093427691905

`A000040(lt[4, A120251(3*n+5)])`
-/

namespace A172240.P17970858093427691905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120251 (3 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A172240.P17970858093427691905

/-!
# A172241: a(n) = (1/18)*(8^n - (-1)^n - 9).

The programs for A172241, the canonical program `A172241.P4273626215171040764` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172241 has offset 1).

The definition of A172241 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A172241.anchor (n : ℕ) : (A172241 (n + 1) : ℚ) = (1 : ℚ) / 18 * ((8 ^ (n + 1) : ℤ) - (-1) ^ (n + 1) - 9 : ℚ)` in `Proof.A172.A172241`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172241.P13491974376111843262

`ogf((3x+4x^2)/(1-8x-x^2+8x^3))`
-/

namespace A172241.P13491974376111843262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 4] [1, -8, -1, 8] n

end

end A172241.P13491974376111843262

namespace A172241

/-- `ogf((3x+4x^2)/(1-8x-x^2+8x^3))` -/
def P13491974376111843262.Spec : Prop :=
  ∀ n, P13491974376111843262.a n = A172241 (n + 1)

end A172241

/-! ## A172241.P13890936749934988120

`(8^(n+1)-(-1)^(n+1)-9)/18`
-/

namespace A172241.P13890936749934988120
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 ^ (n + 1) : ℤ) - (-1) ^ (n + 1) - 9 : ℚ) / 18

end

end A172241.P13890936749934988120

namespace A172241

/-- `(8^(n+1)-(-1)^(n+1)-9)/18` -/
def P13890936749934988120.Spec : Prop :=
  ∀ n, P13890936749934988120.a n = (A172241 (n + 1) : ℚ)

end A172241

/-! ## A172241.P4273626215171040764

`1/18*(8^(n+1)-(-1)^(n+1)-9)`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172241

/-- `1/18*(8^(n+1)-(-1)^(n+1)-9)` -/
def P4273626215171040764.Spec : Prop :=
  ∀ n, P4273626215171040764.a n = (A172241 (n + 1) : ℚ)

end A172241

/-! ## A172241.P3513086519393238706

`record[and(1-n%3, floor((sqrt(2)^n/3)²))]`
-/

namespace A172241.P3513086519393238706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (1 - ((n % 3 : ℕ) : ℤ)) ⌊(Real.sqrt (2 : ℝ) ^ n / 3) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A172241.P3513086519393238706

namespace A172241

/-- `record[and(1-n%3, floor((sqrt(2)^n/3)²))]` -/
def P3513086519393238706.Spec : Prop :=
  ∀ n, P3513086519393238706.a n = A172241 (n + 1)

end A172241

/-! ## A172241.P4615532144047327409

`A153234(2+n*3)`
-/

namespace A172241.P4615532144047327409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153234 (2 + n * 3)

end

end A172241.P4615532144047327409

namespace A172241

/-- `A153234(2+n*3)` -/
def P4615532144047327409.Spec : Prop :=
  ∀ n, P4615532144047327409.a n = A172241 (n + 1)

end A172241

/-! ## A172241.P4688649045874564146

`record[A153234(A014682(n))]`
-/

namespace A172241.P4688649045874564146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153234 (A014682 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A172241.P4688649045874564146

namespace A172241

/-- `record[A153234(A014682(n))]` -/
def P4688649045874564146.Spec : Prop :=
  ∀ n, P4688649045874564146.a n = A172241 (n + 1)

end A172241

/-! ## A172241.P14172902341828888338

`A172143(A077043(n+1))`
-/

namespace A172241.P14172902341828888338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172143 (A077043 (n + 1)).toNat

end

end A172241.P14172902341828888338

namespace A172241

/-- `A172143(A077043(n+1))` -/
def P14172902341828888338.Spec : Prop :=
  ∀ n, P14172902341828888338.a n = A172241 (n + 1)

end A172241

/-! ## A172241.P13359782699216951705

`A113405(3*n+2)-Δ[A008619(n)]`
-/

namespace A172241.P13359782699216951705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113405 (3 * n + 2) - (f1 (n + 1) - f1 n)

end

end A172241.P13359782699216951705

namespace A172241

/-- `A113405(3*n+2)-Δ[A008619(n)]` -/
def P13359782699216951705.Spec : Prop :=
  ∀ n, P13359782699216951705.a n = A172241 (n + 1)

end A172241

/-! ## A172241.P12769867510547461187

`A039305(n+1)/3-1`
-/

namespace A172241.P12769867510547461187
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A039305 (n + 1) : ℚ) / 3 - 1

end

end A172241.P12769867510547461187

namespace A172241

/-- `A039305(n+1)/3-1` -/
def P12769867510547461187.Spec : Prop :=
  ∀ n, P12769867510547461187.a n = (A172241 (n + 1) : ℚ)

end A172241

/-! ## A172241.P5918956995157609416

`record[lcm(floor(2^n/9), A131531(n+1))]`
-/

namespace A172241.P5918956995157609416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ⌊(2 ^ n : ℚ) / 9⌋ (A131531 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A172241.P5918956995157609416

namespace A172241

/-- `record[lcm(floor(2^n/9), A131531(n+1))]` -/
def P5918956995157609416.Spec : Prop :=
  ∀ n, (P5918956995157609416.a n : ℤ) = A172241 (n + 1)

end A172241

/-!
# A172242: Number of 10-D hypercubes in an n-dimensional hypercube.

The programs for A172242, the canonical program `A172242.P11438388179575485062` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172242 has offset 10).

The definition of A172242 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172242.P11438388179575485062

`C(n+10, 10)*2^n`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172242

/-- `C(n+10, 10)*2^n` -/
def P11438388179575485062.Spec : Prop :=
  ∀ n, (P11438388179575485062.a n : ℤ) = A172242 (n + 10)

theorem P11438388179575485062.correct : P11438388179575485062.Spec := by
  intro n
  simp only [A172242, Nat.add_sub_cancel]

end A172242

/-! ## A172242.P11170484863610035292

`∑{#}[n, C(#+10, 10)*C(n+10, #+10)]`
-/

namespace A172242.P11170484863610035292
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (k + 10) 10 * Nat.choose (n + 10) (k + 10)

end

end A172242.P11170484863610035292

namespace A172242

/-- `∑{#}[n, C(#+10, 10)*C(n+10, #+10)]` -/
def P11170484863610035292.Spec : Prop :=
  ∀ n, (P11170484863610035292.a n : ℤ) = A172242 (n + 10)

end A172242

/-! ## A172242.P6657314102158883195

`A038207(C(n+11, 2)+10)`
-/

namespace A172242.P6657314102158883195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038207 (Nat.choose (n + 11) 2 + 10)

end

end A172242.P6657314102158883195

namespace A172242

/-- `A038207(C(n+11, 2)+10)` -/
def P6657314102158883195.Spec : Prop :=
  ∀ n, P6657314102158883195.a n = A172242 (n + 10)

end A172242

/-! ## A172242.P12694802543404623818

`(20/n+2)*a(n-1)` with `a(0)=1`
-/

namespace A172242.P12694802543404623818
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (20 / (n : ℚ) + 2) * a (n - 1)

end

end A172242.P12694802543404623818

namespace A172242

/-- `(20/n+2)*a(n-1)` -/
def P12694802543404623818.Spec : Prop :=
  ∀ n, P12694802543404623818.a n = (A172242 (n + 10) : ℚ)

end A172242

/-! ## A172242.P1197913306233703450

`2^n*A001287(n)`
-/

namespace A172242.P1197913306233703450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A001287 (n + 10)

end

end A172242.P1197913306233703450

namespace A172242

/-- `2^n*A001287(n)` -/
def P1197913306233703450.Spec : Prop :=
  ∀ n, P1197913306233703450.a n = A172242 (n + 10)

/-- Found by the tactic `unfold_references`. -/
theorem P1197913306233703450.correct : P1197913306233703450.Spec := by
  intro n
  simp only [A172242, Nat.add_sub_cancel, A172242.P1197913306233703450.a, A172242.P11438388179575485062.a, A001287, A001287.P7309496825709961420.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A172242

/-! ## A172242.P12017045867759317902

`2^n*∑[A000582(n+9)]`
-/

namespace A172242.P12017045867759317902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000582 (n + 9)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A172242.P12017045867759317902

namespace A172242

/-- `2^n*∑[A000582(n+9)]` -/
def P12017045867759317902.Spec : Prop :=
  ∀ n, P12017045867759317902.a n = A172242 (n + 10)

end A172242

/-! ## A172242.P6217590470486162651

`a(n-1)+A140354(n)+a(n-1)` with `a(0)=1`
-/

namespace A172242.P6217590470486162651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A140354 n + a (n - 1))

end

end A172242.P6217590470486162651

namespace A172242

/-- `a(n-1)+A140354(n)+a(n-1)` -/
def P6217590470486162651.Spec : Prop :=
  ∀ n, P6217590470486162651.a n = A172242 (n + 10)

end A172242

/-! ## A172242.P7335765426575599460

`A001287(n)*A011782(n+1)`
-/

namespace A172242.P7335765426575599460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001287 (n + 10) * A011782 (n + 1)

end

end A172242.P7335765426575599460

namespace A172242

/-- `A001287(n)*A011782(n+1)` -/
def P7335765426575599460.Spec : Prop :=
  ∀ n, P7335765426575599460.a n = A172242 (n + 10)

end A172242

/-! ## A172242.P12792930513831448189

`∑[A000582(n+9)]*A000079(n)`
-/

namespace A172242.P12792930513831448189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000582 (n + 9)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A172242.P12792930513831448189

namespace A172242

/-- `∑[A000582(n+9)]*A000079(n)` -/
def P12792930513831448189.Spec : Prop :=
  ∀ n, P12792930513831448189.a n = A172242 (n + 10)

end A172242

/-! ## A172242.P16889359326395679841

`∑[∑[A000581(n+8)]]*A000079(n)`
-/

namespace A172242.P16889359326395679841
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000581 (n + 8)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A172242.P16889359326395679841

namespace A172242

/-- `∑[∑[A000581(n+8)]]*A000079(n)` -/
def P16889359326395679841.Spec : Prop :=
  ∀ n, P16889359326395679841.a n = A172242 (n + 10)

end A172242

/-! ## A172242.P6337372855558065089

`A001287(n)+A000225(n)*A001287(n)`
-/

namespace A172242.P6337372855558065089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001287 (n + 10) + A000225 n * A001287 (n + 10)

end

end A172242.P6337372855558065089

namespace A172242

/-- `A001287(n)+A000225(n)*A001287(n)` -/
def P6337372855558065089.Spec : Prop :=
  ∀ n, P6337372855558065089.a n = A172242 (n + 10)

/-- Found by the tactic `unfold_references`. -/
theorem P6337372855558065089.correct : P6337372855558065089.Spec := by
  intro n
  simp only [A172242, Nat.add_sub_cancel, A172242.P6337372855558065089.a, A172242.P11438388179575485062.a, A000225, A000225.P6535533121115206393.a, A001287, A001287.P7309496825709961420.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A172242

/-! ## A172242.P7743668528427301283

`∑{#}[n, C(n, #)*A008421(#)]`
-/

namespace A172242.P7743668528427301283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A008421 k

end

end A172242.P7743668528427301283

namespace A172242

/-- `∑{#}[n, C(n, #)*A008421(#)]` -/
def P7743668528427301283.Spec : Prop :=
  ∀ n, P7743668528427301283.a n = A172242 (n + 10)

end A172242

/-! ## A172242.P65065332501879855

`∑{#}[n+1, C(n+1, #)*A099197(#)]`
-/

namespace A172242.P65065332501879855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A099197 k

end

end A172242.P65065332501879855

namespace A172242

/-- `∑{#}[n+1, C(n+1, #)*A099197(#)]` -/
def P65065332501879855.Spec : Prop :=
  ∀ n, P65065332501879855.a n = A172242 (n + 10)

end A172242

/-! ## A172242.P2636275001398458949

`A000079(n)/A000244(n)*A172362(n)`
-/

namespace A172242.P2636275001398458949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) / (A000244 n : ℚ) * (A172362 n : ℚ)

end

end A172242.P2636275001398458949

namespace A172242

/-- `A000079(n)/A000244(n)*A172362(n)` -/
def P2636275001398458949.Spec : Prop :=
  ∀ n, P2636275001398458949.a n = (A172242 (n + 10) : ℚ)

end A172242

/-! ## A172242.P8603970974814345584

`A213352(A002620(n+1))`
-/

namespace A172242.P8603970974814345584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213352 ((A002620 (n + 1)).toNat + 10)

end

end A172242.P8603970974814345584

namespace A172242

/-- `A213352(A002620(n+1))` -/
def P8603970974814345584.Spec : Prop :=
  ∀ n, P8603970974814345584.a n = A172242 (n + 10)

end A172242

/-! ## A172242.P4181502107145296085

`2^n*A007318(A000096(n+9)+11)`
-/

namespace A172242.P4181502107145296085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A007318 (A000096 (n + 9) + 11).toNat

end

end A172242.P4181502107145296085

namespace A172242

/-- `2^n*A007318(A000096(n+9)+11)` -/
def P4181502107145296085.Spec : Prop :=
  ∀ n, P4181502107145296085.a n = A172242 (n + 10)

end A172242

/-! ## A172242.P15077591022030175995

`2^n*A007318(A000124(n+11)-12)`
-/

namespace A172242.P15077591022030175995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A007318 (A000124 (n + 11) - 12).toNat

end

end A172242.P15077591022030175995

namespace A172242

/-- `2^n*A007318(A000124(n+11)-12)` -/
def P15077591022030175995.Spec : Prop :=
  ∀ n, P15077591022030175995.a n = A172242 (n + 10)

end A172242

/-! ## A172242.P4198148734203624998

`2^n*A007318(eq[10, A002262(n)])`
-/

namespace A172242.P4198148734203624998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A007318 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A172242.P4198148734203624998

namespace A172242

/-- `2^n*A007318(eq[10, A002262(n)])` -/
def P4198148734203624998.Spec : Prop :=
  ∀ n, P4198148734203624998.a n = A172242 (n + 10)

end A172242

/-! ## A172242.P14769813925552670591

`A173124(n)/A000244(n)`
-/

namespace A172242.P14769813925552670591
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173124 n : ℚ) / (A000244 n : ℚ)

end

end A172242.P14769813925552670591

namespace A172242

/-- `A173124(n)/A000244(n)` -/
def P14769813925552670591.Spec : Prop :=
  ∀ n, P14769813925552670591.a n = (A172242 (n + 10) : ℚ)

end A172242

/-!
# A172243: Partial sums of A080076.

The programs for A172243, the canonical program `A172243.P11990759366865973725` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172243 has offset 1).

The definition of A172243 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A172243.P11990759366865973725

`∑[A080076(1+n)]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A172243

/-- `∑[A080076(1+n)]` -/
def P11990759366865973725.Spec : Prop :=
  ∀ n, P11990759366865973725.a n = A172243 (n + 1)

theorem P11990759366865973725.correct : P11990759366865973725.Spec := by
  intro n
  simp only [A172243, Nat.add_sub_cancel]

end A172243

/-! ## A172243.P9002333654593705384

`A080076(n+1)+a(n-1)` with `a(0)=3`
-/

namespace A172243.P9002333654593705384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A080076 (n + 1) + a (n - 1)

end

end A172243.P9002333654593705384

namespace A172243

/-- `A080076(n+1)+a(n-1)` -/
def P9002333654593705384.Spec : Prop :=
  ∀ n, P9002333654593705384.a n = A172243 (n + 1)

end A172243

/-! ## A172243.P13299959996944291500

`∑[record[A080076(A133310(n))]]`
-/

namespace A172243.P13299959996944291500
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080076 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172243.P13299959996944291500

namespace A172243

/-- `∑[record[A080076(A133310(n))]]` -/
def P13299959996944291500.Spec : Prop :=
  ∀ n, P13299959996944291500.a n = A172243 (n + 1)

end A172243

/-! ## A172243.P7205515280221363228

`∑[record[A080076(A152271(n))]]`
-/

namespace A172243.P7205515280221363228
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080076 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172243.P7205515280221363228

namespace A172243

/-- `∑[record[A080076(A152271(n))]]` -/
def P7205515280221363228.Spec : Prop :=
  ∀ n, P7205515280221363228.a n = A172243 (n + 1)

end A172243

/-! ## A172243.P1084581956305219785

`∑[p?[A080075(n+1)]]`
-/

namespace A172243.P1084581956305219785
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080075 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172243.P1084581956305219785

namespace A172243

/-- `∑[p?[A080075(n+1)]]` -/
def P1084581956305219785.Spec : Prop :=
  ∀ n, P1084581956305219785.a n = A172243 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1084581956305219785.correct : P1084581956305219785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172243] [A172243.P1084581956305219785.f2, A172243.P1084581956305219785.f1, A172243.P1084581956305219785.a, A172243.P11990759366865973725.f1, A172243.P11990759366865973725.a] [A080075, A080075.P5494454134783611628.a, A080076, A080076.P7647134114525430828.f1, A080076.P7647134114525430828.a, A116882, A116882.P9368181764103357170.f1, A116882.P9368181764103357170.a]

end A172243

/-! ## A172243.P10482053072811904803

`∑[p?[A112714(n+1)+2]]`
-/

namespace A172243.P10482053072811904803
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112714 (n + 1) + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172243.P10482053072811904803

namespace A172243

/-- `∑[p?[A112714(n+1)+2]]` -/
def P10482053072811904803.Spec : Prop :=
  ∀ n, P10482053072811904803.a n = A172243 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10482053072811904803.correct : P10482053072811904803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172243] [A172243.P10482053072811904803.f2, A172243.P10482053072811904803.f1, A172243.P10482053072811904803.a, A172243.P11990759366865973725.f1, A172243.P11990759366865973725.a] [A080076, A080076.P7647134114525430828.f1, A080076.P7647134114525430828.a, A112714, A112714.P4485868673494609304.a, A080075, A080075.P5494454134783611628.a, A116882, A116882.P9368181764103357170.f1, A116882.P9368181764103357170.a]

end A172243

/-! ## A172243.P319104434694927654

`∑[p?[A116882(n+2)+1]]`
-/

namespace A172243.P319104434694927654
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116882 (n + 2) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172243.P319104434694927654

namespace A172243

/-- `∑[p?[A116882(n+2)+1]]` -/
def P319104434694927654.Spec : Prop :=
  ∀ n, P319104434694927654.a n = A172243 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P319104434694927654.correct : P319104434694927654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172243] [A172243.P319104434694927654.f2, A172243.P319104434694927654.f1, A172243.P319104434694927654.a, A172243.P11990759366865973725.f1, A172243.P11990759366865973725.a] [A080076, A080076.P7647134114525430828.f1, A080076.P7647134114525430828.a, A116882, A116882.P9368181764103357170.f1, A116882.P9368181764103357170.a, A080075, A080075.P5494454134783611628.a]

end A172243

/-!
# A172245: a(n) = number of ways of writing n = i+j such that i<=j, gcd(i,j,n)=1, and the values of N(i,j,n) are distinct, where N(i,j,n) = product of distinct prime divisors of i*j*n.

The programs for A172245, there is no canonical definition to state claims against.
-/

/-! ## A172245.P11565231387838767387

`A075167(A208244(2^n))`
-/

namespace A172245.P11565231387838767387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075167 (A208244 (2 ^ n)).toNat

end

end A172245.P11565231387838767387

/-! ## A172245.P18138881807308570413

`A287272(or(A000005(n+1), A186987(n+1)))`
-/

namespace A172245.P18138881807308570413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287272 (Int.lor (A000005 (n + 1)) (A186987 (n + 1))).toNat

end

end A172245.P18138881807308570413

/-! ## A172245.P857196898616723415

`A001221(A002944(A000010(n+1))*A079542(n+1))`
-/

namespace A172245.P857196898616723415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A002944 (A000010 (n + 1)).toNat * A079542 (n + 1)).toNat

end

end A172245.P857196898616723415

/-! ## A172245.P3031751097679733382

`A001222(A001221(2*n+3)*A028257(n+1))`
-/

namespace A172245.P3031751097679733382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A001221 (2 * n + 3) * A028257 (n + 1)).toNat

end

end A172245.P3031751097679733382

/-! ## A172245.P777895084775878865

`A085021(A025619(n+1))`
-/

namespace A172245.P777895084775878865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085021 (A025619 (n + 1)).toNat

end

end A172245.P777895084775878865

/-!
# A172246: Consider all ways of writing n = a + b where a<=b, gcd(a,b,n)=1, and having the same value of the function N(a,b,n) defined as product of the distinct prime divisors of a*b*n. Let w be the list of frequencies of distinct terms N(a, b, n) found among these partitions. If no frequency is more than 1 then a(n) = 0, otherwise a(n) = [the sum of elements of w] - [the number of elements of w] + 1.

The programs for A172246, there is no canonical definition to state claims against.
-/

/-! ## A172246.P10098959824510840191

`A102091(n+1)%A383458(n+1)`
-/

namespace A172246.P10098959824510840191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A102091 (n + 1)) (A383458 (n + 1))

end

end A172246.P10098959824510840191

/-! ## A172246.P9193851462289576620

`lcm(A279387(A033491(n)), A308066(n+1))`
-/

namespace A172246.P9193851462289576620
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A279387 (A033491 n).toNat) (A308066 (n + 1))

end

end A172246.P9193851462289576620

/-! ## A172246.P11777665207954107113

`A001221(C(A308017(n+1), A308066(n+1)))`
-/

namespace A172246.P11777665207954107113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Nat.choose (A308017 (n + 1)).toNat (A308066 (n + 1)).toNat)

end

end A172246.P11777665207954107113

/-! ## A172246.P16010036168181344231

`lcm(A001285(A111636(n)), A308066(n+1))`
-/

namespace A172246.P16010036168181344231
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001285 (A111636 n).toNat) (A308066 (n + 1))

end

end A172246.P16010036168181344231

/-! ## A172246.P2848349885903340831

`A046951(record[A308049(n+1)])*A308066(n+1)`
-/

namespace A172246.P2848349885903340831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308049 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat * A308066 (n + 1)

end

end A172246.P2848349885903340831

/-!
# A172247: Numbers k for which there are at least 2 partitions k = x+y with x<=y and gcd(x,y,k)=1 having the same value N(x,y,n) defined as the product of distinct prime divisors of x*y*n.

The programs for A172247, there is no canonical definition to state claims against.
-/

/-! ## A172247.P224950988506310866

`lt[0, A172246(n+2)]+2`
-/

namespace A172247.P224950988506310866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172246 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2

end

end A172247.P224950988506310866

/-! ## A172247.P13119596449942649731

`lt[0, A172246(A233583(n+1))]`
-/

namespace A172247.P13119596449942649731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172246 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A172247.P13119596449942649731

/-! ## A172247.P8945576929229699997

`2*(lt[A328831(A155212(n²+n)+5), 1]+1)+5`
-/

namespace A172247.P8945576929229699997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328831 (A155212 (n ^ 2 + n) + 5).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) + 5

end

end A172247.P8945576929229699997

/-! ## A172247.P6686037968808739826

`lt[A136522(A238383(n)), A000035(n)]`
-/

namespace A172247.P6686037968808739826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136522 (A238383 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A172247.P6686037968808739826

/-! ## A172247.P10880441455831231659

`lt[A103314(n), A359005(A005708(n))]`
-/

namespace A172247.P10880441455831231659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103314 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359005 (A005708 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A172247.P10880441455831231659

/-!
# A172248: Numbers k such that there do not exist two ways of writing k = a+b with a<=b, gcd(k,a,b)=1, and the same value of N(a,b,k) = product of distinct prime divisors of a*b*k.

The programs for A172248, there is no canonical definition to state claims against.
-/

/-! ## A172248.P15510034425750824278

`comp[A172247(1+n)-2]+2`
-/

namespace A172248.P15510034425750824278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172247 (1 + n) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A172248.P15510034425750824278

/-! ## A172248.P2770124903022392909

`eq[A023022(n+2), A172245(n+2)]+2`
-/

namespace A172248.P2770124903022392909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172245 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A172248.P2770124903022392909

/-! ## A172248.P16310592858850141167

`eq[0, A172246(n+2)]+2`
-/

namespace A172248.P16310592858850141167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172246 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A172248.P16310592858850141167

/-! ## A172248.P17109753283453183186

`record[A020725(n+1)-A172246(n+2)]`
-/

namespace A172248.P17109753283453183186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (n + 1) - A172246 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A172248.P17109753283453183186

/-! ## A172248.P15421387366183637966

`record[A000027(n+2)-A172246(n+2)]`
-/

namespace A172248.P15421387366183637966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 2) - A172246 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A172248.P15421387366183637966

/-! ## A172248.P1646340525872882479

`record[A004526(2*(n+2))-A172246(n+2)]`
-/

namespace A172248.P1646340525872882479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (2 * (n + 2)) - A172246 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A172248.P1646340525872882479

/-! ## A172248.P3613524850667476509

`record[A080513(A005408(n))-A172246(n+2)]`
-/

namespace A172248.P3613524850667476509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 (A005408 n).toNat - A172246 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A172248.P3613524850667476509

/-! ## A172248.P2102445670997749892

`record[A080513(n+1)-A172246(A080513(n+1))]`
-/

namespace A172248.P2102445670997749892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 (n + 1) - A172246 (A080513 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A172248.P2102445670997749892

/-!
# A172249: Triangle, read by rows, given by [0,1/3,-1/3,0,0,0,0,0,0,0,...] DELTA [3,-1/3,1/3,0,0,0,0,0,0,0,...] where DELTA is the operator defined in A084938.

The programs for A172249, the canonical program `A172249.P16456886950629724906` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172249 has offset 0).

The definition of A172249 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172249.P16456886950629724906

`3*T(n-1,k-1)+T(n-2,k-1)-T(row(n)-2, col(n)-2)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172249

/-- `3*T(n-1,k-1)+T(n-2,k-1)-T(row(n)-2, col(n)-2)` -/
def P16456886950629724906.Spec : Prop :=
  ∀ n, P16456886950629724906.a n = A172249 n

theorem P16456886950629724906.correct : P16456886950629724906.Spec := by
  intro n
  simp only [A172249]

end A172249

/-! ## A172249.P2592809316259813556

`2*A210739(n+1)-A210564(n+1)`
-/

namespace A172249.P2592809316259813556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A210739 (n + 1) - A210564 (n + 1)

end

end A172249.P2592809316259813556

namespace A172249

/-- `2*A210739(n+1)-A210564(n+1)` -/
def P2592809316259813556.Spec : Prop :=
  ∀ n, P2592809316259813556.a n = A172249 n

end A172249

/-! ## A172249.P486290641139526201

`A218879(A208918(n+2)+1)-Δ[A209760(n+1)]`
-/

namespace A172249.P486290641139526201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209760 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218879 (A208918 (n + 2) + 1).toNat - (f1 (n + 1) - f1 n)

end

end A172249.P486290641139526201

namespace A172249

/-- `A218879(A208918(n+2)+1)-Δ[A209760(n+1)]` -/
def P486290641139526201.Spec : Prop :=
  ∀ n, P486290641139526201.a n = A172249 n

end A172249

/-! ## A172249.P2438902251716554712

`A108611(7*A210217(n+1))-Δ[A209760(n+1)]`
-/

namespace A172249.P2438902251716554712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209760 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108611 (7 * A210217 (n + 1)).toNat - (f1 (n + 1) - f1 n)

end

end A172249.P2438902251716554712

namespace A172249

/-- `A108611(7*A210217(n+1))-Δ[A209760(n+1)]` -/
def P2438902251716554712.Spec : Prop :=
  ∀ n, P2438902251716554712.a n = A172249 n

end A172249

/-! ## A172249.P3180135804081957157

`A037226(A210223(n+1)^4)-Δ[A209760(n+1)]`
-/

namespace A172249.P3180135804081957157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209760 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037226 (A210223 (n + 1) ^ 4).toNat - (f1 (n + 1) - f1 n)

end

end A172249.P3180135804081957157

namespace A172249

/-- `A037226(A210223(n+1)^4)-Δ[A209760(n+1)]` -/
def P3180135804081957157.Spec : Prop :=
  ∀ n, P3180135804081957157.a n = A172249 n

end A172249

/-!
# A172250: Triangle, read by rows, given by [0,1,-1,0,0,0,0,0,0,0,...] DELTA [1,-1,1,0,0,0,0,0,0,0,...] where DELTA is the operator defined in A084938.

The programs for A172250, the canonical program `A172250.P1240747438925741156` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172250 has offset 0).

The definition of A172250 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172250.P1240747438925741156

`T(n-1,k-1)+T(n-2,k-1)-T(row(n)-2, col(n)-2)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172250

/-- `T(n-1,k-1)+T(n-2,k-1)-T(row(n)-2, col(n)-2)` -/
def P1240747438925741156.Spec : Prop :=
  ∀ n, P1240747438925741156.a n = A172250 n

theorem P1240747438925741156.correct : P1240747438925741156.Spec := by
  intro n
  simp only [A172250]

end A172250

/-! ## A172250.P3028136253061894230

`Δ[A054725(A241953(A028435(n+1)))]`
-/

namespace A172250.P3028136253061894230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054725 (A241953 (A028435 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A172250.P3028136253061894230

namespace A172250

/-- `Δ[A054725(A241953(A028435(n+1)))]` -/
def P3028136253061894230.Spec : Prop :=
  ∀ n, P3028136253061894230.a n = A172250 n

end A172250

/-! ## A172250.P13976537338043987424

`A001221(A110723(n+2))-A241085(n)`
-/

namespace A172250.P13976537338043987424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A110723 (n + 2)).toNat - A241085 n

end

end A172250.P13976537338043987424

namespace A172250

/-- `A001221(A110723(n+2))-A241085(n)` -/
def P13976537338043987424.Spec : Prop :=
  ∀ n, P13976537338043987424.a n = A172250 n

end A172250

/-! ## A172250.P14320832529837644730

`A343633(A068913(2*n+1)^A107286(n))`
-/

namespace A172250.P14320832529837644730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343633 (SequenceMachineLib.roundAway ((A068913 (2 * n + 1) : ℚ) ^ (A107286 n : ℤ))).toNat

end

end A172250.P14320832529837644730

namespace A172250

/-- `A343633(A068913(2*n+1)^A107286(n))` -/
def P14320832529837644730.Spec : Prop :=
  ∀ n, P14320832529837644730.a n = A172250 n

end A172250

/-! ## A172250.P4015628993090485811

`A304362(A028310(n)*A280730(n+1))`
-/

namespace A172250.P4015628993090485811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304362 (A028310 n * A280730 (n + 1)).toNat

end

end A172250.P4015628993090485811

namespace A172250

/-- `A304362(A028310(n)*A280730(n+1))` -/
def P4015628993090485811.Spec : Prop :=
  ∀ n, P4015628993090485811.a n = A172250 n

end A172250

/-!
# A172252: a(n) = 4*2^n - 9.

The programs for A172252, the canonical program `A172252.P507886656103785375` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172252 has offset 1).

The definition of A172252 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*2^(n+1)-9` (program `A172252.P507886656103785375`, by `A172252.P507886656103785375.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172252.P2998249708672176540

`ogf((-1+10x)/(1-3x+2x^2))`
-/

namespace A172252.P2998249708672176540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 10] [1, -3, 2] n

end

end A172252.P2998249708672176540

namespace A172252

/-- `ogf((-1+10x)/(1-3x+2x^2))` -/
def P2998249708672176540.Spec : Prop :=
  ∀ n, P2998249708672176540.a n = A172252 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2998249708672176540.correct : P2998249708672176540.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A172252, Nat.add_sub_cancel, A172252.P2998249708672176540.a, A172252.P507886656103785375.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A172252

/-! ## A172252.P507886656103785375

`4*2^(n+1)-9`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172252

/-- `4*2^(n+1)-9` -/
def P507886656103785375.Spec : Prop :=
  ∀ n, P507886656103785375.a n = A172252 (n + 1)

theorem P507886656103785375.correct : P507886656103785375.Spec := by
  intro n
  simp only [A172252, Nat.add_sub_cancel]

end A172252

/-! ## A172252.P1773325318178069425

`2*a(n-1)+9` with `a(0)=-1`
-/

namespace A172252.P1773325318178069425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n a =>
  2 * a (n - 1) + 9

end

end A172252.P1773325318178069425

namespace A172252

/-- `2*a(n-1)+9` -/
def P1773325318178069425.Spec : Prop :=
  ∀ n, P1773325318178069425.a n = A172252 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P1773325318178069425.correct : P1773325318178069425.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A172252, Nat.add_sub_cancel, A172252.P1773325318178069425.a, A172252.P507886656103785375.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A172252, Nat.add_sub_cancel, A172252.P1773325318178069425.a, A172252.P507886656103785375.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A172252

/-! ## A172252.P17551458817706567925

`A185346(n+3)`
-/

namespace A172252.P17551458817706567925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185346 (n + 3)

end

end A172252.P17551458817706567925

namespace A172252

/-- `A185346(n+3)` -/
def P17551458817706567925.Spec : Prop :=
  ∀ n, P17551458817706567925.a n = A172252 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17551458817706567925.correct : P17551458817706567925.Spec := by
  intro n
  simp only [A172252, Nat.add_sub_cancel, A172252.P17551458817706567925.a, A172252.P507886656103785375.a, A185346, A185346.P8390841429819542791.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A172252

/-! ## A172252.P5464472307570563995

`or(7, 8*(2^n-2))`
-/

namespace A172252.P5464472307570563995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 7 (8 * ((2 ^ n : ℤ) - 2))

end

end A172252.P5464472307570563995

namespace A172252

/-- `or(7, 8*(2^n-2))` -/
def P5464472307570563995.Spec : Prop :=
  ∀ n, P5464472307570563995.a n = A172252 (n + 1)

end A172252

/-! ## A172252.P5943412605508872170

`xor(7, 8*(2^n-2))`
-/

namespace A172252.P5943412605508872170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (8 * ((2 ^ n : ℤ) - 2))

end

end A172252.P5943412605508872170

namespace A172252

/-- `xor(7, 8*(2^n-2))` -/
def P5943412605508872170.Spec : Prop :=
  ∀ n, P5943412605508872170.a n = A172252 (n + 1)

end A172252

/-! ## A172252.P13708252002539032756

`record[2^abs(3-n)-9]`
-/

namespace A172252.P13708252002539032756
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (|3 - (n : ℤ)| : ℤ) - 9

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A172252.P13708252002539032756

namespace A172252

/-- `record[2^abs(3-n)-9]` -/
def P13708252002539032756.Spec : Prop :=
  ∀ n, P13708252002539032756.a n = (A172252 (n + 1) : ℚ)

end A172252

/-! ## A172252.P13186553778658622669

`∑[2*a(n-1)]` with `a(0)=-1, a(1)=8`
-/

namespace A172252.P13186553778658622669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 8] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172252.P13186553778658622669

namespace A172252

/-- `∑[2*a(n-1)]` -/
def P13186553778658622669.Spec : Prop :=
  ∀ n, P13186553778658622669.a n = A172252 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13186553778658622669.correct : P13186553778658622669.Spec := by
  sequence_tactic Tactics.keepers_merged [A172252] [A172252.P13186553778658622669.f1, A172252.P13186553778658622669.a, A172252.P507886656103785375.a] []

end A172252

/-! ## A172252.P6245482452769290964

`floor(a(n-1)+a(n-1)+9)` with `a(0)=-1`

`floor` is left out, it is the identity on integers.
-/

namespace A172252.P6245482452769290964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n a =>
  a (n - 1) + (a (n - 1) + 9)

end

end A172252.P6245482452769290964

namespace A172252

/-- `floor(a(n-1)+a(n-1)+9)` -/
def P6245482452769290964.Spec : Prop :=
  ∀ n, P6245482452769290964.a n = A172252 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P6245482452769290964.correct : P6245482452769290964.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A172252, Nat.add_sub_cancel, A172252.P6245482452769290964.a, A172252.P507886656103785375.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A172252, Nat.add_sub_cancel, A172252.P6245482452769290964.a, A172252.P507886656103785375.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A172252

/-! ## A172252.P5714870613572612883

`3*(3-(a(n-1)/3-a(n-1)))` with `a(0)=-1`
-/

namespace A172252.P5714870613572612883
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [-1] fun n a =>
  3 * (3 - (a (n - 1) / 3 - a (n - 1)))

end

end A172252.P5714870613572612883

namespace A172252

/-- `3*(3-(a(n-1)/3-a(n-1)))` -/
def P5714870613572612883.Spec : Prop :=
  ∀ n, P5714870613572612883.a n = (A172252 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5714870613572612883.correct : P5714870613572612883.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A172252, Nat.add_sub_cancel, A172252.P5714870613572612883.a, A172252.P507886656103785375.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A172252, Nat.add_sub_cancel, A172252.P5714870613572612883.a, A172252.P507886656103785375.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A172252

/-! ## A172252.P9616381405636257600

`Δ[A220588(n+3)+(1-n)²]`
-/

namespace A172252.P9616381405636257600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220588 (n + 3) + (1 - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A172252.P9616381405636257600

namespace A172252

/-- `Δ[A220588(n+3)+(1-n)²]` -/
def P9616381405636257600.Spec : Prop :=
  ∀ n, P9616381405636257600.a n = A172252 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9616381405636257600.correct : P9616381405636257600.Spec := by
  intro n
  simp only [A172252, Nat.add_sub_cancel, A172252.P9616381405636257600.f1, A172252.P9616381405636257600.a, A172252.P507886656103785375.a, A220588, A220588.P16569912983883394539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A172252

/-! ## A172252.P2414917604102255041

`Δ[A324172(n+3)+(2-n)²]`
-/

namespace A172252.P2414917604102255041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324172 (n + 3) + (2 - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A172252.P2414917604102255041

namespace A172252

/-- `Δ[A324172(n+3)+(2-n)²]` -/
def P2414917604102255041.Spec : Prop :=
  ∀ n, P2414917604102255041.a n = A172252 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2414917604102255041.correct : P2414917604102255041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172252] [A172252.P2414917604102255041.f1, A172252.P2414917604102255041.a, A172252.P507886656103785375.a] [A324172, A324172.P8544491192860898438.a]

end A172252

/-! ## A172252.P4513381946509947708

`∑[a(n-1)²/2^n]-5` with `a(0)=4`
-/

namespace A172252.P4513381946509947708
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [4] fun n f1 =>
  f1 (n - 1) ^ 2 / (2 ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 5

end

end A172252.P4513381946509947708

namespace A172252

/-- `∑[a(n-1)²/2^n]-5` -/
def P4513381946509947708.Spec : Prop :=
  ∀ n, P4513381946509947708.a n = (A172252 (n + 1) : ℚ)

end A172252

/-! ## A172252.P7611395353340137816

`(A004171(n+1)-A005010(n))/A000079(n)`
-/

namespace A172252.P7611395353340137816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004171 (n + 1) - A005010 n : ℚ) / (A000079 n : ℚ)

end

end A172252.P7611395353340137816

namespace A172252

/-- `(A004171(n+1)-A005010(n))/A000079(n)` -/
def P7611395353340137816.Spec : Prop :=
  ∀ n, P7611395353340137816.a n = (A172252 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7611395353340137816.correct : P7611395353340137816.Spec := by
  intro n
  simp only [A172252, Nat.add_sub_cancel, A172252.P7611395353340137816.a, A172252.P507886656103785375.a, A000079, A000079.P10855139691139572931.a, A004171, A004171.P4825528214568774058.a, A005010, A005010.P13530636184195266107.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A172252

/-! ## A172252.P13438833117190599910

`(A283070(n+1)-A267615(n))/A094373(n+1)`
-/

namespace A172252.P13438833117190599910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A283070 (n + 1) - A267615 n : ℚ) / (A094373 (n + 1) : ℚ)

end

end A172252.P13438833117190599910

namespace A172252

/-- `(A283070(n+1)-A267615(n))/A094373(n+1)` -/
def P13438833117190599910.Spec : Prop :=
  ∀ n, P13438833117190599910.a n = (A172252 (n + 1) : ℚ)

end A172252

/-! ## A172252.P14746794162157952865

`(A171499(n+1)-A171494(n+1))/A000079(n+1)`
-/

namespace A172252.P14746794162157952865
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A171499 (n + 1) - A171494 (n + 1) : ℚ) / (A000079 (n + 1) : ℚ)

end

end A172252.P14746794162157952865

namespace A172252

/-- `(A171499(n+1)-A171494(n+1))/A000079(n+1)` -/
def P14746794162157952865.Spec : Prop :=
  ∀ n, P14746794162157952865.a n = (A172252 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P14746794162157952865.correct : P14746794162157952865.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A172252] [A172252.P14746794162157952865.a, A172252.P507886656103785375.a] [A000079, A000079.P10855139691139572931.a, A171494, A171494.P14742901137835760884.a, A171499, A171499.P1740878569669530478.a]

end A172252

/-!
# A172253: Numbers k such that the squarefree kernel of 9^k*(9^k - 1) is 3*(9^k - 1)/4.

The programs for A172253, there is no canonical definition to state claims against.
-/

/-! ## A172253.P7470222493992420515

`∩[A049093(n+1), A398835(n+1)]`
-/

namespace A172253.P7470222493992420515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049093 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398835 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172253.P7470222493992420515

/-! ## A172253.P16580178573307675028

`∩[A049093(n+1), comp[A249025(n+1)]]`
-/

namespace A172253.P16580178573307675028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049093 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249025 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A172253.P16580178573307675028

/-! ## A172253.P11101053346790153024

`∩[A364347(n+1), A398835(n+1)]`
-/

namespace A172253.P11101053346790153024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364347 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398835 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172253.P11101053346790153024

/-! ## A172253.P11511817176456675332

`∩[A381432(n+1), A398835(n+1)]`
-/

namespace A172253.P11511817176456675332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381432 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398835 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172253.P11511817176456675332

/-! ## A172253.P9095509750359463803

`record[gcd(A111807(n+1), A132740(n+1))]`
-/

namespace A172253.P9095509750359463803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A111807 (n + 1)) (A132740 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A172253.P9095509750359463803

/-!
# A172254: 1 followed by period 4: repeat [-1, 3, -2, -1].

The programs for A172254, the canonical program `A172254.P11722927032311407097` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172254 has offset 1).

The definition of A172254 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172254.P11722927032311407097

`a(n-4)` with `a(0)=1, a(1)=-1, a(2)=3, a(3)=-2, a(4)=-1`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172254

/-- `a(n-4)` -/
def P11722927032311407097.Spec : Prop :=
  ∀ n, P11722927032311407097.a n = A172254 (n + 1)

theorem P11722927032311407097.correct : P11722927032311407097.Spec := by
  intro n
  simp only [A172254, Nat.add_sub_cancel]

end A172254

/-!
# A172255: Partial sums of the Fermat pseudoprimes to base 2, A001567.

The programs for A172255, there is no canonical definition to state claims against.
-/

/-! ## A172255.P1114128129329824288

`∑[A001567(1+n)]`
-/

namespace A172255.P1114128129329824288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P1114128129329824288

/-! ## A172255.P10402605651662309312

`∑[record[A001567(A291769(n))]]`
-/

namespace A172255.P10402605651662309312
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (A291769 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P10402605651662309312

/-! ## A172255.P12873348430423143241

`∑[record[A001567(A324347(n))]]`
-/

namespace A172255.P12873348430423143241
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (A324347 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P12873348430423143241

/-! ## A172255.P2088583649003264148

`∑[record[A001567(A328399(n))]]`
-/

namespace A172255.P2088583649003264148
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (A328399 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P2088583649003264148

/-! ## A172255.P4448619965877326635

`∑[record[A001567(A344180(n))]]`
-/

namespace A172255.P4448619965877326635
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (A344180 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P4448619965877326635

/-! ## A172255.P18315682067141914095

`∑[∪[A050217(n+1), A080747(n+1)]]`
-/

namespace A172255.P18315682067141914095
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050217 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080747 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P18315682067141914095

/-! ## A172255.P11855306329757155089

`∑[∪[A066488(n+1), A080747(n+1)]]`
-/

namespace A172255.P11855306329757155089
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066488 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080747 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P11855306329757155089

/-! ## A172255.P2521033956116085691

`∑[∪[A080747(n+1), A214305(n+1)]]`
-/

namespace A172255.P2521033956116085691
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080747 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214305 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P2521033956116085691

/-! ## A172255.P15365877370215235188

`∑[∩[A020136(n+1), A020137(n+1)]]`
-/

namespace A172255.P15365877370215235188
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020136 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020137 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P15365877370215235188

/-! ## A172255.P10133888426654077106

`∑[record[A001567(A328628(n))]]`
-/

namespace A172255.P10133888426654077106
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (A328628 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P10133888426654077106

/-! ## A172255.P7005975332162660313

`∑[record[A001567(A126759(n))]]`
-/

namespace A172255.P7005975332162660313
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (A126759 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P7005975332162660313

/-! ## A172255.P4545781874278409122

`∑[record[A001567(A154958(n))]]`
-/

namespace A172255.P4545781874278409122
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (A154958 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P4545781874278409122

/-! ## A172255.P3026669322310866934

`∑[record[A001567(A117910(n))]]`
-/

namespace A172255.P3026669322310866934
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (A117910 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P3026669322310866934

/-! ## A172255.P6373688006564498335

`∑[record[A001567(A065648(n))]]`
-/

namespace A172255.P6373688006564498335
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (A065648 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P6373688006564498335

/-! ## A172255.P10888494294323617399

`∑[record[A001567(A022446(n))]]`
-/

namespace A172255.P10888494294323617399
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (A022446 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P10888494294323617399

/-! ## A172255.P14736771292176367132

`∑[record[A001567(A263275(n))]]`
-/

namespace A172255.P14736771292176367132
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (A263275 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172255.P14736771292176367132

/-!
# A172256: Primes p such that 2*p+-3 are both nonprimes.

The programs for A172256, the canonical program `A172256.P3636128237648149891` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172256 has offset 1).

The definition of A172256 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 738 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A172256.P3636128237648149891

`∩[A153043(n+1), A163769(n+1)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A172256

/-- `∩[A153043(n+1), A163769(n+1)]` -/
def P3636128237648149891.Spec : Prop :=
  ∀ n, (P3636128237648149891.a n : ℤ) = A172256 (n + 1)

theorem P3636128237648149891.correct : P3636128237648149891.Spec := by
  intro n
  simp only [A172256, Nat.add_sub_cancel]

end A172256

/-! ## A172256.P2763697397069734513

`p?[A130771(n+1)]`
-/

namespace A172256.P2763697397069734513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172256.P2763697397069734513

namespace A172256

/-- `p?[A130771(n+1)]` -/
def P2763697397069734513.Spec : Prop :=
  ∀ n, P2763697397069734513.a n = A172256 (n + 1)

end A172256

/-! ## A172256.P15269791225537554436

`p?[record[A130771(A117910(n))]]`
-/

namespace A172256.P15269791225537554436
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (A117910 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172256.P15269791225537554436

namespace A172256

/-- `p?[record[A130771(A117910(n))]]` -/
def P15269791225537554436.Spec : Prop :=
  ∀ n, P15269791225537554436.a n = A172256 (n + 1)

end A172256

/-! ## A172256.P785498009692066630

`p?[record[A130771(A133310(n))]]`
-/

namespace A172256.P785498009692066630
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172256.P785498009692066630

namespace A172256

/-- `p?[record[A130771(A133310(n))]]` -/
def P785498009692066630.Spec : Prop :=
  ∀ n, P785498009692066630.a n = A172256 (n + 1)

end A172256

/-! ## A172256.P3562119496945856968

`record[A006530(A130771(n+3))]`
-/

namespace A172256.P3562119496945856968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A130771 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A172256.P3562119496945856968

namespace A172256

/-- `record[A006530(A130771(n+3))]` -/
def P3562119496945856968.Spec : Prop :=
  ∀ n, P3562119496945856968.a n = A172256 (n + 1)

end A172256

/-! ## A172256.P15402416714598464548

`filter[A130771(n+1), A010051(#)]`
-/

namespace A172256.P15402416714598464548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A172256.P15402416714598464548

namespace A172256

/-- `filter[A130771(n+1), A010051(#)]` -/
def P15402416714598464548.Spec : Prop :=
  ∀ n, P15402416714598464548.a n = A172256 (n + 1)

end A172256

/-! ## A172256.P8933320100492907285

`filter[A130771(n+1), A080339(#)]`
-/

namespace A172256.P8933320100492907285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A172256.P8933320100492907285

namespace A172256

/-- `filter[A130771(n+1), A080339(#)]` -/
def P8933320100492907285.Spec : Prop :=
  ∀ n, P8933320100492907285.a n = A172256 (n + 1)

end A172256

/-! ## A172256.P5995327583462049580

`filter[A130771(n+1), A080545(#)]`
-/

namespace A172256.P5995327583462049580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080545 (f1 j).toNat = 1) n)

end

end A172256.P5995327583462049580

namespace A172256

/-- `filter[A130771(n+1), A080545(#)]` -/
def P5995327583462049580.Spec : Prop :=
  ∀ n, P5995327583462049580.a n = A172256 (n + 1)

end A172256

/-! ## A172256.P12629359383387793486

`filter[A130771(n+1), A171387(#)]`
-/

namespace A172256.P12629359383387793486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A171387 (f1 j).toNat = 1) n)

end

end A172256.P12629359383387793486

namespace A172256

/-- `filter[A130771(n+1), A171387(#)]` -/
def P12629359383387793486.Spec : Prop :=
  ∀ n, P12629359383387793486.a n = A172256 (n + 1)

end A172256

/-! ## A172256.P944196724720203726

`∩[A000040(n+1), A130771(n+1)]`
-/

namespace A172256.P944196724720203726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172256.P944196724720203726

namespace A172256

/-- `∩[A000040(n+1), A130771(n+1)]` -/
def P944196724720203726.Spec : Prop :=
  ∀ n, (P944196724720203726.a n : ℤ) = A172256 (n + 1)

end A172256

/-! ## A172256.P7735021482466872002

`∩[A004139(n+1), A130771(n+1)]`
-/

namespace A172256.P7735021482466872002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172256.P7735021482466872002

namespace A172256

/-- `∩[A004139(n+1), A130771(n+1)]` -/
def P7735021482466872002.Spec : Prop :=
  ∀ n, (P7735021482466872002.a n : ℤ) = A172256 (n + 1)

end A172256

/-! ## A172256.P8786887306731137082

`∩[A006005(n+1), A130771(n+1)]`
-/

namespace A172256.P8786887306731137082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172256.P8786887306731137082

namespace A172256

/-- `∩[A006005(n+1), A130771(n+1)]` -/
def P8786887306731137082.Spec : Prop :=
  ∀ n, (P8786887306731137082.a n : ℤ) = A172256 (n + 1)

end A172256

/-! ## A172256.P15829188211535861510

`∩[A008578(n+1), A130771(n+1)]`
-/

namespace A172256.P15829188211535861510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172256.P15829188211535861510

namespace A172256

/-- `∩[A008578(n+1), A130771(n+1)]` -/
def P15829188211535861510.Spec : Prop :=
  ∀ n, (P15829188211535861510.a n : ℤ) = A172256 (n + 1)

end A172256

/-! ## A172256.P13944900187263148131

`∩[A033946(n+1), A130771(n+1)]`
-/

namespace A172256.P13944900187263148131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172256.P13944900187263148131

namespace A172256

/-- `∩[A033946(n+1), A130771(n+1)]` -/
def P13944900187263148131.Spec : Prop :=
  ∀ n, (P13944900187263148131.a n : ℤ) = A172256 (n + 1)

end A172256

/-! ## A172256.P2771596154060086074

`∩[A045319(n+1), A130771(n+1)]`
-/

namespace A172256.P2771596154060086074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172256.P2771596154060086074

namespace A172256

/-- `∩[A045319(n+1), A130771(n+1)]` -/
def P2771596154060086074.Spec : Prop :=
  ∀ n, (P2771596154060086074.a n : ℤ) = A172256 (n + 1)

end A172256

/-! ## A172256.P7034875271870853530

`∩[A045344(n+1), A130771(n+1)]`
-/

namespace A172256.P7034875271870853530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172256.P7034875271870853530

namespace A172256

/-- `∩[A045344(n+1), A130771(n+1)]` -/
def P7034875271870853530.Spec : Prop :=
  ∀ n, (P7034875271870853530.a n : ℤ) = A172256 (n + 1)

end A172256

/-! ## A172256.P16047336332239733523

`∩[A046022(n+1), A130771(n+1)]`
-/

namespace A172256.P16047336332239733523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172256.P16047336332239733523

namespace A172256

/-- `∩[A046022(n+1), A130771(n+1)]` -/
def P16047336332239733523.Spec : Prop :=
  ∀ n, (P16047336332239733523.a n : ℤ) = A172256 (n + 1)

end A172256

/-! ## A172256.P9903210926754077691

`∩[A051948(n+1), A130771(n+1)]`
-/

namespace A172256.P9903210926754077691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172256.P9903210926754077691

namespace A172256

/-- `∩[A051948(n+1), A130771(n+1)]` -/
def P9903210926754077691.Spec : Prop :=
  ∀ n, (P9903210926754077691.a n : ℤ) = A172256 (n + 1)

end A172256

/-! ## A172256.P12933325805118251025

`∩[A062972(n+1), A130771(n+1)]`
-/

namespace A172256.P12933325805118251025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172256.P12933325805118251025

namespace A172256

/-- `∩[A062972(n+1), A130771(n+1)]` -/
def P12933325805118251025.Spec : Prop :=
  ∀ n, (P12933325805118251025.a n : ℤ) = A172256 (n + 1)

end A172256

/-! ## A172256.P16584734199185714351

`∩[A065091(n+1), A130771(n+1)]`
-/

namespace A172256.P16584734199185714351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172256.P16584734199185714351

namespace A172256

/-- `∩[A065091(n+1), A130771(n+1)]` -/
def P16584734199185714351.Spec : Prop :=
  ∀ n, (P16584734199185714351.a n : ℤ) = A172256 (n + 1)

end A172256

/-!
# A172258: Primes p such that exactly one of the numbers 2p-3 and 2p+3 is prime.

The programs for A172258, there is no canonical definition to state claims against.
-/

/-! ## A172258.P9011905832252917408

`eq[A003415(n), A294647(A156261(n+2))]`
-/

namespace A172258.P9011905832252917408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294647 (A156261 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A172258.P9011905832252917408

/-! ## A172258.P12984618525355481236

`record[∑{p}[2+(n+1)%A198303(n+2), #]]`
-/

namespace A172258.P12984618525355481236
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + Int.tmod (n + 1 : ℤ) (A198303 (n + 2))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A172258.P12984618525355481236

/-! ## A172258.P8958885889874153651

`p?[lt[5, A006530(A332767(n+2))]]`
-/

namespace A172258.P8958885889874153651
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A332767 (n + 2)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A172258.P8958885889874153651

/-! ## A172258.P15735294098474141235

`p?[∑[A001221(A306233(2*(n+1)))]]`
-/

namespace A172258.P15735294098474141235
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A306233 (2 * (n + 1))).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172258.P15735294098474141235

/-! ## A172258.P7426510479415219550

`record[A069675(n+1)/A261248(3*n+1)]`
-/

namespace A172258.P7426510479415219550
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069675 (n + 1) : ℚ) / (A261248 (3 * n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A172258.P7426510479415219550

/-!
# A172259: Let CK(m) denote the complete elliptic integral of the first kind. a(n) is the n-th smallest integer k such that floor(CK(1/k)) = floor(CK(1/(k-1))) + 1.

The programs for A172259, there is no canonical definition to state claims against.
-/

/-! ## A172259.P9216752504486696140

`ceil(sinh(A077168(n)-log(2)))`
-/

namespace A172259.P9216752504486696140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sinh ((A077168 n : ℝ) - Real.log (2 : ℝ))⌉

end

end A172259.P9216752504486696140

/-! ## A172259.P10167690480401586502

`A300076(ceil(cosh(n+1)))`
-/

namespace A172259.P10167690480401586502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300076 ⌈Real.cosh (n + 1 : ℝ)⌉.toNat

end

end A172259.P10167690480401586502

/-! ## A172259.P12462780922576027426

`ceil(A189674(A000149(n+1))/2)`
-/

namespace A172259.P12462780922576027426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A189674 (A000149 (n + 1)).toNat : ℚ) / 2⌉

end

end A172259.P12462780922576027426

/-! ## A172259.P1905727201443791566

`A008621(A293137(n)+A245285(n))`
-/

namespace A172259.P1905727201443791566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A293137 n + A245285 n).toNat

end

end A172259.P1905727201443791566

/-!
# A172260: a(n) = A172240(n) + A172240(n+1).

The programs for A172260, there is no canonical definition to state claims against.
-/

/-! ## A172260.P11923856652511511448

`A172240(n+1)+A172240(n+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A172260.P11923856652511511448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172240 (n + 1) + A172240 (n + 2)

end

end A172260.P11923856652511511448

/-!
# A172261: Number of ways to place 8 nonattacking kings on an 8 X n board.

The programs for A172261, there is no canonical definition to state claims against.
-/

/-! ## A172261.P2969289441263742645

`A390158(A167487(n+5)+A000027(2*n+1))`
-/

namespace A172261.P2969289441263742645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390158 (A167487 (n + 5) + A000027 (2 * n + 1)).toNat

end

end A172261.P2969289441263742645

/-!
# A172262: a(n) is the greatest root of the Laguerre polynomial L_n(x) to the nearest integer.

The programs for A172262, there is no canonical definition to state claims against.
-/

/-! ## A172262.P6092375722123245088

`A135660(A008000(3*n+1)+A000217(n))`
-/

namespace A172262.P6092375722123245088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135660 (A008000 (3 * n + 1) + A000217 n).toNat

end

end A172262.P6092375722123245088

/-! ## A172262.P15380849183639659373

`A003056(∑[A244970(3*n+1)])`
-/

namespace A172262.P15380849183639659373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244970 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A172262.P15380849183639659373

/-! ## A172262.P11640316732373443988

`A121900(A054568(n))+n`
-/

namespace A172262.P11640316732373443988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121900 (A054568 n).toNat + (n : ℤ)

end

end A172262.P11640316732373443988

/-! ## A172262.P14048254142868199155

`A299702(3*n+2)-A109395(A000079(n))`
-/

namespace A172262.P14048254142868199155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299702 (3 * n + 2) - A109395 (A000079 n).toNat

end

end A172262.P14048254142868199155

/-! ## A172262.P8787295368425502728

`A299702(3*n+2)-A020639(A358252(n))`
-/

namespace A172262.P8787295368425502728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299702 (3 * n + 2) - A020639 (A358252 n).toNat

end

end A172262.P8787295368425502728

/-!
# A172263: a(n) is the greatest zero of Hermite polynomial H(n,x) to nearest integer.

The programs for A172263, there is no canonical definition to state claims against.
-/

/-! ## A172263.P16694427684531933910

`floor(sqrt(comp[A248195(n+3)]))`
-/

namespace A172263.P16694427684531933910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248195 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.sqrt (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A172263.P16694427684531933910

/-! ## A172263.P5772774648028655200

`floor(sqrt(2*n-A325282(n)))`
-/

namespace A172263.P5772774648028655200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt ((2 * n : ℤ) - A325282 n)

end

end A172263.P5772774648028655200

/-! ## A172263.P13756237680979739841

`∑[char[∑[n+2-A347552(n)]]]`
-/

namespace A172263.P13756237680979739841
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A347552 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172263.P13756237680979739841

/-! ## A172263.P16010942145658273169

`A000196(2*n-A325282(n))`
-/

namespace A172263.P16010942145658273169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 ((2 * n : ℤ) - A325282 n).toNat

end

end A172263.P16010942145658273169

/-! ## A172263.P1468385629683134184

`A003056(∑[A059233(n+2)]+1)-1`
-/

namespace A172263.P1468385629683134184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059233 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat - 1

end

end A172263.P1468385629683134184

/-! ## A172263.P15310640498737985410

`A259361(A261104(n)+A004276(n))`
-/

namespace A172263.P15310640498737985410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A261104 n + A004276 n).toNat

end

end A172263.P15310640498737985410

/-!
# A172264: a(n) = floor(n*(sqrt(3)-sqrt(2))).

The programs for A172264, the canonical program `A172264.P9377637545075856010` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172264 has offset 0).

The definition of A172264 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(sqrt(3)-sqrt(2)))` (program `A172264.P9377637545075856010`, by `A172264.P9377637545075856010.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172264.P9377637545075856010

`floor(n*(sqrt(3)-sqrt(2)))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172264

/-- `floor(n*(sqrt(3)-sqrt(2)))` -/
def P9377637545075856010.Spec : Prop :=
  ∀ n, P9377637545075856010.a n = A172264 n

theorem P9377637545075856010.correct : P9377637545075856010.Spec := by
  intro n
  simp only [A172264]

end A172264

/-! ## A172264.P8995430083757920333

`fp[A110117(n+1)+1]`
-/

namespace A172264.P8995430083757920333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110117 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A172264.P8995430083757920333

namespace A172264

/-- `fp[A110117(n+1)+1]` -/
def P8995430083757920333.Spec : Prop :=
  ∀ n, (P8995430083757920333.a n : ℤ) = A172264 n

end A172264

/-! ## A172264.P2090386747363258831

`comp[A187385(1+n)]-n`
-/

namespace A172264.P2090386747363258831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187385 (1 + n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A172264.P2090386747363258831

namespace A172264

/-- `comp[A187385(1+n)]-n` -/
def P2090386747363258831.Spec : Prop :=
  ∀ n, P2090386747363258831.a n = A172264 n

end A172264

/-! ## A172264.P13439335444740830154

`∑[char[A110117(1+n)+1]]`
-/

namespace A172264.P13439335444740830154
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110117 (1 + n) + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172264.P13439335444740830154

namespace A172264

/-- `∑[char[A110117(1+n)+1]]` -/
def P13439335444740830154.Spec : Prop :=
  ∀ n, (P13439335444740830154.a n : ℤ) = A172264 n

end A172264

/-! ## A172264.P14249451961068670762

`∑[char[record[A110119(n+1)+1]]]`
-/

namespace A172264.P14249451961068670762
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110119 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172264.P14249451961068670762

namespace A172264

/-- `∑[char[record[A110119(n+1)+1]]]` -/
def P14249451961068670762.Spec : Prop :=
  ∀ n, (P14249451961068670762.a n : ℤ) = A172264 n

end A172264

/-! ## A172264.P11282728806234163569

`comp[∑[A276870(n+1)+1]]-n`
-/

namespace A172264.P11282728806234163569
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276870 (n + 1) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A172264.P11282728806234163569

namespace A172264

/-- `comp[∑[A276870(n+1)+1]]-n` -/
def P11282728806234163569.Spec : Prop :=
  ∀ n, P11282728806234163569.a n = A172264 n

end A172264

/-! ## A172264.P7922451560323485351

`A187386(A028310(n))-A028310(n)`
-/

namespace A172264.P7922451560323485351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187386 (A028310 n).toNat - A028310 n

end

end A172264.P7922451560323485351

namespace A172264

/-- `A187386(A028310(n))-A028310(n)` -/
def P7922451560323485351.Spec : Prop :=
  ∀ n, P7922451560323485351.a n = A172264 n

end A172264

/-! ## A172264.P1709525892436722986

`A187386(A000007(n)+n)-(A000007(n)+n)`
-/

namespace A172264.P1709525892436722986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187386 (A000007 n + (n : ℤ)).toNat - (A000007 n + (n : ℤ))

end

end A172264.P1709525892436722986

namespace A172264

/-- `A187386(A000007(n)+n)-(A000007(n)+n)` -/
def P1709525892436722986.Spec : Prop :=
  ∀ n, P1709525892436722986.a n = A172264 n

end A172264

/-! ## A172264.P5183614668792504972

`A187386(A233583(n+1))-A233583(n+1)`
-/

namespace A172264.P5183614668792504972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187386 (A233583 (n + 1)).toNat - A233583 (n + 1)

end

end A172264.P5183614668792504972

namespace A172264

/-- `A187386(A233583(n+1))-A233583(n+1)` -/
def P5183614668792504972.Spec : Prop :=
  ∀ n, P5183614668792504972.a n = A172264 n

end A172264

/-! ## A172264.P5227406040175907082

`A187386(A233583(n+1))%A029579(A004275(n))`
-/

namespace A172264.P5227406040175907082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A187386 (A233583 (n + 1)).toNat) (A029579 (A004275 n).toNat)

end

end A172264.P5227406040175907082

namespace A172264

/-- `A187386(A233583(n+1))%A029579(A004275(n))` -/
def P5227406040175907082.Spec : Prop :=
  ∀ n, P5227406040175907082.a n = A172264 n

end A172264

/-!
# A172265: Partial sums of A024810(n) = floor(2^(n+1)/Pi).

The programs for A172265, the canonical program `A172265.P13241327116821096862` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172265 has offset 1).

The definition of A172265 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A172265.P13241327116821096862

`∑[floor(2^n/atan(1))]`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172265

/-- `∑[floor(2^n/atan(1))]` -/
def P13241327116821096862.Spec : Prop :=
  ∀ n, P13241327116821096862.a n = A172265 (n + 1)

theorem P13241327116821096862.correct : P13241327116821096862.Spec := by
  intro n
  simp only [A172265, Nat.add_sub_cancel]

end A172265

/-! ## A172265.P11459408413036723722

`∑[floor(2^n/acot(1))]`
-/

namespace A172265.P11459408413036723722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 ^ n : ℝ) / SequenceMachineLib.acot (1 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172265.P11459408413036723722

namespace A172265

/-- `∑[floor(2^n/acot(1))]` -/
def P11459408413036723722.Spec : Prop :=
  ∀ n, P11459408413036723722.a n = A172265 (n + 1)

end A172265

/-! ## A172265.P4638346811759636140

`∑[floor(2^(n+2)/π)]`
-/

namespace A172265.P4638346811759636140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 ^ (n + 2) : ℝ) / Real.pi⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172265.P4638346811759636140

namespace A172265

/-- `∑[floor(2^(n+2)/π)]` -/
def P4638346811759636140.Spec : Prop :=
  ∀ n, P4638346811759636140.a n = A172265 (n + 1)

/-- Found by the tactic `unfold_norm_num`. -/
theorem P4638346811759636140.correct : P4638346811759636140.Spec := by
  intro n
  simp only [A172265, Nat.add_sub_cancel, A172265.P4638346811759636140.f1, A172265.P4638346811759636140.a, A172265.P13241327116821096862.f1, A172265.P13241327116821096862.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A172265

/-! ## A172265.P1217415030782220859

`abs(∑[ceil(2^n/acot(1))-1])`
-/

namespace A172265.P1217415030782220859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 ^ n : ℝ) / SequenceMachineLib.acot (1 : ℝ)⌉ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A172265.P1217415030782220859

namespace A172265

/-- `abs(∑[ceil(2^n/acot(1))-1])` -/
def P1217415030782220859.Spec : Prop :=
  ∀ n, P1217415030782220859.a n = A172265 (n + 1)

end A172265

/-! ## A172265.P17068843051585178257

`∑[ceil(2^n/acot(1))]-(n+1)`
-/

namespace A172265.P17068843051585178257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 ^ n : ℝ) / SequenceMachineLib.acot (1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)

end

end A172265.P17068843051585178257

namespace A172265

/-- `∑[ceil(2^n/acot(1))]-(n+1)` -/
def P17068843051585178257.Spec : Prop :=
  ∀ n, P17068843051585178257.a n = A172265 (n + 1)

end A172265

/-! ## A172265.P11334160647596609613

`2*∑[A024810(n+1)/2]`
-/

namespace A172265.P11334160647596609613
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024810 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A172265.P11334160647596609613

namespace A172265

/-- `2*∑[A024810(n+1)/2]` -/
def P11334160647596609613.Spec : Prop :=
  ∀ n, P11334160647596609613.a n = (A172265 (n + 1) : ℚ)

end A172265

/-!
# A172266: a(n) = floor(n*(sqrt(5)-sqrt(2))).

The programs for A172266, the canonical program `A172266.P15906871812847144588` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172266 has offset 0).

The definition of A172266 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(sqrt(5)-sqrt(2)))` (program `A172266.P15906871812847144588`, by `A172266.P15906871812847144588.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172266.P15906871812847144588

`floor(n*(sqrt(5)-sqrt(2)))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172266

/-- `floor(n*(sqrt(5)-sqrt(2)))` -/
def P15906871812847144588.Spec : Prop :=
  ∀ n, P15906871812847144588.a n = A172266 n

theorem P15906871812847144588.correct : P15906871812847144588.Spec := by
  intro n
  simp only [A172266]

end A172266

/-! ## A172266.P2114561037781530666

`ceil(n*(sqrt(5)-sqrt(2))-A057427(n))`
-/

namespace A172266.P2114561037781530666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) * (Real.sqrt (5 : ℝ) - Real.sqrt (2 : ℝ)) - (A057427 n : ℝ)⌉

end

end A172266.P2114561037781530666

namespace A172266

/-- `ceil(n*(sqrt(5)-sqrt(2))-A057427(n))` -/
def P2114561037781530666.Spec : Prop :=
  ∀ n, P2114561037781530666.a n = A172266 n

end A172266

/-! ## A172266.P10672169078668862226

`ceil(n*(sqrt(5)-sqrt(2))-A019426(2*n))`
-/

namespace A172266.P10672169078668862226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) * (Real.sqrt (5 : ℝ) - Real.sqrt (2 : ℝ)) - (A019426 (2 * n) : ℝ)⌉

end

end A172266.P10672169078668862226

namespace A172266

/-- `ceil(n*(sqrt(5)-sqrt(2))-A019426(2*n))` -/
def P10672169078668862226.Spec : Prop :=
  ∀ n, P10672169078668862226.a n = A172266 n

end A172266

/-! ## A172266.P10859258257630083971

`A259899(A024206(n+2)-A259899(n+2)+1)-1`
-/

namespace A172266.P10859258257630083971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259899 (A024206 (n + 2) - A259899 (n + 2) + 1).toNat - 1

end

end A172266.P10859258257630083971

namespace A172266

/-- `A259899(A024206(n+2)-A259899(n+2)+1)-1` -/
def P10859258257630083971.Spec : Prop :=
  ∀ n, P10859258257630083971.a n = A172266 n

end A172266

/-!
# A172267: a(n) = floor(n*(sqrt(7)-sqrt(5))).

The programs for A172267, the canonical program `A172267.P3644489002078467912` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172267 has offset 0).

The definition of A172267 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(sqrt(7)-sqrt(5)))` (program `A172267.P3644489002078467912`, by `A172267.P3644489002078467912.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172267.P3644489002078467912

`floor(n*(sqrt(7)-sqrt(5)))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172267

/-- `floor(n*(sqrt(7)-sqrt(5)))` -/
def P3644489002078467912.Spec : Prop :=
  ∀ n, P3644489002078467912.a n = A172267 n

theorem P3644489002078467912.correct : P3644489002078467912.Spec := by
  intro n
  simp only [A172267]

end A172267

/-! ## A172267.P3341130898929659901

`ceil(n*(sqrt(7)-sqrt(5))-A057427(n))`
-/

namespace A172267.P3341130898929659901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) * (Real.sqrt (7 : ℝ) - Real.sqrt (5 : ℝ)) - (A057427 n : ℝ)⌉

end

end A172267.P3341130898929659901

namespace A172267

/-- `ceil(n*(sqrt(7)-sqrt(5))-A057427(n))` -/
def P3341130898929659901.Spec : Prop :=
  ∀ n, P3341130898929659901.a n = A172267 n

end A172267

/-! ## A172267.P7160559465344248514

`A372780(n+1)-Δ[n²]`
-/

namespace A172267.P7160559465344248514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372780 (n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A172267.P7160559465344248514

namespace A172267

/-- `A372780(n+1)-Δ[n²]` -/
def P7160559465344248514.Spec : Prop :=
  ∀ n, P7160559465344248514.a n = A172267 n

end A172267

/-! ## A172267.P167567988827756921

`A098295(A372780(n+1))-n`
-/

namespace A172267.P167567988827756921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098295 (A372780 (n + 1)).toNat - (n : ℤ)

end

end A172267.P167567988827756921

namespace A172267

/-- `A098295(A372780(n+1))-n` -/
def P167567988827756921.Spec : Prop :=
  ∀ n, P167567988827756921.a n = A172267 n

end A172267

/-! ## A172267.P1959426940751824783

`A372780(n+1)%A157142(n)`
-/

namespace A172267.P1959426940751824783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A372780 (n + 1)) (A157142 n)

end

end A172267.P1959426940751824783

namespace A172267

/-- `A372780(n+1)%A157142(n)` -/
def P1959426940751824783.Spec : Prop :=
  ∀ n, P1959426940751824783.a n = A172267 n

end A172267

/-!
# A172268: a(n) = floor(n*(sqrt(7)-sqrt(3))).

The programs for A172268, the canonical program `A172268.P2278652146238911298` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172268 has offset 0).

The definition of A172268 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(sqrt(7)-sqrt(3)))` (program `A172268.P2278652146238911298`, by `A172268.P2278652146238911298.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172268.P2278652146238911298

`floor(n*(sqrt(7)-sqrt(3)))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172268

/-- `floor(n*(sqrt(7)-sqrt(3)))` -/
def P2278652146238911298.Spec : Prop :=
  ∀ n, P2278652146238911298.a n = A172268 n

theorem P2278652146238911298.correct : P2278652146238911298.Spec := by
  intro n
  simp only [A172268]

end A172268

/-! ## A172268.P6863219263276271086

`A062005(A005843(n))-A172471(A014105(n))`
-/

namespace A172268.P6863219263276271086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062005 (A005843 n).toNat - A172471 (A014105 n).toNat

end

end A172268.P6863219263276271086

namespace A172268

/-- `A062005(A005843(n))-A172471(A014105(n))` -/
def P6863219263276271086.Spec : Prop :=
  ∀ n, P6863219263276271086.a n = A172268 n

end A172268

/-! ## A172268.P9395357238380006177

`A095861(A113422(n)+A004277(n))`
-/

namespace A172268.P9395357238380006177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095861 (A113422 n + A004277 n).toNat

end

end A172268.P9395357238380006177

namespace A172268

/-- `A095861(A113422(n)+A004277(n))` -/
def P9395357238380006177.Spec : Prop :=
  ∀ n, P9395357238380006177.a n = A172268 n

end A172268

/-!
# A172269: a(n) = floor(n*(sqrt(7)-sqrt(2))).

The programs for A172269, the canonical program `A172269.P243218818465486971` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172269 has offset 0).

The definition of A172269 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(sqrt(7)-sqrt(2)))` (program `A172269.P243218818465486971`, by `A172269.P243218818465486971.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172269.P243218818465486971

`floor(n*(sqrt(7)-sqrt(2)))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172269

/-- `floor(n*(sqrt(7)-sqrt(2)))` -/
def P243218818465486971.Spec : Prop :=
  ∀ n, P243218818465486971.a n = A172269 n

theorem P243218818465486971.correct : P243218818465486971.Spec := by
  intro n
  simp only [A172269]

end A172269

/-! ## A172269.P1279596459044616914

`floor((A259361(∑[A286667(n+1)])-1)/4)+n`
-/

namespace A172269.P1279596459044616914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286667 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A259361 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - 1 : ℚ) / 4⌋ + (n : ℤ)

end

end A172269.P1279596459044616914

namespace A172269

/-- `floor((A259361(∑[A286667(n+1)])-1)/4)+n` -/
def P1279596459044616914.Spec : Prop :=
  ∀ n, P1279596459044616914.a n = A172269 n

end A172269

/-! ## A172269.P1206664489355686672

`A121902(A022274(n))`
-/

namespace A172269.P1206664489355686672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121902 (A022274 n).toNat

end

end A172269.P1206664489355686672

namespace A172269

/-- `A121902(A022274(n))` -/
def P1206664489355686672.Spec : Prop :=
  ∀ n, P1206664489355686672.a n = A172269 n

end A172269

/-!
# A172270: a(n) = floor(n*(sqrt(11)-sqrt(5))).

The programs for A172270, the canonical program `A172270.P9431500234448047411` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172270 has offset 0).

The definition of A172270 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(sqrt(11)-sqrt(5)))` (program `A172270.P9431500234448047411`, by `A172270.P9431500234448047411.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172270.P9431500234448047411

`floor(n*(sqrt(11)-sqrt(5)))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172270

/-- `floor(n*(sqrt(11)-sqrt(5)))` -/
def P9431500234448047411.Spec : Prop :=
  ∀ n, P9431500234448047411.a n = A172270 n

theorem P9431500234448047411.correct : P9431500234448047411.Spec := by
  intro n
  simp only [A172270]

end A172270

/-! ## A172270.P18348784629818071026

`comp[A022839(Δ[A002476(n+1)])]`
-/

namespace A172270.P18348784629818071026
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002476 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022839 (f2 (n + 1) - f2 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A172270.P18348784629818071026

namespace A172270

/-- `comp[A022839(Δ[A002476(n+1)])]` -/
def P18348784629818071026.Spec : Prop :=
  ∀ n, (P18348784629818071026.a n : ℤ) = A172270 n

end A172270

/-! ## A172270.P7788204206026312504

`A000196(A397981(n)-A000196(n))`
-/

namespace A172270.P7788204206026312504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A397981 n - A000196 n).toNat

end

end A172270.P7788204206026312504

namespace A172270

/-- `A000196(A397981(n)-A000196(n))` -/
def P7788204206026312504.Spec : Prop :=
  ∀ n, P7788204206026312504.a n = A172270 n

end A172270

/-! ## A172270.P8417330142251772819

`lt[A051064(A132759(1+n)), 4]`
-/

namespace A172270.P8417330142251772819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051064 (A132759 (1 + n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A172270.P8417330142251772819

namespace A172270

/-- `lt[A051064(A132759(1+n)), 4]` -/
def P8417330142251772819.Spec : Prop :=
  ∀ n, (P8417330142251772819.a n : ℤ) = A172270 n

end A172270

/-! ## A172270.P17963201809717339166

`comp[A356237(A347763(2*(n+2)))]`
-/

namespace A172270.P17963201809717339166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356237 (A347763 (2 * (n + 2))).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A172270.P17963201809717339166

namespace A172270

/-- `comp[A356237(A347763(2*(n+2)))]` -/
def P17963201809717339166.Spec : Prop :=
  ∀ n, (P17963201809717339166.a n : ℤ) = A172270 n

end A172270

/-! ## A172270.P12097952937910513022

`lt[A007949(A238705(n+1)), 2]`
-/

namespace A172270.P12097952937910513022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (A238705 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A172270.P12097952937910513022

namespace A172270

/-- `lt[A007949(A238705(n+1)), 2]` -/
def P12097952937910513022.Spec : Prop :=
  ∀ n, (P12097952937910513022.a n : ℤ) = A172270 n

end A172270

/-! ## A172270.P13442733754467841451

`comp[A113218(12*A032960(n+1))]`
-/

namespace A172270.P13442733754467841451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113218 (12 * A032960 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A172270.P13442733754467841451

namespace A172270

/-- `comp[A113218(12*A032960(n+1))]` -/
def P13442733754467841451.Spec : Prop :=
  ∀ n, (P13442733754467841451.a n : ℤ) = A172270 n

end A172270

/-! ## A172270.P15933056514952752524

`A095861(A301685(n))`
-/

namespace A172270.P15933056514952752524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095861 (A301685 n).toNat

end

end A172270.P15933056514952752524

namespace A172270

/-- `A095861(A301685(n))` -/
def P15933056514952752524.Spec : Prop :=
  ∀ n, P15933056514952752524.a n = A172270 n

end A172270

/-! ## A172270.P8440268255164793729

`eq[1, A365333(A305732(n+1))]`
-/

namespace A172270.P8440268255164793729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365333 (A305732 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A172270.P8440268255164793729

namespace A172270

/-- `eq[1, A365333(A305732(n+1))]` -/
def P8440268255164793729.Spec : Prop :=
  ∀ n, (P8440268255164793729.a n : ℤ) = A172270 n

end A172270

/-! ## A172270.P12076897755461947985

`comp[A329978(comp[A043095(n+1)])]`
-/

namespace A172270.P12076897755461947985
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043095 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329978 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A172270.P12076897755461947985

namespace A172270

/-- `comp[A329978(comp[A043095(n+1)])]` -/
def P12076897755461947985.Spec : Prop :=
  ∀ n, (P12076897755461947985.a n : ℤ) = A172270 n

end A172270

/-!
# A172271: Smaller member p of a twin prime pair (p,p+2) with a cube sum N^3.

The programs for A172271, there is no canonical definition to state claims against.
-/

/-! ## A172271.P10398725727893004001

`A245591(n+1)/2-1`
-/

namespace A172271.P10398725727893004001
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A245591 (n + 1) : ℚ) / 2 - 1

end

end A172271.P10398725727893004001

/-! ## A172271.P10606611767366103037

`(2*A172494(n+1))^3/2-1`
-/

namespace A172271.P10606611767366103037
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * A172494 (n + 1)) ^ 3 : ℚ) / 2 - 1

end

end A172271.P10606611767366103037

/-! ## A172271.P10699583197838232952

`∩[A061308(n+1), A199367(n+1)]`
-/

namespace A172271.P10699583197838232952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061308 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199367 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172271.P10699583197838232952

/-! ## A172271.P1001552331687924404

`A016743(A172494(n+1))/2-1`
-/

namespace A172271.P1001552331687924404
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016743 (A172494 (n + 1)).toNat : ℚ) / 2 - 1

end

end A172271.P1001552331687924404

/-! ## A172271.P532973356078690155

`∩[A061308(n+1), A270231(n+1)]`
-/

namespace A172271.P532973356078690155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061308 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270231 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172271.P532973356078690155

/-! ## A172271.P4779956444495360997

`∩[A199367(n+1), A270231(n+1)]`
-/

namespace A172271.P4779956444495360997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199367 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270231 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A172271.P4779956444495360997

/-!
# A172272: a(n) = floor(n*(sqrt(11)-sqrt(3))).

The programs for A172272, the canonical program `A172272.P13520368123884845404` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172272 has offset 0).

The definition of A172272 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(sqrt(11)-sqrt(3)))` (program `A172272.P13520368123884845404`, by `A172272.P13520368123884845404.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172272.P13520368123884845404

`floor(n*(sqrt(11)-sqrt(3)))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172272

/-- `floor(n*(sqrt(11)-sqrt(3)))` -/
def P13520368123884845404.Spec : Prop :=
  ∀ n, P13520368123884845404.a n = A172272 n

theorem P13520368123884845404.correct : P13520368123884845404.Spec := by
  intro n
  simp only [A172272]

end A172272

/-! ## A172272.P7080621629482000052

`ceil(A057428(n)+n*(sqrt(11)-sqrt(3)))`
-/

namespace A172272.P7080621629482000052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A057428 n : ℝ) + (n : ℝ) * (Real.sqrt (11 : ℝ) - Real.sqrt (3 : ℝ))⌉

end

end A172272.P7080621629482000052

namespace A172272

/-- `ceil(A057428(n)+n*(sqrt(11)-sqrt(3)))` -/
def P7080621629482000052.Spec : Prop :=
  ∀ n, P7080621629482000052.a n = A172272 n

end A172272

/-! ## A172272.P2421303661206123451

`ceil(n*(sqrt(11)-sqrt(3))-A057427(n))`
-/

namespace A172272.P2421303661206123451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) * (Real.sqrt (11 : ℝ) - Real.sqrt (3 : ℝ)) - (A057427 n : ℝ)⌉

end

end A172272.P2421303661206123451

namespace A172272

/-- `ceil(n*(sqrt(11)-sqrt(3))-A057427(n))` -/
def P2421303661206123451.Spec : Prop :=
  ∀ n, P2421303661206123451.a n = A172272 n

end A172272

/-! ## A172272.P17483522435437672530

`A002264(floor(n/cos(tanh(2))))+n`
-/

namespace A172272.P17483522435437672530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 ⌊(n : ℝ) / Real.cos (Real.tanh (2 : ℝ))⌋.toNat + (n : ℤ)

end

end A172272.P17483522435437672530

namespace A172272

/-- `A002264(floor(n/cos(tanh(2))))+n` -/
def P17483522435437672530.Spec : Prop :=
  ∀ n, P17483522435437672530.a n = A172272 n

end A172272

/-! ## A172272.P13442548742404487730

`A003056(A332495(n)-A225643(n))`
-/

namespace A172272.P13442548742404487730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A332495 n - A225643 n).toNat

end

end A172272.P13442548742404487730

namespace A172272

/-- `A003056(A332495(n)-A225643(n))` -/
def P13442548742404487730.Spec : Prop :=
  ∀ n, P13442548742404487730.a n = A172272 n

end A172272

/-! ## A172272.P3786278035546056857

`A000196(∑[A103215(n+1)+n]-1)`
-/

namespace A172272.P3786278035546056857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103215 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (∑ j ∈ Finset.range (n + 1), f1 j - 1).toNat

end

end A172272.P3786278035546056857

namespace A172272

/-- `A000196(∑[A103215(n+1)+n]-1)` -/
def P3786278035546056857.Spec : Prop :=
  ∀ n, P3786278035546056857.a n = A172272 n

end A172272

/-!
# A172273: a(n) = floor(n*(sqrt(11) - sqrt(2))).

The programs for A172273, the canonical program `A172273.P8057750606788811275` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172273 has offset 0).

The definition of A172273 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(sqrt(11)-sqrt(2)))` (program `A172273.P8057750606788811275`, by `A172273.P8057750606788811275.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172273.P8057750606788811275

`floor(n*(sqrt(11)-sqrt(2)))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172273

/-- `floor(n*(sqrt(11)-sqrt(2)))` -/
def P8057750606788811275.Spec : Prop :=
  ∀ n, P8057750606788811275.a n = A172273 n

theorem P8057750606788811275.correct : P8057750606788811275.Spec := by
  intro n
  simp only [A172273]

end A172273

/-! ## A172273.P10274697625955950862

`A002264(A233583(5*n+1)+A049472(n))`
-/

namespace A172273.P10274697625955950862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A233583 (5 * n + 1) + A049472 n).toNat

end

end A172273.P10274697625955950862

namespace A172273

/-- `A002264(A233583(5*n+1)+A049472(n))` -/
def P10274697625955950862.Spec : Prop :=
  ∀ n, P10274697625955950862.a n = A172273 n

end A172273

/-! ## A172273.P10626716789306110975

`A003056(∑[A004773(A022843(n))])`
-/

namespace A172273.P10626716789306110975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004773 (A022843 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A172273.P10626716789306110975

namespace A172273

/-- `A003056(∑[A004773(A022843(n))])` -/
def P10626716789306110975.Spec : Prop :=
  ∀ n, P10626716789306110975.a n = A172273 n

end A172273

/-! ## A172273.P14568103161721507745

`A038124(round(acot(n)+n))%floor(2/acot(n))`
-/

namespace A172273.P14568103161721507745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038124 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat) ⌊2 / SequenceMachineLib.acot (n : ℝ)⌋

end

end A172273.P14568103161721507745

namespace A172273

/-- `A038124(round(acot(n)+n))%floor(2/acot(n))` -/
def P14568103161721507745.Spec : Prop :=
  ∀ n, P14568103161721507745.a n = A172273 n

end A172273

/-! ## A172273.P18102493301317567475

`∪[A000337(n), A038124(n+1)]`
-/

namespace A172273.P18102493301317567475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000337 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038124 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A172273.P18102493301317567475

namespace A172273

/-- `∪[A000337(n), A038124(n+1)]` -/
def P18102493301317567475.Spec : Prop :=
  ∀ n, (P18102493301317567475.a n : ℤ) = A172273 n

end A172273

/-! ## A172273.P2267775781433251875

`∪[A000537(n), A038124(n+1)]`
-/

namespace A172273.P2267775781433251875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000537 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038124 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A172273.P2267775781433251875

namespace A172273

/-- `∪[A000537(n), A038124(n+1)]` -/
def P2267775781433251875.Spec : Prop :=
  ∀ n, (P2267775781433251875.a n : ℤ) = A172273 n

end A172273

/-! ## A172273.P16070106838859981389

`∪[A000538(n), A038124(n+1)]`
-/

namespace A172273.P16070106838859981389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000538 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038124 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A172273.P16070106838859981389

namespace A172273

/-- `∪[A000538(n), A038124(n+1)]` -/
def P16070106838859981389.Spec : Prop :=
  ∀ n, (P16070106838859981389.a n : ℤ) = A172273 n

end A172273

/-! ## A172273.P13903999183685055416

`∪[A000541(n), A038124(n+1)]`
-/

namespace A172273.P13903999183685055416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000541 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038124 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A172273.P13903999183685055416

namespace A172273

/-- `∪[A000541(n), A038124(n+1)]` -/
def P13903999183685055416.Spec : Prop :=
  ∀ n, (P13903999183685055416.a n : ℤ) = A172273 n

end A172273

/-! ## A172273.P8330296521322823062

`∪[A000542(n), A038124(n+1)]`
-/

namespace A172273.P8330296521322823062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000542 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038124 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A172273.P8330296521322823062

namespace A172273

/-- `∪[A000542(n), A038124(n+1)]` -/
def P8330296521322823062.Spec : Prop :=
  ∀ n, (P8330296521322823062.a n : ℤ) = A172273 n

end A172273

/-! ## A172273.P17561355283842373970

`∪[A000584(n), A038124(n+1)]`
-/

namespace A172273.P17561355283842373970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000584 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038124 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A172273.P17561355283842373970

namespace A172273

/-- `∪[A000584(n), A038124(n+1)]` -/
def P17561355283842373970.Spec : Prop :=
  ∀ n, (P17561355283842373970.a n : ℤ) = A172273 n

end A172273

/-!
# A172274: a(n) = floor(n*(sqrt(13)-sqrt(11))).

The programs for A172274, the canonical program `A172274.P4251153581630583602` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172274 has offset 0).

The definition of A172274 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(sqrt(13)-sqrt(11)))` (program `A172274.P4251153581630583602`, by `A172274.P4251153581630583602.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172274.P4251153581630583602

`floor(n*(sqrt(13)-sqrt(11)))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172274

/-- `floor(n*(sqrt(13)-sqrt(11)))` -/
def P4251153581630583602.Spec : Prop :=
  ∀ n, P4251153581630583602.a n = A172274 n

theorem P4251153581630583602.correct : P4251153581630583602.Spec := by
  intro n
  simp only [A172274]

end A172274

/-! ## A172274.P16258002537661644347

`A002265(A003056(∑[round(4*n/3)]))`
-/

namespace A172274.P16258002537661644347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (4 * ((n : ℚ) / 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A003056 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A172274.P16258002537661644347

namespace A172274

/-- `A002265(A003056(∑[round(4*n/3)]))` -/
def P16258002537661644347.Spec : Prop :=
  ∀ n, P16258002537661644347.a n = A172274 n

end A172274

/-! ## A172274.P8009296581539820051

`round((A259361(∑[A007494(n)])-1)/3)`
-/

namespace A172274.P8009296581539820051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A259361 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - 1 : ℚ) / 3)

end

end A172274.P8009296581539820051

namespace A172274

/-- `round((A259361(∑[A007494(n)])-1)/3)` -/
def P8009296581539820051.Spec : Prop :=
  ∀ n, P8009296581539820051.a n = A172274 n

end A172274

/-! ## A172274.P4920279719793319092

`A002264(A259361(∑[A007494(n)]))`
-/

namespace A172274.P4920279719793319092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A259361 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A172274.P4920279719793319092

namespace A172274

/-- `A002264(A259361(∑[A007494(n)]))` -/
def P4920279719793319092.Spec : Prop :=
  ∀ n, P4920279719793319092.a n = A172274 n

end A172274

/-! ## A172274.P2626541856567050126

`A132270(A105356(n+1))`
-/

namespace A172274.P2626541856567050126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132270 (A105356 (n + 1)).toNat

end

end A172274.P2626541856567050126

namespace A172274

/-- `A132270(A105356(n+1))` -/
def P2626541856567050126.Spec : Prop :=
  ∀ n, P2626541856567050126.a n = A172274 n

end A172274

/-! ## A172274.P1331117542870003465

`fp[log2(A104087(n+1))]`
-/

namespace A172274.P1331117542870003465
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A104087 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A172274.P1331117542870003465

namespace A172274

/-- `fp[log2(A104087(n+1))]` -/
def P1331117542870003465.Spec : Prop :=
  ∀ n, (P1331117542870003465.a n : ℤ) = A172274 n

end A172274

/-! ## A172274.P4536862694551719275

`A121902(A356254(n+1))`
-/

namespace A172274.P4536862694551719275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121902 (A356254 (n + 1)).toNat

end

end A172274.P4536862694551719275

namespace A172274

/-- `A121902(A356254(n+1))` -/
def P4536862694551719275.Spec : Prop :=
  ∀ n, P4536862694551719275.a n = A172274 n

end A172274

/-!
# A172275: a(n) = floor(n*(sqrt(13)-sqrt(7))).

The programs for A172275, the canonical program `A172275.P16849960123702967517` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172275 has offset 0).

The definition of A172275 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(sqrt(13)-sqrt(7)))` (program `A172275.P16849960123702967517`, by `A172275.P16849960123702967517.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172275.P16849960123702967517

`floor(n*(sqrt(13)-sqrt(7)))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172275

/-- `floor(n*(sqrt(13)-sqrt(7)))` -/
def P16849960123702967517.Spec : Prop :=
  ∀ n, P16849960123702967517.a n = A172275 n

theorem P16849960123702967517.correct : P16849960123702967517.Spec := by
  intro n
  simp only [A172275]

end A172275

/-! ## A172275.P16856843516652338677

`A003056(2*floor((n/2)²))-A002266(A002266(n))`
-/

namespace A172275.P16856843516652338677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (2 * ⌊((n : ℚ) / 2) ^ 2⌋).toNat - A002266 (A002266 n).toNat

end

end A172275.P16856843516652338677

namespace A172275

/-- `A003056(2*floor((n/2)²))-A002266(A002266(n))` -/
def P16856843516652338677.Spec : Prop :=
  ∀ n, P16856843516652338677.a n = A172275 n

end A172275

/-! ## A172275.P2876335646114695259

`A003056(∑[n]+1)-A132272(A057354(n))`
-/

namespace A172275.P2876335646114695259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - A132272 (A057354 n).toNat

end

end A172275.P2876335646114695259

namespace A172275

/-- `A003056(∑[n]+1)-A132272(A057354(n))` -/
def P2876335646114695259.Spec : Prop :=
  ∀ n, P2876335646114695259.a n = A172275 n

end A172275

/-! ## A172275.P2418098802896853002

`A002262(A027379(n))-A002266(A002266(n))`
-/

namespace A172275.P2418098802896853002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A027379 n).toNat - A002266 (A002266 n).toNat

end

end A172275.P2418098802896853002

namespace A172275

/-- `A002262(A027379(n))-A002266(A002266(n))` -/
def P2418098802896853002.Spec : Prop :=
  ∀ n, P2418098802896853002.a n = A172275 n

end A172275

/-! ## A172275.P6485222010417739417

`A002262(A055998(n))-A002266(A002266(n))`
-/

namespace A172275.P6485222010417739417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A055998 n).toNat - A002266 (A002266 n).toNat

end

end A172275.P6485222010417739417

namespace A172275

/-- `A002262(A055998(n))-A002266(A002266(n))` -/
def P6485222010417739417.Spec : Prop :=
  ∀ n, P6485222010417739417.a n = A172275 n

end A172275

/-! ## A172275.P8105529863342438411

`A259361((A047226(n+1)-A027868(n))²)`
-/

namespace A172275.P8105529863342438411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 ((A047226 (n + 1) - A027868 n) ^ 2).toNat

end

end A172275.P8105529863342438411

namespace A172275

/-- `A259361((A047226(n+1)-A027868(n))²)` -/
def P8105529863342438411.Spec : Prop :=
  ∀ n, P8105529863342438411.a n = A172275 n

end A172275

/-! ## A172275.P6668518560271834915

`A259361(n²)-A002266(A002266(n))`
-/

namespace A172275.P6668518560271834915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (n ^ 2) - A002266 (A002266 n).toNat

end

end A172275.P6668518560271834915

namespace A172275

/-- `A259361(n²)-A002266(A002266(n))` -/
def P6668518560271834915.Spec : Prop :=
  ∀ n, P6668518560271834915.a n = A172275 n

end A172275

/-! ## A172275.P268461367451244826

`A053616(A054000(n+1))-A002266(A002266(n))`
-/

namespace A172275.P268461367451244826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053616 (A054000 (n + 1)).toNat - A002266 (A002266 n).toNat

end

end A172275.P268461367451244826

namespace A172275

/-- `A053616(A054000(n+1))-A002266(A002266(n))` -/
def P268461367451244826.Spec : Prop :=
  ∀ n, P268461367451244826.a n = A172275 n

end A172275

/-!
# A172276: a(n) = floor(n*(sqrt(13)-sqrt(5))).

The programs for A172276, the canonical program `A172276.P13387871509104142285` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172276 has offset 0).

The definition of A172276 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(sqrt(13)-sqrt(5)))` (program `A172276.P13387871509104142285`, by `A172276.P13387871509104142285.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172276.P13387871509104142285

`floor(n*(sqrt(13)-sqrt(5)))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172276

/-- `floor(n*(sqrt(13)-sqrt(5)))` -/
def P13387871509104142285.Spec : Prop :=
  ∀ n, P13387871509104142285.a n = A172276 n

theorem P13387871509104142285.correct : P13387871509104142285.Spec := by
  intro n
  simp only [A172276]

end A172276

/-! ## A172276.P17709838079763298099

`comp[A001961(3*(n%A342758(n+3)+1))]`
-/

namespace A172276.P17709838079763298099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001961 (3 * (Int.tmod (n : ℤ) (A342758 (n + 3)) + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A172276.P17709838079763298099

namespace A172276

/-- `comp[A001961(3*(n%A342758(n+3)+1))]` -/
def P17709838079763298099.Spec : Prop :=
  ∀ n, (P17709838079763298099.a n : ℤ) = A172276 n

end A172276

/-! ## A172276.P13956859255732789197

`A000196(A033436(2*n)+A033436(n))`
-/

namespace A172276.P13956859255732789197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A033436 (2 * n) + A033436 n).toNat

end

end A172276.P13956859255732789197

namespace A172276

/-- `A000196(A033436(2*n)+A033436(n))` -/
def P13956859255732789197.Spec : Prop :=
  ∀ n, P13956859255732789197.a n = A172276 n

end A172276

/-! ## A172276.P4495181390114223940

`comp[A000194(A134479(3*n+1)+A008578(3*n+5))]`
-/

namespace A172276.P4495181390114223940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A134479 (3 * n + 1) + A008578 (3 * n + 5)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A172276.P4495181390114223940

namespace A172276

/-- `comp[A000194(A134479(3*n+1)+A008578(3*n+5))]` -/
def P4495181390114223940.Spec : Prop :=
  ∀ n, (P4495181390114223940.a n : ℤ) = A172276 n

end A172276

/-! ## A172276.P9032563253253465081

`A089864(A089864(n))+A057366(n)`
-/

namespace A172276.P9032563253253465081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089864 (A089864 n).toNat + A057366 n

end

end A172276.P9032563253253465081

namespace A172276

/-- `A089864(A089864(n))+A057366(n)` -/
def P9032563253253465081.Spec : Prop :=
  ∀ n, P9032563253253465081.a n = A172276 n

end A172276

/-! ## A172276.P13781389121566570982

`A126290(A126290(n))+A057366(n)`
-/

namespace A172276.P13781389121566570982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126290 (A126290 n).toNat + A057366 n

end

end A172276.P13781389121566570982

namespace A172276

/-- `A126290(A126290(n))+A057366(n)` -/
def P13781389121566570982.Spec : Prop :=
  ∀ n, P13781389121566570982.a n = A172276 n

end A172276

/-!
# A172277: floor(n*(sqrt(13)-sqrt(3))).

The programs for A172277, the canonical program `A172277.P10290025698234597681` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172277 has offset 0).

The definition of A172277 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(sqrt(13)-sqrt(3)))` (program `A172277.P10290025698234597681`, by `A172277.P10290025698234597681.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172277.P10290025698234597681

`floor(n*(sqrt(13)-sqrt(3)))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172277

/-- `floor(n*(sqrt(13)-sqrt(3)))` -/
def P10290025698234597681.Spec : Prop :=
  ∀ n, P10290025698234597681.a n = A172277 n

theorem P10290025698234597681.correct : P10290025698234597681.Spec := by
  intro n
  simp only [A172277]

end A172277

/-! ## A172277.P16256276771092501897

`A289207(A151933(n)+A063460(n+1))`
-/

namespace A172277.P16256276771092501897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A151933 n + A063460 (n + 1)).toNat

end

end A172277.P16256276771092501897

namespace A172277

/-- `A289207(A151933(n)+A063460(n+1))` -/
def P16256276771092501897.Spec : Prop :=
  ∀ n, P16256276771092501897.a n = A172277 n

end A172277

/-! ## A172277.P16017358791177032609

`A063460(n+1)-A064786(A151933(n)+1)`
-/

namespace A172277.P16017358791177032609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063460 (n + 1) - A064786 (A151933 n + 1).toNat

end

end A172277.P16017358791177032609

namespace A172277

/-- `A063460(n+1)-A064786(A151933(n)+1)` -/
def P16017358791177032609.Spec : Prop :=
  ∀ n, P16017358791177032609.a n = A172277 n

end A172277

/-! ## A172277.P15461558697382482851

`A063460(n+1)-A082074(A151933(n)+1)`
-/

namespace A172277.P15461558697382482851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063460 (n + 1) - A082074 (A151933 n + 1).toNat

end

end A172277.P15461558697382482851

namespace A172277

/-- `A063460(n+1)-A082074(A151933(n)+1)` -/
def P15461558697382482851.Spec : Prop :=
  ∀ n, P15461558697382482851.a n = A172277 n

end A172277

/-! ## A172277.P1329940573425356345

`A063460(n+1)-A001222(A151933(n)+4)`
-/

namespace A172277.P1329940573425356345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063460 (n + 1) - A001222 (A151933 n + 4).toNat

end

end A172277.P1329940573425356345

namespace A172277

/-- `A063460(n+1)-A001222(A151933(n)+4)` -/
def P1329940573425356345.Spec : Prop :=
  ∀ n, P1329940573425356345.a n = A172277 n

end A172277

/-! ## A172277.P4427281471667642625

`A063460(n+1)-(A128174(A151933(n)+1)+1)`
-/

namespace A172277.P4427281471667642625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063460 (n + 1) - (A128174 (A151933 n + 1).toNat + 1)

end

end A172277.P4427281471667642625

namespace A172277

/-- `A063460(n+1)-(A128174(A151933(n)+1)+1)` -/
def P4427281471667642625.Spec : Prop :=
  ∀ n, P4427281471667642625.a n = A172277 n

end A172277

/-! ## A172277.P2863930951453409872

`abs(A063460(n+1)-A001223(A151933(n)+1))-1`
-/

namespace A172277.P2863930951453409872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A063460 (n + 1) - A001223 (A151933 n + 1).toNat| - 1

end

end A172277.P2863930951453409872

namespace A172277

/-- `abs(A063460(n+1)-A001223(A151933(n)+1))-1` -/
def P2863930951453409872.Spec : Prop :=
  ∀ n, P2863930951453409872.a n = A172277 n

end A172277

/-! ## A172277.P2132588234234693306

`abs(A063460(n+1)-A245819(A151933(n)+1))-1`
-/

namespace A172277.P2132588234234693306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A063460 (n + 1) - A245819 (A151933 n + 1).toNat| - 1

end

end A172277.P2132588234234693306

namespace A172277

/-- `abs(A063460(n+1)-A245819(A151933(n)+1))-1` -/
def P2132588234234693306.Spec : Prop :=
  ∀ n, P2132588234234693306.a n = A172277 n

end A172277

/-! ## A172277.P9977855455848045222

`A063460(A028310(n)+1)-A194746(A151933(n)+1)-1`
-/

namespace A172277.P9977855455848045222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063460 (A028310 n + 1).toNat - A194746 (A151933 n + 1).toNat - 1

end

end A172277.P9977855455848045222

namespace A172277

/-- `A063460(A028310(n)+1)-A194746(A151933(n)+1)-1` -/
def P9977855455848045222.Spec : Prop :=
  ∀ n, P9977855455848045222.a n = A172277 n

end A172277

/-!
# A172278: a(n) = floor(n*(sqrt(13)-sqrt(2))).

The programs for A172278, the canonical program `A172278.P11472636656049005775` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172278 has offset 0).

The definition of A172278 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(sqrt(13)-sqrt(2)))` (program `A172278.P11472636656049005775`, by `A172278.P11472636656049005775.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172278.P11472636656049005775

`floor(n*(sqrt(13)-sqrt(2)))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172278

/-- `floor(n*(sqrt(13)-sqrt(2)))` -/
def P11472636656049005775.Spec : Prop :=
  ∀ n, P11472636656049005775.a n = A172278 n

theorem P11472636656049005775.correct : P11472636656049005775.Spec := by
  intro n
  simp only [A172278]

end A172278

/-! ## A172278.P4180251636896911811

`ceil(A057428(n)+n*(sqrt(13)-sqrt(2)))`
-/

namespace A172278.P4180251636896911811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A057428 n : ℝ) + (n : ℝ) * (Real.sqrt (13 : ℝ) - Real.sqrt (2 : ℝ))⌉

end

end A172278.P4180251636896911811

namespace A172278

/-- `ceil(A057428(n)+n*(sqrt(13)-sqrt(2)))` -/
def P4180251636896911811.Spec : Prop :=
  ∀ n, P4180251636896911811.a n = A172278 n

end A172278

/-! ## A172278.P14106074991378944055

`A276383(A028310(n))%A067249(n+1)`
-/

namespace A172278.P14106074991378944055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A276383 (A028310 n).toNat) (A067249 (n + 1))

end

end A172278.P14106074991378944055

namespace A172278

/-- `A276383(A028310(n))%A067249(n+1)` -/
def P14106074991378944055.Spec : Prop :=
  ∀ n, P14106074991378944055.a n = A172278 n

end A172278

/-! ## A172278.P9044289771405389372

`A276383(A028310(n))%A082788(A005408(n))`
-/

namespace A172278.P9044289771405389372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A276383 (A028310 n).toNat) (A082788 (A005408 n).toNat)

end

end A172278.P9044289771405389372

namespace A172278

/-- `A276383(A028310(n))%A082788(A005408(n))` -/
def P9044289771405389372.Spec : Prop :=
  ∀ n, P9044289771405389372.a n = A172278 n

end A172278

/-! ## A172278.P4353868309103282299

`A057427(A008818(2*n+1))*A276383(A028310(n))`
-/

namespace A172278.P4353868309103282299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A008818 (2 * n + 1)).toNat * A276383 (A028310 n).toNat

end

end A172278.P4353868309103282299

namespace A172278

/-- `A057427(A008818(2*n+1))*A276383(A028310(n))` -/
def P4353868309103282299.Spec : Prop :=
  ∀ n, P4353868309103282299.a n = A172278 n

end A172278

/-! ## A172278.P1551845458306876932

`A057427(A000096(n))*A276383(A028310(n))`
-/

namespace A172278.P1551845458306876932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A000096 n).toNat * A276383 (A028310 n).toNat

end

end A172278.P1551845458306876932

namespace A172278

/-- `A057427(A000096(n))*A276383(A028310(n))` -/
def P1551845458306876932.Spec : Prop :=
  ∀ n, P1551845458306876932.a n = A172278 n

end A172278

/-! ## A172278.P10542878306131605232

`A004526(A277722(n)+A000196(A027688(n)))`
-/

namespace A172278.P10542878306131605232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A277722 n + A000196 (A027688 n).toNat).toNat

end

end A172278.P10542878306131605232

namespace A172278

/-- `A004526(A277722(n)+A000196(A027688(n)))` -/
def P10542878306131605232.Spec : Prop :=
  ∀ n, P10542878306131605232.a n = A172278 n

end A172278

/-! ## A172278.P3669718661742880493

`A195167(n)+A057428(A007504(n))`
-/

namespace A172278.P3669718661742880493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195167 n + A057428 (A007504 n).toNat

end

end A172278.P3669718661742880493

namespace A172278

/-- `A195167(n)+A057428(A007504(n))` -/
def P3669718661742880493.Spec : Prop :=
  ∀ n, P3669718661742880493.a n = A172278 n

end A172278

/-! ## A172278.P16245443699697056141

`A057428(A007504(n))-A057428(n)*A195167(n)`
-/

namespace A172278.P16245443699697056141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 (A007504 n).toNat - A057428 n * A195167 n

end

end A172278.P16245443699697056141

namespace A172278

/-- `A057428(A007504(n))-A057428(n)*A195167(n)` -/
def P16245443699697056141.Spec : Prop :=
  ∀ n, P16245443699697056141.a n = A172278 n

end A172278

/-!
# A172279: Triangle, read by rows: T(n, k) = ceiling( binomial(n, k)/(1 + (k - floor(n/2))^2) ).

The programs for A172279, the canonical program `A172279.P3171222957488673964` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172279 has offset 0).

The definition of A172279 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil(C(row(n), col(n))/(1+(col(n)-floor(row(n)/2))²))` (program `A172279.P3171222957488673964`, by `A172279.P3171222957488673964.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172279.P3171222957488673964

`ceil(C(row(n), col(n))/(1+(col(n)-floor(row(n)/2))²))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172279

/-- `ceil(C(row(n), col(n))/(1+(col(n)-floor(row(n)/2))²))` -/
def P3171222957488673964.Spec : Prop :=
  ∀ n, P3171222957488673964.a n = A172279 n

theorem P3171222957488673964.correct : P3171222957488673964.Spec := by
  intro n
  simp only [A172279]

end A172279

/-! ## A172279.P8026534915744747171

`A158722(3*n+5)%A007318(n)+1`
-/

namespace A172279.P8026534915744747171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A158722 (3 * n + 5)) (A007318 n) + 1

end

end A172279.P8026534915744747171

namespace A172279

/-- `A158722(3*n+5)%A007318(n)+1` -/
def P8026534915744747171.Spec : Prop :=
  ∀ n, P8026534915744747171.a n = A172279 n

end A172279

/-! ## A172279.P11668860060366378346

`A062565(A329070(n))`
-/

namespace A172279.P11668860060366378346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062565 (A329070 n).toNat

end

end A172279.P11668860060366378346

namespace A172279

/-- `A062565(A329070(n))` -/
def P11668860060366378346.Spec : Prop :=
  ∀ n, P11668860060366378346.a n = A172279 n

end A172279

/-! ## A172279.P3948608511478770543

`A088823(A156280(n))+1`
-/

namespace A172279.P3948608511478770543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088823 (A156280 n).toNat + 1

end

end A172279.P3948608511478770543

namespace A172279

/-- `A088823(A156280(n))+1` -/
def P3948608511478770543.Spec : Prop :=
  ∀ n, P3948608511478770543.a n = A172279 n

end A172279

/-! ## A172279.P372019205503763873

`A331128(A264676(n+1))`
-/

namespace A172279.P372019205503763873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331128 (A264676 (n + 1)).toNat

end

end A172279.P372019205503763873

namespace A172279

/-- `A331128(A264676(n+1))` -/
def P372019205503763873.Spec : Prop :=
  ∀ n, P372019205503763873.a n = A172279 n

end A172279

/-!
# A172280: Primes p with the property that no divisor of p-1 is a primitive root modulo p.

The programs for A172280, there is no canonical definition to state claims against.
-/

/-! ## A172280.P11691654437726339820

`p?[A004768(n)+2*A185238(n)]`
-/

namespace A172280.P11691654437726339820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004768 n + 2 * A185238 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172280.P11691654437726339820

/-! ## A172280.P15605997894557507379

`p?[A005843(A185238(n))+A004768(n)]`
-/

namespace A172280.P15605997894557507379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A185238 n).toNat + A004768 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172280.P15605997894557507379

/-! ## A172280.P8714317036842377077

`p?[∑[8%A036372(n)]]`
-/

namespace A172280.P8714317036842377077
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 8 (A036372 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172280.P8714317036842377077

/-! ## A172280.P2589515288240385527

`p?[∑[gcd(8, A151620(n))]]`
-/

namespace A172280.P2589515288240385527
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 8 (A151620 n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A172280.P2589515288240385527

/-! ## A172280.P3962952058622495743

`p?[or(8*n+9, A185255(n))]`
-/

namespace A172280.P3962952058622495743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (8 * n + 9 : ℤ) (A185255 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172280.P3962952058622495743

/-!
# A172281: Triangle T(n, k, q) = ceiling( binomial(n, k)*(1+q)/( (1+q)^2 + (k - floor(n/2))^2 ) ), with q = 1, read by rows.

The programs for A172281, there is no canonical definition to state claims against.
-/

/-! ## A172281.P4750883525981062119

`A235122(A137153(n))`
-/

namespace A172281.P4750883525981062119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235122 (A137153 n).toNat

end

end A172281.P4750883525981062119

/-! ## A172281.P13656991035212450785

`A335106(A108625(n))+1`
-/

namespace A172281.P13656991035212450785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335106 (A108625 n).toNat + 1

end

end A172281.P13656991035212450785

/-! ## A172281.P5615487296754878495

`A185816(2^A034853(n+3))`
-/

namespace A172281.P5615487296754878495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185816 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A034853 (n + 3) : ℤ))).toNat

end

end A172281.P5615487296754878495

/-! ## A172281.P5566926150874260817

`A320732(2^A034853(n+3))`
-/

namespace A172281.P5566926150874260817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320732 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A034853 (n + 3) : ℤ))).toNat

end

end A172281.P5566926150874260817

/-! ## A172281.P11290180675118239682

`A001826(3^A034853(n+3))`
-/

namespace A172281.P11290180675118239682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001826 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A034853 (n + 3) : ℤ))).toNat

end

end A172281.P11290180675118239682

/-!
# A172282: Squares of Bernoulli number denominators A027642.

The programs for A172282, the canonical program `A172282.P2389526718549998927` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172282 has offset 0).

The definition of A172282 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A027642, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A172282.P2389526718549998927

`A027642(n)²`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A172282

/-- `A027642(n)²` -/
def P2389526718549998927.Spec : Prop :=
  ∀ n, P2389526718549998927.a n = A172282 n

theorem P2389526718549998927.correct : P2389526718549998927.Spec := by
  intro n
  simp only [A172282]

end A172282

/-! ## A172282.P4928836133703491600

`(A176289(n)+char[1])²`
-/

namespace A172282.P4928836133703491600
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A176289 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) ^ 2

end

end A172282.P4928836133703491600

namespace A172282

/-- `(A176289(n)+char[1])²` -/
def P4928836133703491600.Spec : Prop :=
  ∀ n, P4928836133703491600.a n = A172282 n

end A172282

/-! ## A172282.P16668632660313348275

`A027642(xor(1, xor(1, n)))^2`
-/

namespace A172282.P16668632660313348275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027642 (Nat.xor 1 (Nat.xor 1 n)) ^ 2

end

end A172282.P16668632660313348275

namespace A172282

/-- `A027642(xor(1, xor(1, n)))^2` -/
def P16668632660313348275.Spec : Prop :=
  ∀ n, P16668632660313348275.a n = A172282 n

/-- Found by the tactic `unfold_simp`. -/
theorem P16668632660313348275.correct : P16668632660313348275.Spec := by
  intro n
  simp only [A172282, Nat.add_sub_cancel, A172282.P16668632660313348275.a, A172282.P2389526718549998927.a, SequenceMachineLib.memo_apply]
  try simp

end A172282

/-! ## A172282.P10561063742365790321

`A027642(2*n-n)^2`
-/

namespace A172282.P10561063742365790321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027642 (2 * n - n) ^ 2

end

end A172282.P10561063742365790321

namespace A172282

/-- `A027642(2*n-n)^2` -/
def P10561063742365790321.Spec : Prop :=
  ∀ n, P10561063742365790321.a n = A172282 n

end A172282

/-! ## A172282.P16048459660139167104

`(A010674(n)-A176591(n))²`
-/

namespace A172282.P16048459660139167104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A010674 n - A176591 n) ^ 2

end

end A172282.P16048459660139167104

namespace A172282

/-- `(A010674(n)-A176591(n))²` -/
def P16048459660139167104.Spec : Prop :=
  ∀ n, P16048459660139167104.a n = A172282 n

end A172282

/-! ## A172282.P6384643543449145688

`(A159075(n)-A176289(n))²`
-/

namespace A172282.P6384643543449145688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A159075 n - A176289 n) ^ 2

end

end A172282.P6384643543449145688

namespace A172282

/-- `(A159075(n)-A176289(n))²` -/
def P6384643543449145688.Spec : Prop :=
  ∀ n, P6384643543449145688.a n = A172282 n

end A172282

/-! ## A172282.P13547999118565601345

`A141056(n*A266591(n))²`
-/

namespace A172282.P13547999118565601345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141056 ((n : ℤ) * A266591 n).toNat ^ 2

end

end A172282.P13547999118565601345

namespace A172282

/-- `A141056(n*A266591(n))²` -/
def P13547999118565601345.Spec : Prop :=
  ∀ n, P13547999118565601345.a n = A172282 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13547999118565601345.correct : P13547999118565601345.Spec := by
  sequence_tactic Tactics.offset_window_closers [A172282] [A172282.P13547999118565601345.a, A172282.P2389526718549998927.a] []

end A172282

/-! ## A172282.P7740824812005294449

`(A144845(n)/A286515(n))²`
-/

namespace A172282.P7740824812005294449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A144845 n : ℚ) / (A286515 n : ℚ)) ^ 2

end

end A172282.P7740824812005294449

namespace A172282

/-- `(A144845(n)/A286515(n))²` -/
def P7740824812005294449.Spec : Prop :=
  ∀ n, P7740824812005294449.a n = (A172282 n : ℚ)

end A172282

/-! ## A172282.P2666710006260834243

`lcm(A166333(n), A176289(n))²`
-/

namespace A172282.P2666710006260834243
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A166333 n) (A176289 n) ^ 2

end

end A172282.P2666710006260834243

namespace A172282

/-- `lcm(A166333(n), A176289(n))²` -/
def P2666710006260834243.Spec : Prop :=
  ∀ n, (P2666710006260834243.a n : ℤ) = A172282 n

end A172282

/-! ## A172282.P2324970676689567475

`A027642(n)*A027642(gcd(n, A005843(n)))`
-/

namespace A172282.P2324970676689567475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027642 n * A027642 (Int.gcd (n : ℤ) (A005843 n))

end

end A172282.P2324970676689567475

namespace A172282

/-- `A027642(n)*A027642(gcd(n, A005843(n)))` -/
def P2324970676689567475.Spec : Prop :=
  ∀ n, P2324970676689567475.a n = A172282 n

end A172282

/-! ## A172282.P2317825074561132411

`A027642(n)*A027642(n%A000961(n+1))`
-/

namespace A172282.P2317825074561132411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027642 n * A027642 (Int.tmod (n : ℤ) (A000961 (n + 1))).toNat

end

end A172282.P2317825074561132411

namespace A172282

/-- `A027642(n)*A027642(n%A000961(n+1))` -/
def P2317825074561132411.Spec : Prop :=
  ∀ n, P2317825074561132411.a n = A172282 n

end A172282

/-! ## A172282.P2306859155951430368

`A164020(n*A266591(n))²`
-/

namespace A172282.P2306859155951430368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164020 ((n : ℤ) * A266591 n).toNat ^ 2

end

end A172282.P2306859155951430368

namespace A172282

/-- `A164020(n*A266591(n))²` -/
def P2306859155951430368.Spec : Prop :=
  ∀ n, P2306859155951430368.a n = A172282 n

end A172282

/-! ## A172282.P10300709157418542607

`(A089026(n+1)*A166120(n+1))²`
-/

namespace A172282.P10300709157418542607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A089026 (n + 1) * A166120 (n + 1)) ^ 2

end

end A172282.P10300709157418542607

namespace A172282

/-- `(A089026(n+1)*A166120(n+1))²` -/
def P10300709157418542607.Spec : Prop :=
  ∀ n, P10300709157418542607.a n = A172282 n

end A172282

/-! ## A172282.P4223079994022666618

`(A166120(n+1)*A166333(A166260(n+1)))²`
-/

namespace A172282.P4223079994022666618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A166120 (n + 1) * A166333 (A166260 (n + 1)).toNat) ^ 2

end

end A172282.P4223079994022666618

namespace A172282

/-- `(A166120(n+1)*A166333(A166260(n+1)))²` -/
def P4223079994022666618.Spec : Prop :=
  ∀ n, P4223079994022666618.a n = A172282 n

end A172282

/-! ## A172282.P10751104728575666413

`A166120(n+1)*A166333(A166260(n+1))*A027642(n)`
-/

namespace A172282.P10751104728575666413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166120 (n + 1) * A166333 (A166260 (n + 1)).toNat * A027642 n

end

end A172282.P10751104728575666413

namespace A172282

/-- `A166120(n+1)*A166333(A166260(n+1))*A027642(n)` -/
def P10751104728575666413.Spec : Prop :=
  ∀ n, P10751104728575666413.a n = A172282 n

end A172282

/-! ## A172282.P932868338929407382

`gcd(A141056(n), A164869(n))²`
-/

namespace A172282.P932868338929407382
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A141056 n) (A164869 n) ^ 2

end

end A172282.P932868338929407382

namespace A172282

/-- `gcd(A141056(n), A164869(n))²` -/
def P932868338929407382.Spec : Prop :=
  ∀ n, (P932868338929407382.a n : ℤ) = A172282 n

end A172282

/-! ## A172282.P10493074212741729704

`A141056(n)^A103424(A135517(n))`
-/

namespace A172282.P10493074212741729704
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A141056 n : ℚ) ^ (A103424 (A135517 n).toNat : ℤ)

end

end A172282.P10493074212741729704

namespace A172282

/-- `A141056(n)^A103424(A135517(n))` -/
def P10493074212741729704.Spec : Prop :=
  ∀ n, P10493074212741729704.a n = (A172282 n : ℚ)

end A172282

/-! ## A172282.P18124937969359914182

`(ratio[A034386(n)]*A166120(n+1))²`
-/

namespace A172282.P18124937969359914182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034386 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A166120 (n + 1) : ℚ)) ^ 2

end

end A172282.P18124937969359914182

namespace A172282

/-- `(ratio[A034386(n)]*A166120(n+1))²` -/
def P18124937969359914182.Spec : Prop :=
  ∀ n, P18124937969359914182.a n = (A172282 n : ℚ)

end A172282

/-! ## A172282.P1004755343517270577

`A085738(∑[n])²`
-/

namespace A172282.P1004755343517270577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085738 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A172282.P1004755343517270577

namespace A172282

/-- `A085738(∑[n])²` -/
def P1004755343517270577.Spec : Prop :=
  ∀ n, P1004755343517270577.a n = A172282 n

end A172282

/-! ## A172282.P15768285492569520461

`A162299(∑[n])²`
-/

namespace A172282.P15768285492569520461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162299 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A172282.P15768285492569520461

namespace A172282

/-- `A162299(∑[n])²` -/
def P15768285492569520461.Spec : Prop :=
  ∀ n, P15768285492569520461.a n = A172282 n

end A172282

/-!
# A172283: (-9,11) Pascal triangle.

The programs for A172283, the canonical program `A172283.P3502028127552367441` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172283 has offset 0).

The definition of A172283 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172283.P3502028127552367441

`T(n-1,k-1)+T(n-1,k)` with `a(0)=1, a(1)=-9, a(2)=11`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172283

/-- `T(n-1,k-1)+T(n-1,k)` -/
def P3502028127552367441.Spec : Prop :=
  ∀ n, P3502028127552367441.a n = A172283 n

theorem P3502028127552367441.correct : P3502028127552367441.Spec := by
  intro n
  simp only [A172283]

end A172283

/-! ## A172283.P15307696702803467898

`A007318(n)+10*A008482(n)`
-/

namespace A172283.P15307696702803467898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + 10 * A008482 n

end

end A172283.P15307696702803467898

namespace A172283

/-- `A007318(n)+10*A008482(n)` -/
def P15307696702803467898.Spec : Prop :=
  ∀ n, P15307696702803467898.a n = A172283 n

end A172283

/-! ## A172283.P2740058661229077104

`A007318(n)-10*A037012(n)`
-/

namespace A172283.P2740058661229077104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - 10 * A037012 n

end

end A172283.P2740058661229077104

namespace A172283

/-- `A007318(n)-10*A037012(n)` -/
def P2740058661229077104.Spec : Prop :=
  ∀ n, P2740058661229077104.a n = A172283 n

end A172283

/-! ## A172283.P259407985262056807

`Δ[A102363(n)]+10*A008482(n)`
-/

namespace A172283.P259407985262056807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 10 * A008482 n

end

end A172283.P259407985262056807

namespace A172283

/-- `Δ[A102363(n)]+10*A008482(n)` -/
def P259407985262056807.Spec : Prop :=
  ∀ n, P259407985262056807.a n = A172283 n

end A172283

/-!
# A172284: First positive zeros of Bessel function of order n rounded to nearest integer.

The programs for A172284, there is no canonical definition to state claims against.
-/

/-! ## A172284.P12627157760458924949

`comp[ceil(n^e/3)]`
-/

namespace A172284.P12627157760458924949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) ^ (Real.exp 1) / 3⌉

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A172284.P12627157760458924949

/-! ## A172284.P17196832225563120308

`floor(root(2*(n+1), 3)/cos(acot(1))+n)+1`
-/

namespace A172284.P17196832225563120308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * (n + 1) : ℝ) ^ (1 / (3 : ℝ)) / Real.cos (SequenceMachineLib.acot (1 : ℝ)) + (n : ℝ)⌋ + 1

end

end A172284.P17196832225563120308

/-! ## A172284.P13460408711411093764

`comp[∑[A292060(n)]]+1`
-/

namespace A172284.P13460408711411093764
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292060 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A172284.P13460408711411093764

/-! ## A172284.P7611653875461664294

`comp[∑[A311542(n)]]+2`
-/

namespace A172284.P7611653875461664294
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311542 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A172284.P7611653875461664294

/-! ## A172284.P4656290084177741404

`comp[∑[A311543(n)]]+2`
-/

namespace A172284.P4656290084177741404
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311543 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A172284.P4656290084177741404

/-! ## A172284.P8855551264453718086

`comp[∑[A311546(n)]]+2`
-/

namespace A172284.P8855551264453718086
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311546 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A172284.P8855551264453718086

/-! ## A172284.P17582984715653500655

`comp[∑[A311550(n)]]+2`
-/

namespace A172284.P17582984715653500655
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311550 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A172284.P17582984715653500655

/-! ## A172284.P2738797969157950779

`comp[∑[A311551(n)]]+2`
-/

namespace A172284.P2738797969157950779
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311551 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A172284.P2738797969157950779

/-! ## A172284.P16339859250230719059

`comp[∑[A000045(n+1)+3*n]]+2`
-/

namespace A172284.P16339859250230719059
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (3 * n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A172284.P16339859250230719059

/-! ## A172284.P7497045574492142561

`comp[∑[∑[A001222(24*n+7)+n]+1]-1]+2`
-/

namespace A172284.P7497045574492142561
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (24 * n + 7) + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A172284.P7497045574492142561

/-!
# A172285: a(n) = (5*2^n - 5*(-1)^n - 3*n*(-1)^n) / 9.

The programs for A172285, the canonical program `A172285.P115651559715046565` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172285 has offset 0).

The definition of A172285 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(5*2^n-5*(-1)^n-3*n*(-1)^n)/9` (program `A172285.P8628363043715513775`, by `A172285.P8628363043715513775.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172285.P8544432709488551756

`ogf((2x+x^2)/(1-3x^2-2x^3))`
-/

namespace A172285.P8544432709488551756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 1] [1, 0, -3, -2] n

end

end A172285.P8544432709488551756

namespace A172285

/-- `ogf((2x+x^2)/(1-3x^2-2x^3))` -/
def P8544432709488551756.Spec : Prop :=
  ∀ n, P8544432709488551756.a n = A172285 n

/-- Found by the tactic `generating_function`. -/
theorem P8544432709488551756.correct : P8544432709488551756.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A172285, Nat.add_sub_cancel, A172285.P8544432709488551756.a, A172285.P115651559715046565.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A172285

/-! ## A172285.P115651559715046565

`3*a(n-2)+2*a(n-3)` with `a(0)=0, a(1)=2, a(2)=1`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172285

/-- `3*a(n-2)+2*a(n-3)` -/
def P115651559715046565.Spec : Prop :=
  ∀ n, (P115651559715046565.a n : ℤ) = A172285 n

theorem P115651559715046565.correct : P115651559715046565.Spec := by
  intro n
  simp only [A172285]

end A172285

/-! ## A172285.P12255805064494927392

`A000079(n)-A053088(n)`
-/

namespace A172285.P12255805064494927392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - A053088 n

end

end A172285.P12255805064494927392

namespace A172285

/-- `A000079(n)-A053088(n)` -/
def P12255805064494927392.Spec : Prop :=
  ∀ n, P12255805064494927392.a n = A172285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12255805064494927392.correct : P12255805064494927392.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172285] [A172285.P12255805064494927392.a, A172285.P115651559715046565.a] [A000079, A000079.P10855139691139572931.a, A053088, A053088.P18334695315146648361.a]

end A172285

/-! ## A172285.P8628363043715513775

`(5*2^n-5*(-1)^n-3*n*(-1)^n)/9`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A172285.P8628363043715513775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 2 ^ n : ℤ) - 5 * (-1) ^ n - (3 * n : ℤ) * (-1) ^ n : ℚ) / 9

end

end A172285.P8628363043715513775

namespace A172285

/-- `(5*2^n-5*(-1)^n-3*n*(-1)^n)/9` -/
def P8628363043715513775.Spec : Prop :=
  ∀ n, P8628363043715513775.a n = (A172285 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8628363043715513775.correct : P8628363043715513775.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A172285, Nat.add_sub_cancel, A172285.P8628363043715513775.a, A172285.P115651559715046565.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A172285, Nat.add_sub_cancel, A172285.P8628363043715513775.a, A172285.P115651559715046565.a, SequenceMachineLib.memo_apply] at h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h2 h3 ⊢
      rw [← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A172285

/-! ## A172285.P13121113107856396167

`2*a(n-1)-(n+1)*(-1)^n` with `a(0)=0`
-/

namespace A172285.P13121113107856396167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * a (n - 1) - (n + 1 : ℤ) * (-1) ^ n

end

end A172285.P13121113107856396167

namespace A172285

/-- `2*a(n-1)-(n+1)*(-1)^n` -/
def P13121113107856396167.Spec : Prop :=
  ∀ n, P13121113107856396167.a n = A172285 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13121113107856396167.correct : P13121113107856396167.Spec := by
  sequence_tactic Tactics.keepers_merged [A172285] [A172285.P13121113107856396167.a, A172285.P115651559715046565.a] []

end A172285

/-! ## A172285.P16835712514257267959

`a(n-1)+a(n-1)-(n+1)/(-1)^n` with `a(0)=0`
-/

namespace A172285.P16835712514257267959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (a (n - 1) - (n + 1 : ℚ) / ((-1) ^ n : ℚ))

end

end A172285.P16835712514257267959

namespace A172285

/-- `a(n-1)+a(n-1)-(n+1)/(-1)^n` -/
def P16835712514257267959.Spec : Prop :=
  ∀ n, P16835712514257267959.a n = (A172285 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16835712514257267959.correct : P16835712514257267959.Spec := by
  sequence_tactic Tactics.offset_window_closers [A172285] [A172285.P16835712514257267959.a, A172285.P115651559715046565.a] []

end A172285

/-! ## A172285.P10614797398975918153

`2^(n-1)-a(n-1)+A128209(n)-1` with `a(0)=0`
-/

namespace A172285.P10614797398975918153
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - a (n - 1) + (A128209 n - 1 : ℚ)

end

end A172285.P10614797398975918153

namespace A172285

/-- `2^(n-1)-a(n-1)+A128209(n)-1` -/
def P10614797398975918153.Spec : Prop :=
  ∀ n, P10614797398975918153.a n = (A172285 n : ℚ)

end A172285

/-! ## A172285.P18135421708850250529

`2^(n-1)-a(n-1)+A153643(n)-2` with `a(0)=0`
-/

namespace A172285.P18135421708850250529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - a (n - 1) + (A153643 n - 2 : ℚ)

end

end A172285.P18135421708850250529

namespace A172285

/-- `2^(n-1)-a(n-1)+A153643(n)-2` -/
def P18135421708850250529.Spec : Prop :=
  ∀ n, P18135421708850250529.a n = (A172285 n : ℚ)

end A172285

/-! ## A172285.P7004072896428260563

`A172416(n)-A001057(n+1)`
-/

namespace A172285.P7004072896428260563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172416 n - A001057 (n + 1)

end

end A172285.P7004072896428260563

namespace A172285

/-- `A172416(n)-A001057(n+1)` -/
def P7004072896428260563.Spec : Prop :=
  ∀ n, P7004072896428260563.a n = A172285 n

end A172285

/-! ## A172285.P17492846660364420893

`2^(n-1)-a(n-1)+A005578(n)-char[A302402(n)]` with `a(0)=0`
-/

namespace A172285.P17492846660364420893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302402 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - a (n - 1) + (A005578 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) : ℚ)

end

end A172285.P17492846660364420893

namespace A172285

/-- `2^(n-1)-a(n-1)+A005578(n)-char[A302402(n)]` -/
def P17492846660364420893.Spec : Prop :=
  ∀ n, P17492846660364420893.a n = (A172285 n : ℚ)

end A172285

/-! ## A172285.P11406304549590395478

`2^(n-1)-a(n-1)+A113405(n+2)-Δ[A113405(n)]` with `a(0)=0`
-/

namespace A172285.P11406304549590395478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113405 n

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - a (n - 1) + (A113405 (n + 2) - (f1 (n + 1) - f1 n) : ℚ)

end

end A172285.P11406304549590395478

namespace A172285

/-- `2^(n-1)-a(n-1)+A113405(n+2)-Δ[A113405(n)]` -/
def P11406304549590395478.Spec : Prop :=
  ∀ n, P11406304549590395478.a n = (A172285 n : ℚ)

end A172285

/-! ## A172285.P5493475622229012931

`Δ[A172416(n)]`
-/

namespace A172285.P5493475622229012931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A172285.P5493475622229012931

namespace A172285

/-- `Δ[A172416(n)]` -/
def P5493475622229012931.Spec : Prop :=
  ∀ n, P5493475622229012931.a n = A172285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5493475622229012931.correct : P5493475622229012931.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172285] [A172285.P5493475622229012931.f1, A172285.P5493475622229012931.a, A172285.P115651559715046565.a] [A172416, A172416.P3227925176831080343.a]

end A172285

/-! ## A172285.P7118229542452580015

`2^n-A053088(n)`
-/

namespace A172285.P7118229542452580015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A053088 n

end

end A172285.P7118229542452580015

namespace A172285

/-- `2^n-A053088(n)` -/
def P7118229542452580015.Spec : Prop :=
  ∀ n, P7118229542452580015.a n = A172285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7118229542452580015.correct : P7118229542452580015.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172285] [A172285.P7118229542452580015.a, A172285.P115651559715046565.a] [A053088, A053088.P18334695315146648361.a]

end A172285

/-! ## A172285.P18022702235036035383

`Δ[2*a(n-1)-A001057(n)]` with `a(0)=1`
-/

namespace A172285.P18022702235036035383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1) - A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A172285.P18022702235036035383

namespace A172285

/-- `Δ[2*a(n-1)-A001057(n)]` -/
def P18022702235036035383.Spec : Prop :=
  ∀ n, P18022702235036035383.a n = A172285 n

end A172285

/-! ## A172285.P507537767483948944

`A103196(n)-A078008(n)`
-/

namespace A172285.P507537767483948944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103196 n - A078008 n

end

end A172285.P507537767483948944

namespace A172285

/-- `A103196(n)-A078008(n)` -/
def P507537767483948944.Spec : Prop :=
  ∀ n, P507537767483948944.a n = A172285 n

end A172285

/-! ## A172285.P12036475767986675021

`A053088(n+1)-A001045(n)`
-/

namespace A172285.P12036475767986675021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053088 (n + 1) - A001045 n

end

end A172285.P12036475767986675021

namespace A172285

/-- `A053088(n+1)-A001045(n)` -/
def P12036475767986675021.Spec : Prop :=
  ∀ n, P12036475767986675021.a n = A172285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12036475767986675021.correct : P12036475767986675021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172285] [A172285.P12036475767986675021.a, A172285.P115651559715046565.a] [A001045, A001045.P7867134490160464591.a, A053088, A053088.P18334695315146648361.a]

end A172285

/-! ## A172285.P11988063772329613313

`A172416(n+1)-A172416(n)`
-/

namespace A172285.P11988063772329613313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172416 (n + 1) - A172416 n

end

end A172285.P11988063772329613313

namespace A172285

/-- `A172416(n+1)-A172416(n)` -/
def P11988063772329613313.Spec : Prop :=
  ∀ n, P11988063772329613313.a n = A172285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11988063772329613313.correct : P11988063772329613313.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172285] [A172285.P11988063772329613313.a, A172285.P115651559715046565.a] [A172416, A172416.P3227925176831080343.a]

end A172285

/-! ## A172285.P14761521204662485951

`A113954(n+2)-A078008(n)`
-/

namespace A172285.P14761521204662485951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113954 (n + 2) - A078008 n

end

end A172285.P14761521204662485951

namespace A172285

/-- `A113954(n+2)-A078008(n)` -/
def P14761521204662485951.Spec : Prop :=
  ∀ n, P14761521204662485951.a n = A172285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14761521204662485951.correct : P14761521204662485951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172285] [A172285.P14761521204662485951.a, A172285.P115651559715046565.a] [A078008, A078008.P1209086084566211837.a, A113954, A113954.P4316137840645589250.a]

end A172285

/-! ## A172285.P4230570805154098593

`A103196(n)+A128209(n)-A052953(n)`
-/

namespace A172285.P4230570805154098593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103196 n + (A128209 n - A052953 n)

end

end A172285.P4230570805154098593

namespace A172285

/-- `A103196(n)+A128209(n)-A052953(n)` -/
def P4230570805154098593.Spec : Prop :=
  ∀ n, P4230570805154098593.a n = A172285 n

end A172285

/-! ## A172285.P14890845885122370136

`A001045(n)+A103196(n)-A001045(n+1)`
-/

namespace A172285.P14890845885122370136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 n + (A103196 n - A001045 (n + 1))

end

end A172285.P14890845885122370136

namespace A172285

/-- `A001045(n)+A103196(n)-A001045(n+1)` -/
def P14890845885122370136.Spec : Prop :=
  ∀ n, P14890845885122370136.a n = A172285 n

end A172285

/-!
# A172286: Numbers of circuits of length 2n in K_{n,n} (the complete bipartite graph on 2n vertices).

The programs for A172286, the canonical program `A172286.P14314927807427707660` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172286 has offset 1).

The definition of A172286 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A172286.P14314927807427707660

`2*(n+1)^(2*(n+1))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172286

/-- `2*(n+1)^(2*(n+1))` -/
def P14314927807427707660.Spec : Prop :=
  ∀ n, (P14314927807427707660.a n : ℤ) = A172286 (n + 1)

theorem P14314927807427707660.correct : P14314927807427707660.Spec := by
  intro n
  simp only [A172286, Nat.add_sub_cancel]

end A172286

/-! ## A172286.P16502759662030624998

`record[2*(-(n/2))^n]`
-/

namespace A172286.P16502759662030624998
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (-((n : ℚ) / 2)) ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A172286.P16502759662030624998

namespace A172286

/-- `record[2*(-(n/2))^n]` -/
def P16502759662030624998.Spec : Prop :=
  ∀ n, P16502759662030624998.a n = (A172286 (n + 1) : ℚ)

end A172286

/-! ## A172286.P12801484919996434370

`2*record[col(n)^col(n)]²`
-/

namespace A172286.P12801484919996434370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n ^ SequenceMachineLib.triCol n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A172286.P12801484919996434370

namespace A172286

/-- `2*record[col(n)^col(n)]²` -/
def P12801484919996434370.Spec : Prop :=
  ∀ n, (P12801484919996434370.a n : ℤ) = A172286 (n + 1)

end A172286

/-! ## A172286.P17253196587009793632

`2*(xor(n, -1)^(n+1))²`
-/

namespace A172286.P17253196587009793632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (Int.xor (n : ℤ) (-1) ^ (n + 1)) ^ 2

end

end A172286.P17253196587009793632

namespace A172286

/-- `2*(xor(n, -1)^(n+1))²` -/
def P17253196587009793632.Spec : Prop :=
  ∀ n, P17253196587009793632.a n = A172286 (n + 1)

end A172286

/-! ## A172286.P8754964146034495313

`2*runs[row(n)]²^(n+1)`
-/

namespace A172286.P8754964146034495313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n) ^ 2) ^ (n + 1)

end

end A172286.P8754964146034495313

namespace A172286

/-- `2*runs[row(n)]²^(n+1)` -/
def P8754964146034495313.Spec : Prop :=
  ∀ n, (P8754964146034495313.a n : ℤ) = A172286 (n + 1)

end A172286

/-!
# A172287: Primes p such that exactly one of 2p-3 and 3p-2 is prime.

The programs for A172287, there is no canonical definition to state claims against.
-/

/-! ## A172287.P11678236998645321615

`p?[A239217(record[A301676(n)])]`
-/

namespace A172287.P11678236998645321615
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301676 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239217 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172287.P11678236998645321615

/-!
# A172288: Square array A(n,k), n>=0, k>=0, read by antidiagonals: A(n,k) is the number of partitions of 2^2^n into powers of 2 less than or equal to 2^k.

The programs for A172288, there is no canonical definition to state claims against.
-/

/-! ## A172288.P13897857849888511189

`A194983(n+1)^A180662(n)!`
-/

namespace A172288.P13897857849888511189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194983 (n + 1) ^ Nat.factorial (A180662 n).toNat

end

end A172288.P13897857849888511189

/-! ## A172288.P5475538405111507067

`A194987(n+1)^A180662(n)!`
-/

namespace A172288.P5475538405111507067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194987 (n + 1) ^ Nat.factorial (A180662 n).toNat

end

end A172288.P5475538405111507067

/-! ## A172288.P5843382720415275627

`A195073(n+1)^A180662(n)!`
-/

namespace A172288.P5843382720415275627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195073 (n + 1) ^ Nat.factorial (A180662 n).toNat

end

end A172288.P5843382720415275627

/-! ## A172288.P8264703866130574264

`A210535(n+1)^A180662(n)!`
-/

namespace A172288.P8264703866130574264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210535 (n + 1) ^ Nat.factorial (A180662 n).toNat

end

end A172288.P8264703866130574264

/-! ## A172288.P9698742177345972354

`A194983(n+1)^A233543(n)!`
-/

namespace A172288.P9698742177345972354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194983 (n + 1) ^ Nat.factorial (A233543 n).toNat

end

end A172288.P9698742177345972354

/-!
# A172289: Partial sums of regular primes A007703.

The programs for A172289, there is no canonical definition to state claims against.
-/

/-! ## A172289.P14897482939445289313

`∑[A007703(1+n)]`
-/

namespace A172289.P14897482939445289313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007703 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172289.P14897482939445289313

/-! ## A172289.P3689052354617253222

`A007703(n+1)+a(n-1)` with `a(0)=3`
-/

namespace A172289.P3689052354617253222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A007703 (n + 1) + a (n - 1)

end

end A172289.P3689052354617253222

/-! ## A172289.P12906711678136049104

`∑[record[A007703(A323889(n))]]`
-/

namespace A172289.P12906711678136049104
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007703 (A323889 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172289.P12906711678136049104

/-! ## A172289.P14603396921254834220

`∑[record[A007703(A328399(n))]]`
-/

namespace A172289.P14603396921254834220
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007703 (A328399 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172289.P14603396921254834220

/-! ## A172289.P17962820576644074647

`∑[A000040(lt[A091888(n+2), 1]+2)]`
-/

namespace A172289.P17962820576644074647
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091888 (n + 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172289.P17962820576644074647

/-! ## A172289.P16707435182441237927

`∑[A000040(eq[1, A091888(n+2)+1]+2)]`
-/

namespace A172289.P16707435182441237927
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091888 (n + 2) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172289.P16707435182441237927

/-! ## A172289.P1324450775035020025

`∑[record[A007703(A065648(n))]]`
-/

namespace A172289.P1324450775035020025
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007703 (A065648 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172289.P1324450775035020025

/-! ## A172289.P642452287723500705

`∑[record[A007703(A102885(n))]]`
-/

namespace A172289.P642452287723500705
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007703 (A102885 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172289.P642452287723500705

/-! ## A172289.P13655171398042573713

`∑[record[A007703(A028920(n))]]`
-/

namespace A172289.P13655171398042573713
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007703 (A028920 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172289.P13655171398042573713

/-!
# A172290: Prime divisors of 2^1092-1, listed with multiplicities.

The programs for A172290, there is no canonical definition to state claims against.
-/

/-! ## A172290.P5350773927592015383

`p?[p?[A097218(n+2)]-A026144(n+2)]`
-/

namespace A172290.P5350773927592015383
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097218 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) - A026144 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172290.P5350773927592015383

/-! ## A172290.P18105686781475717933

`p?[A147806(n+1)+A147752(2*(n+2))]`
-/

namespace A172290.P18105686781475717933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147806 (n + 1) + A147752 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172290.P18105686781475717933

/-! ## A172290.P5368695711466294787

`A328298(A050342(n+1)+3)`
-/

namespace A172290.P5368695711466294787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328298 (A050342 (n + 1) + 3).toNat

end

end A172290.P5368695711466294787

/-! ## A172290.P6454533615854075877

`p?[A338854(A133488(n+1))+n]`
-/

namespace A172290.P6454533615854075877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338854 (A133488 (n + 1)).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A172290.P6454533615854075877

/-!
# A172292: Triangle read by rows: T(n, k) = (2*n+1)*(2*k+1), n>=1, 1<=k<=n.

The programs for A172292, the canonical program `A172292.P15210621315686720524` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172292 has offset 1).

The definition of A172292 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(row(n)+1)+1)*(2*(col(n)+1)+1)` (program `A172292.P15210621315686720524`, by `A172292.P15210621315686720524.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A172292.P15210621315686720524

`(2*(row(n)+1)+1)*(2*(col(n)+1)+1)`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A172292

/-- `(2*(row(n)+1)+1)*(2*(col(n)+1)+1)` -/
def P15210621315686720524.Spec : Prop :=
  ∀ n, (P15210621315686720524.a n : ℤ) = A172292 (n + 1)

theorem P15210621315686720524.correct : P15210621315686720524.Spec := by
  intro n
  simp only [A172292, Nat.add_sub_cancel]

end A172292

/-! ## A172292.P11894819362247455103

`2*A083487(C(row(n)+1, 2)+col(n)+1)+1`
-/

namespace A172292.P11894819362247455103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A083487 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) + 1

end

end A172292.P11894819362247455103

namespace A172292

/-- `2*A083487(C(row(n)+1, 2)+col(n)+1)+1` -/
def P11894819362247455103.Spec : Prop :=
  ∀ n, P11894819362247455103.a n = A172292 (n + 1)

end A172292

/-! ## A172292.P11830494661608215763

`A144562(C(row(n)+1, 2)+col(n)+1)*2+3`
-/

namespace A172292.P11830494661608215763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144562 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) * 2 + 3

end

end A172292.P11830494661608215763

namespace A172292

/-- `A144562(C(row(n)+1, 2)+col(n)+1)*2+3` -/
def P11830494661608215763.Spec : Prop :=
  ∀ n, P11830494661608215763.a n = A172292 (n + 1)

end A172292

/-! ## A172292.P16528801782945687668

`A155156(1+n)+1`
-/

namespace A172292.P16528801782945687668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155156 (1 + n) + 1

end

end A172292.P16528801782945687668

namespace A172292

/-- `A155156(1+n)+1` -/
def P16528801782945687668.Spec : Prop :=
  ∀ n, P16528801782945687668.a n = A172292 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16528801782945687668.correct : P16528801782945687668.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172292] [A172292.P16528801782945687668.a, A172292.P15210621315686720524.a] [A155156, A155156.P11088672852986007837.a]

end A172292

/-! ## A172292.P3946361654810226019

`A155151(n+1)-1`
-/

namespace A172292.P3946361654810226019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155151 (n + 1) - 1

end

end A172292.P3946361654810226019

namespace A172292

/-- `A155151(n+1)-1` -/
def P3946361654810226019.Spec : Prop :=
  ∀ n, P3946361654810226019.a n = A172292 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3946361654810226019.correct : P3946361654810226019.Spec := by
  intro n
  simp only [A172292, Nat.add_sub_cancel, A172292.P3946361654810226019.a, A172292.P15210621315686720524.a, A155151, A155151.P14048722157311829906.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172292

/-! ## A172292.P11252882940955182599

`A163676(n+1)+2`
-/

namespace A172292.P11252882940955182599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163676 (n + 1) + 2

end

end A172292.P11252882940955182599

namespace A172292

/-- `A163676(n+1)+2` -/
def P11252882940955182599.Spec : Prop :=
  ∀ n, P11252882940955182599.a n = A172292 (n + 1)

end A172292

/-! ## A172292.P8590724779314685808

`2*A083487(n+1)+1`
-/

namespace A172292.P8590724779314685808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A083487 (n + 1) + 1

end

end A172292.P8590724779314685808

namespace A172292

/-- `2*A083487(n+1)+1` -/
def P8590724779314685808.Spec : Prop :=
  ∀ n, P8590724779314685808.a n = A172292 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8590724779314685808.correct : P8590724779314685808.Spec := by
  intro n
  simp only [A172292, Nat.add_sub_cancel, A172292.P8590724779314685808.a, A172292.P15210621315686720524.a, A083487, A083487.P8449240486603242499.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172292

/-! ## A172292.P13959677330525207747

`2*A144650(n+1)-1`
-/

namespace A172292.P13959677330525207747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A144650 (n + 1) - 1

end

end A172292.P13959677330525207747

namespace A172292

/-- `2*A144650(n+1)-1` -/
def P13959677330525207747.Spec : Prop :=
  ∀ n, P13959677330525207747.a n = A172292 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13959677330525207747.correct : P13959677330525207747.Spec := by
  intro n
  simp only [A172292, Nat.add_sub_cancel, A172292.P13959677330525207747.a, A172292.P15210621315686720524.a, A144650, A144650.P1368958266719371934.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172292

/-! ## A172292.P2450103847045029071

`2*A144562(n+1)+3`
-/

namespace A172292.P2450103847045029071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A144562 (n + 1) + 3

end

end A172292.P2450103847045029071

namespace A172292

/-- `2*A144562(n+1)+3` -/
def P2450103847045029071.Spec : Prop :=
  ∀ n, P2450103847045029071.a n = A172292 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2450103847045029071.correct : P2450103847045029071.Spec := by
  intro n
  simp only [A172292, Nat.add_sub_cancel, A172292.P2450103847045029071.a, A172292.P15210621315686720524.a, A144562, A144562.P16025350127225318845.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172292

/-! ## A172292.P8906938698508449328

`2*A155705(n+1)-3`
-/

namespace A172292.P8906938698508449328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A155705 (n + 1) - 3

end

end A172292.P8906938698508449328

namespace A172292

/-- `2*A155705(n+1)-3` -/
def P8906938698508449328.Spec : Prop :=
  ∀ n, P8906938698508449328.a n = A172292 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8906938698508449328.correct : P8906938698508449328.Spec := by
  intro n
  simp only [A172292, Nat.add_sub_cancel, A172292.P8906938698508449328.a, A172292.P15210621315686720524.a, A155705, A155705.P4288212106648644331.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172292

/-! ## A172292.P4205431984277409832

`2*A154680(n+1)+5`
-/

namespace A172292.P4205431984277409832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A154680 (n + 1) + 5

end

end A172292.P4205431984277409832

namespace A172292

/-- `2*A154680(n+1)+5` -/
def P4205431984277409832.Spec : Prop :=
  ∀ n, P4205431984277409832.a n = A172292 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4205431984277409832.correct : P4205431984277409832.Spec := by
  intro n
  simp only [A172292, Nat.add_sub_cancel, A172292.P4205431984277409832.a, A172292.P15210621315686720524.a, A154680, A154680.P11179278242672813373.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172292

/-! ## A172292.P8040154456736068360

`2*A154681(n+1)-5`
-/

namespace A172292.P8040154456736068360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A154681 (n + 1) - 5

end

end A172292.P8040154456736068360

namespace A172292

/-- `2*A154681(n+1)-5` -/
def P8040154456736068360.Spec : Prop :=
  ∀ n, P8040154456736068360.a n = A172292 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8040154456736068360.correct : P8040154456736068360.Spec := by
  intro n
  simp only [A172292, Nat.add_sub_cancel, A172292.P8040154456736068360.a, A172292.P15210621315686720524.a, A154681, A154681.P7152750088420565166.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172292

/-! ## A172292.P17002389241928527841

`2*(A155546(n+1)+5)+1`
-/

namespace A172292.P17002389241928527841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A155546 (n + 1) + 5) + 1

end

end A172292.P17002389241928527841

namespace A172292

/-- `2*(A155546(n+1)+5)+1` -/
def P17002389241928527841.Spec : Prop :=
  ∀ n, P17002389241928527841.a n = A172292 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17002389241928527841.correct : P17002389241928527841.Spec := by
  intro n
  simp only [A172292, Nat.add_sub_cancel, A172292.P17002389241928527841.a, A172292.P15210621315686720524.a, A155546, A155546.P2386952917106834247.a, A154684, A154684.P4294763165931368592.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172292

/-! ## A172292.P7218388735686618236

`2*(A155551(n+1)+8)+3`
-/

namespace A172292.P7218388735686618236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A155551 (n + 1) + 8) + 3

end

end A172292.P7218388735686618236

namespace A172292

/-- `2*(A155551(n+1)+8)+3` -/
def P7218388735686618236.Spec : Prop :=
  ∀ n, P7218388735686618236.a n = A172292 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7218388735686618236.correct : P7218388735686618236.Spec := by
  intro n
  simp only [A172292, Nat.add_sub_cancel, A172292.P7218388735686618236.a, A172292.P15210621315686720524.a, A155551, A155551.P15753300162867372955.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172292

/-! ## A172292.P15018367174910650321

`A144650(n+1)+A083487(n+1)`
-/

namespace A172292.P15018367174910650321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144650 (n + 1) + A083487 (n + 1)

end

end A172292.P15018367174910650321

namespace A172292

/-- `A144650(n+1)+A083487(n+1)` -/
def P15018367174910650321.Spec : Prop :=
  ∀ n, P15018367174910650321.a n = A172292 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15018367174910650321.correct : P15018367174910650321.Spec := by
  intro n
  simp only [A172292, Nat.add_sub_cancel, A172292.P15018367174910650321.a, A172292.P15210621315686720524.a, A083487, A083487.P8449240486603242499.a, A144650, A144650.P1368958266719371934.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172292

/-! ## A172292.P11611059079512422988

`A155705(n+1)+A144562(n+1)`
-/

namespace A172292.P11611059079512422988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155705 (n + 1) + A144562 (n + 1)

end

end A172292.P11611059079512422988

namespace A172292

/-- `A155705(n+1)+A144562(n+1)` -/
def P11611059079512422988.Spec : Prop :=
  ∀ n, P11611059079512422988.a n = A172292 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11611059079512422988.correct : P11611059079512422988.Spec := by
  intro n
  simp only [A172292, Nat.add_sub_cancel, A172292.P11611059079512422988.a, A172292.P15210621315686720524.a, A144562, A144562.P16025350127225318845.a, A155705, A155705.P4288212106648644331.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172292

/-! ## A172292.P11425763296164004248

`A163657(n+1)+A144670(n+1)`
-/

namespace A172292.P11425763296164004248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163657 (n + 1) + A144670 (n + 1)

end

end A172292.P11425763296164004248

namespace A172292

/-- `A163657(n+1)+A144670(n+1)` -/
def P11425763296164004248.Spec : Prop :=
  ∀ n, P11425763296164004248.a n = A172292 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11425763296164004248.correct : P11425763296164004248.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172292] [A172292.P11425763296164004248.a, A172292.P15210621315686720524.a] [A144670, A144670.P15519066857371879371.a, A163657, A163657.P12720512025270475605.a, A324937, A324937.P12117470399023503512.a]

end A172292

/-! ## A172292.P195246451131905376

`A154681(n+1)+A154680(n+1)`
-/

namespace A172292.P195246451131905376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154681 (n + 1) + A154680 (n + 1)

end

end A172292.P195246451131905376

namespace A172292

/-- `A154681(n+1)+A154680(n+1)` -/
def P195246451131905376.Spec : Prop :=
  ∀ n, P195246451131905376.a n = A172292 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P195246451131905376.correct : P195246451131905376.Spec := by
  intro n
  simp only [A172292, Nat.add_sub_cancel, A172292.P195246451131905376.a, A172292.P15210621315686720524.a, A154680, A154680.P11179278242672813373.a, A154681, A154681.P7152750088420565166.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172292

/-! ## A172292.P13647701884530114496

`A154685(n+1)+A154684(n+1)`
-/

namespace A172292.P13647701884530114496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154685 (n + 1) + A154684 (n + 1)

end

end A172292.P13647701884530114496

namespace A172292

/-- `A154685(n+1)+A154684(n+1)` -/
def P13647701884530114496.Spec : Prop :=
  ∀ n, P13647701884530114496.a n = A172292 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13647701884530114496.correct : P13647701884530114496.Spec := by
  intro n
  simp only [A172292, Nat.add_sub_cancel, A172292.P13647701884530114496.a, A172292.P15210621315686720524.a, A154684, A154684.P4294763165931368592.a, A154685, A154685.P15243887039204204434.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172292

/-! ## A172292.P3983249998102700000

`A155724(n+1)+A154631(n+1)`
-/

namespace A172292.P3983249998102700000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155724 (n + 1) + A154631 (n + 1)

end

end A172292.P3983249998102700000

namespace A172292

/-- `A155724(n+1)+A154631(n+1)` -/
def P3983249998102700000.Spec : Prop :=
  ∀ n, P3983249998102700000.a n = A172292 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3983249998102700000.correct : P3983249998102700000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172292] [A172292.P3983249998102700000.a, A172292.P15210621315686720524.a] [A154631, A154631.P13348714221072917018.a, A155724, A155724.P13035978009969684852.a, A154685, A154685.P15243887039204204434.a]

end A172292

/-!
# A172293: a(n) = number of prime knots up to nine crossings with determinant 2n+1 and signature 0.

The programs for A172293, there is no canonical definition to state claims against.
-/

/-! ## A172293.P8621875339386861333

`C(A329614(A329666(n)), A329616(n+5))`
-/

namespace A172293.P8621875339386861333
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A329614 (A329666 n).toNat).toNat (A329616 (n + 5)).toNat

end

end A172293.P8621875339386861333

/-! ## A172293.P6611515080624520686

`A143152(A143173(n+1))%gcd(2, n)²`
-/

namespace A172293.P6611515080624520686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A143152 (A143173 (n + 1)).toNat) (Nat.gcd 2 n ^ 2 : ℤ)

end

end A172293.P6611515080624520686

/-! ## A172293.P1738149572732494055

`A185319(A163485(n))%A040005(n)`
-/

namespace A172293.P1738149572732494055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A185319 (A163485 n).toNat) (A040005 n)

end

end A172293.P1738149572732494055

/-! ## A172293.P14993212761430857462

`A000092(A177988(n+1))%A125266(n+1)`
-/

namespace A172293.P14993212761430857462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000092 (A177988 (n + 1)).toNat) (A125266 (n + 1))

end

end A172293.P14993212761430857462

/-! ## A172293.P4180643653003189471

`A095955(A070316(n+1))%A010685(A141214(2*n+1))`
-/

namespace A172293.P4180643653003189471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A095955 (A070316 (n + 1)).toNat) (A010685 (A141214 (2 * n + 1)).toNat)

end

end A172293.P4180643653003189471

/-!
# A172295: Partial sums of A023201.

The programs for A172295, the canonical program `A172295.P9584074146213077135` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A172295 has offset 1).

The definition of A172295 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9993 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A172295.P15623422646156164319

`∑[A023201(1+n)]`
-/

namespace A172295.P15623422646156164319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023201 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P15623422646156164319

namespace A172295

/-- `∑[A023201(1+n)]` -/
def P15623422646156164319.Spec : Prop :=
  ∀ n, P15623422646156164319.a n = A172295 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15623422646156164319.correct : P15623422646156164319.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A172295] [A172295.P15623422646156164319.f1, A172295.P15623422646156164319.a, A172295.P9584074146213077135.f2, A172295.P9584074146213077135.f1, A172295.P9584074146213077135.a] [A015914, A015914.P16999400420647426476.f1, A015914.P16999400420647426476.f2, A015914.P16999400420647426476.a, A023201, A023201.P15581086770608415372.f1, A023201.P15581086770608415372.a, A281006, A281006.P4753203276795461863.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A052928, A052928.P15665125645728880594.a]

end A172295

/-! ## A172295.P5590258716599156105

`∑[A087695(n+1)-3]`
-/

namespace A172295.P5590258716599156105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087695 (n + 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P5590258716599156105

namespace A172295

/-- `∑[A087695(n+1)-3]` -/
def P5590258716599156105.Spec : Prop :=
  ∀ n, P5590258716599156105.a n = A172295 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5590258716599156105.correct : P5590258716599156105.Spec := by
  intro n
  simp only [A172295, Nat.add_sub_cancel, A172295.P5590258716599156105.f1, A172295.P5590258716599156105.a, A172295.P9584074146213077135.f2, A172295.P9584074146213077135.f1, A172295.P9584074146213077135.a, A015914, A015914.P16999400420647426476.f1, A015914.P16999400420647426476.f2, A015914.P16999400420647426476.a, A087695, A087695.P4000952237766351123.a, A046117, A046117.P460302525211984613.a, A281006, A281006.P4753203276795461863.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A023201, A023201.P15581086770608415372.f1, A023201.P15581086770608415372.a, A052928, A052928.P15665125645728880594.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172295

/-! ## A172295.P8285815822791539260

`∑[A046117(n+1)-6]`
-/

namespace A172295.P8285815822791539260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046117 (n + 1) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P8285815822791539260

namespace A172295

/-- `∑[A046117(n+1)-6]` -/
def P8285815822791539260.Spec : Prop :=
  ∀ n, P8285815822791539260.a n = A172295 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8285815822791539260.correct : P8285815822791539260.Spec := by
  intro n
  simp only [A172295, Nat.add_sub_cancel, A172295.P8285815822791539260.f1, A172295.P8285815822791539260.a, A172295.P9584074146213077135.f2, A172295.P9584074146213077135.f1, A172295.P9584074146213077135.a, A015914, A015914.P16999400420647426476.f1, A015914.P16999400420647426476.f2, A015914.P16999400420647426476.a, A046117, A046117.P460302525211984613.a, A023201, A023201.P15581086770608415372.f1, A023201.P15581086770608415372.a, A281006, A281006.P4753203276795461863.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A052928, A052928.P15665125645728880594.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172295

/-! ## A172295.P4202090175182920296

`∑[2*A088763(n+1)-3]`
-/

namespace A172295.P4202090175182920296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A088763 (n + 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P4202090175182920296

namespace A172295

/-- `∑[2*A088763(n+1)-3]` -/
def P4202090175182920296.Spec : Prop :=
  ∀ n, P4202090175182920296.a n = A172295 (n + 1)

end A172295

/-! ## A172295.P4993687810504574527

`∑[A104010(n+1)/2-3]`
-/

namespace A172295.P4993687810504574527
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104010 (n + 1) : ℚ) / 2 - 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P4993687810504574527

namespace A172295

/-- `∑[A104010(n+1)/2-3]` -/
def P4993687810504574527.Spec : Prop :=
  ∀ n, P4993687810504574527.a n = (A172295 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4993687810504574527.correct : P4993687810504574527.Spec := by
  intro n
  simp only [A172295, Nat.add_sub_cancel, A172295.P4993687810504574527.f1, A172295.P4993687810504574527.a, A172295.P9584074146213077135.f2, A172295.P9584074146213077135.f1, A172295.P9584074146213077135.a, A015914, A015914.P16999400420647426476.f1, A015914.P16999400420647426476.f2, A015914.P16999400420647426476.a, A104010, A104010.P5743034670165287868.a, A087695, A087695.P4000952237766351123.a, A281006, A281006.P4753203276795461863.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A046117, A046117.P460302525211984613.a, A052928, A052928.P15665125645728880594.a, A023201, A023201.P15581086770608415372.f1, A023201.P15581086770608415372.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A172295

/-! ## A172295.P15166064141346830311

`∑[A111192(n+1)/A046117(n+1)]`
-/

namespace A172295.P15166064141346830311
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111192 (n + 1) : ℚ) / (A046117 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P15166064141346830311

namespace A172295

/-- `∑[A111192(n+1)/A046117(n+1)]` -/
def P15166064141346830311.Spec : Prop :=
  ∀ n, P15166064141346830311.a n = (A172295 (n + 1) : ℚ)

end A172295

/-! ## A172295.P18342550389791797743

`∑[A104010(n+1)%A046117(n+1)]`
-/

namespace A172295.P18342550389791797743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A104010 (n + 1)) (A046117 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P18342550389791797743

namespace A172295

/-- `∑[A104010(n+1)%A046117(n+1)]` -/
def P18342550389791797743.Spec : Prop :=
  ∀ n, P18342550389791797743.a n = A172295 (n + 1)

end A172295

/-! ## A172295.P9584074146213077135

`∑[p?[A015914(n+1)]]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A172295

/-- `∑[p?[A015914(n+1)]]` -/
def P9584074146213077135.Spec : Prop :=
  ∀ n, P9584074146213077135.a n = A172295 (n + 1)

theorem P9584074146213077135.correct : P9584074146213077135.Spec := by
  intro n
  simp only [A172295, Nat.add_sub_cancel]

end A172295

/-! ## A172295.P12203875721255315734

`∑[p?[A262084(n+1)]]`
-/

namespace A172295.P12203875721255315734
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262084 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P12203875721255315734

namespace A172295

/-- `∑[p?[A262084(n+1)]]` -/
def P12203875721255315734.Spec : Prop :=
  ∀ n, P12203875721255315734.a n = A172295 (n + 1)

end A172295

/-! ## A172295.P3445833598828098959

`∑[A156274(Δ[n²])]`
-/

namespace A172295.P3445833598828098959
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156274 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P3445833598828098959

namespace A172295

/-- `∑[A156274(Δ[n²])]` -/
def P3445833598828098959.Spec : Prop :=
  ∀ n, P3445833598828098959.a n = A172295 (n + 1)

end A172295

/-! ## A172295.P17872761321524695683

`∑[p?[p?[2*n+1]-6]]`
-/

namespace A172295.P17872761321524695683
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n) : ℤ) - 6

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P17872761321524695683

namespace A172295

/-- `∑[p?[p?[2*n+1]-6]]` -/
def P17872761321524695683.Spec : Prop :=
  ∀ n, P17872761321524695683.a n = A172295 (n + 1)

end A172295

/-! ## A172295.P10844873919575582043

`∑[p?[A086304(n+1)]]`
-/

namespace A172295.P10844873919575582043
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086304 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P10844873919575582043

namespace A172295

/-- `∑[p?[A086304(n+1)]]` -/
def P10844873919575582043.Spec : Prop :=
  ∀ n, P10844873919575582043.a n = A172295 (n + 1)

end A172295

/-! ## A172295.P4142336344513589157

`∑[p?[A118538(n+1)]]`
-/

namespace A172295.P4142336344513589157
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118538 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P4142336344513589157

namespace A172295

/-- `∑[p?[A118538(n+1)]]` -/
def P4142336344513589157.Spec : Prop :=
  ∀ n, P4142336344513589157.a n = A172295 (n + 1)

end A172295

/-! ## A172295.P17179032812303383794

`∑[p?[A172367(n+1)-2]]`
-/

namespace A172295.P17179032812303383794
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172367 (n + 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P17179032812303383794

namespace A172295

/-- `∑[p?[A172367(n+1)-2]]` -/
def P17179032812303383794.Spec : Prop :=
  ∀ n, P17179032812303383794.a n = A172295 (n + 1)

end A172295

/-! ## A172295.P5630816562708180267

`∑[p?[A000040(n+1)-6]]`
-/

namespace A172295.P5630816562708180267
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 6

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P5630816562708180267

namespace A172295

/-- `∑[p?[A000040(n+1)-6]]` -/
def P5630816562708180267.Spec : Prop :=
  ∀ n, P5630816562708180267.a n = A172295 (n + 1)

end A172295

/-! ## A172295.P12541713650027750953

`∑[p?[abs(4-A040976(n+5))]]`
-/

namespace A172295.P12541713650027750953
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |4 - A040976 (n + 5)|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P12541713650027750953

namespace A172295

/-- `∑[p?[abs(4-A040976(n+5))]]` -/
def P12541713650027750953.Spec : Prop :=
  ∀ n, P12541713650027750953.a n = A172295 (n + 1)

end A172295

/-! ## A172295.P18107162033263879088

`∑[p?[A282391(n+1)]]`
-/

namespace A172295.P18107162033263879088
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282391 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P18107162033263879088

namespace A172295

/-- `∑[p?[A282391(n+1)]]` -/
def P18107162033263879088.Spec : Prop :=
  ∀ n, P18107162033263879088.a n = A172295 (n + 1)

end A172295

/-! ## A172295.P2561508979147515000

`∑[A020482(A088763(n+1))]`
-/

namespace A172295.P2561508979147515000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020482 (A088763 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P2561508979147515000

namespace A172295

/-- `∑[A020482(A088763(n+1))]` -/
def P2561508979147515000.Spec : Prop :=
  ∀ n, P2561508979147515000.a n = A172295 (n + 1)

end A172295

/-! ## A172295.P1105708751075344764

`∑[record[A006530(A046364(n))]]`
-/

namespace A172295.P1105708751075344764
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A046364 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P1105708751075344764

namespace A172295

/-- `∑[record[A006530(A046364(n))]]` -/
def P1105708751075344764.Spec : Prop :=
  ∀ n, P1105708751075344764.a n = A172295 (n + 1)

end A172295

/-! ## A172295.P15164785961047827730

`∑[record[p?[A014963(n+1)-6]]]`
-/

namespace A172295.P15164785961047827730
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 1) - 6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172295.P15164785961047827730

namespace A172295

/-- `∑[record[p?[A014963(n+1)-6]]]` -/
def P15164785961047827730.Spec : Prop :=
  ∀ n, P15164785961047827730.a n = A172295 (n + 1)

end A172295

/-!
# A172296: Partial sums of Wagstaff numbers A000978.

The programs for A172296, there is no canonical definition to state claims against.
-/

/-! ## A172296.P12672664197417877768

`∑[A000978(1+n)]`
-/

namespace A172296.P12672664197417877768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000978 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172296.P12672664197417877768

/-! ## A172296.P7856919040445289483

`∑[A127965(n+1)+1]`
-/

namespace A172296.P7856919040445289483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127965 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172296.P7856919040445289483

/-! ## A172296.P17294544347335621147

`∑[A107036(n+2)]-1`
-/

namespace A172296.P17294544347335621147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107036 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A172296.P17294544347335621147

/-! ## A172296.P9190965021468559009

`∑[2*A127936(n+1)+1]`
-/

namespace A172296.P9190965021468559009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A127936 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172296.P9190965021468559009

/-! ## A172296.P8868664502077504823

`∑[2*A127963(n+1)-1]`
-/

namespace A172296.P8868664502077504823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A127963 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172296.P8868664502077504823

/-!
# A172297: Partial sums of A002234.

The programs for A172297, there is no canonical definition to state claims against.
-/

/-! ## A172297.P18412163531609212717

`∑[A002234(1+n)]`
-/

namespace A172297.P18412163531609212717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002234 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172297.P18412163531609212717

/-! ## A172297.P15607847932784527730

`A002234(n+1)+a(n-1)` with `a(0)=2`
-/

namespace A172297.P15607847932784527730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A002234 (n + 1) + a (n - 1)

end

end A172297.P15607847932784527730

/-! ## A172297.P2806027897593660593

`∑[record[A002234(A028920(n))]]`
-/

namespace A172297.P2806027897593660593
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002234 (A028920 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172297.P2806027897593660593

/-! ## A172297.P13858814756476989036

`∑[record[A002234(A033930(n))]]`
-/

namespace A172297.P13858814756476989036
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002234 (A033930 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172297.P13858814756476989036

/-! ## A172297.P11982722806109675469

`∑[record[A002234(A065648(n))]]`
-/

namespace A172297.P11982722806109675469
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002234 (A065648 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A172297.P11982722806109675469

/-!
# A172298: a(n) = A027641(n) * A164555(n).

The programs for A172298, there is no canonical definition to state claims against.
-/

/-! ## A172298.P13102267703419813782

`A027641(n)*A164555(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A172298.P13102267703419813782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027641 n * A164555 n

end

end A172298.P13102267703419813782

/-! ## A172298.P4909238552922993674

`A027641(n)^gcd(2, n)`
-/

namespace A172298.P4909238552922993674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027641 n ^ Nat.gcd 2 n

end

end A172298.P4909238552922993674

/-! ## A172298.P4263947170666691107

`A176327(n)²-char[1]`
-/

namespace A172298.P4263947170666691107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176327 n ^ 2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A172298.P4263947170666691107

/-! ## A172298.P4395168988785958474

`A164555(n)²*(-1)^n`
-/

namespace A172298.P4395168988785958474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164555 n ^ 2 * (-1) ^ n

end

end A172298.P4395168988785958474

/-! ## A172298.P6912710244394571742

`A027641(n)^A010695(n)`
-/

namespace A172298.P6912710244394571742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027641 n : ℚ) ^ (A010695 n : ℤ)

end

end A172298.P6912710244394571742

/-! ## A172298.P4831085336272981594

`A027641(n)^A040001(n)`
-/

namespace A172298.P4831085336272981594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027641 n : ℚ) ^ (A040001 n : ℤ)

end

end A172298.P4831085336272981594

/-! ## A172298.P17130054781673631579

`A027641(n)^A085058(n)`
-/

namespace A172298.P17130054781673631579
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027641 n : ℚ) ^ (A085058 n : ℤ)

end

end A172298.P17130054781673631579

/-! ## A172298.P16221225179048694197

`A159075(n)+A176327(n)²`
-/

namespace A172298.P16221225179048694197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159075 n + A176327 n ^ 2

end

end A172298.P16221225179048694197

/-! ## A172298.P8380292529670383646

`A027641(n)²*A033999(n)`
-/

namespace A172298.P8380292529670383646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027641 n ^ 2 * A033999 n

end

end A172298.P8380292529670383646

/-! ## A172298.P15133706253376196957

`A027641(n)*A176144(2*n)`
-/

namespace A172298.P15133706253376196957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027641 n * A176144 (2 * n)

end

end A172298.P15133706253376196957

/-!
# A172299: First differences of A172298.

The programs for A172299, there is no canonical definition to state claims against.
-/

/-! ## A172299.P7844191121833582747

`A172298(n+1)-A172298(n)`
-/

namespace A172299.P7844191121833582747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172298 (n + 1) - A172298 n

end

end A172299.P7844191121833582747

/-! ## A172299.P17678118268494552727

`Δ[A172298(n)]`
-/

namespace A172299.P17678118268494552727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172298 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A172299.P17678118268494552727

/-! ## A172299.P13436899139300572541

`Δ[A027641(n)^gcd(2, n)]`
-/

namespace A172299.P13436899139300572541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027641 n ^ Nat.gcd 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A172299.P13436899139300572541

/-! ## A172299.P5598929745903769381

`Δ[A176327(n)²-char[1]]`
-/

namespace A172299.P5598929745903769381
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176327 n ^ 2 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A172299.P5598929745903769381

/-! ## A172299.P9433052270821007080

`Δ[A027641(n)*A164555(n)]`
-/

namespace A172299.P9433052270821007080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027641 n * A164555 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A172299.P9433052270821007080

/-! ## A172299.P14179360157536922420

`Δ[A027641(n)^A040001(n)]`
-/

namespace A172299.P14179360157536922420
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027641 n : ℚ) ^ (A040001 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A172299.P14179360157536922420

/-! ## A172299.P9514029693284586452

`Δ[A027641(n)^A107286(n)]`
-/

namespace A172299.P9514029693284586452
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027641 n : ℚ) ^ (A107286 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A172299.P9514029693284586452

