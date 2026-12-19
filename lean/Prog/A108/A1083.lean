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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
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
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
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
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A108300: a(n) = 3*a(n-1) + a(n-2), with a(0) = 1, a(1) = 5.

The programs for A108300, the canonical program `A108300.P1521954395106743104` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108300 has offset 0).

The definition of A108300 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)+a(n-2)` (program `A108300.P1521954395106743104`, by `A108300.P1521954395106743104.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108300.P15008889305657381683

`ogf((1+2x)/(1-3x-x^2))`
-/

namespace A108300.P15008889305657381683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -3, -1] n

end

end A108300.P15008889305657381683

namespace A108300

/-- `ogf((1+2x)/(1-3x-x^2))` -/
def P15008889305657381683.Spec : Prop :=
  ∀ n, P15008889305657381683.a n = A108300 n

/-- Found by the tactic `generating_function`. -/
theorem P15008889305657381683.correct : P15008889305657381683.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108300, Nat.add_sub_cancel, A108300.P15008889305657381683.a, A108300.P1521954395106743104.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A108300

/-! ## A108300.P1521954395106743104

`3*a(n-1)+a(n-2)` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108300

/-- `3*a(n-1)+a(n-2)` -/
def P1521954395106743104.Spec : Prop :=
  ∀ n, (P1521954395106743104.a n : ℤ) = A108300 n

theorem P1521954395106743104.correct : P1521954395106743104.Spec := by
  intro n
  simp only [A108300]

end A108300

/-! ## A108300.P17204669885061661168

`A052924(n+1)-A052924(n)`
-/

namespace A108300.P17204669885061661168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052924 (n + 1) - A052924 n

end

end A108300.P17204669885061661168

namespace A108300

/-- `A052924(n+1)-A052924(n)` -/
def P17204669885061661168.Spec : Prop :=
  ∀ n, P17204669885061661168.a n = A108300 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17204669885061661168.correct : P17204669885061661168.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108300] [A108300.P17204669885061661168.a, A108300.P1521954395106743104.a] [A052924, A052924.P13041191417540024851.a]

end A108300

/-! ## A108300.P3841728509820067036

`lcm(3, a(n-1))+a(n-2)` with `a(0)=1, a(1)=5`
-/

namespace A108300.P3841728509820067036
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  Nat.lcm 3 (a (n - 1)) + a (n - 2)

end

end A108300.P3841728509820067036

namespace A108300

/-- `lcm(3, a(n-1))+a(n-2)` -/
def P3841728509820067036.Spec : Prop :=
  ∀ n, (P3841728509820067036.a n : ℤ) = A108300 n

end A108300

/-! ## A108300.P11135403336363296283

`3*a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A108300.P11135403336363296283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  3 * a (n - 1) - (-a (n - 2))

end

end A108300.P11135403336363296283

namespace A108300

/-- `3*a(n-1)-floor(-a(n-2))` -/
def P11135403336363296283.Spec : Prop :=
  ∀ n, P11135403336363296283.a n = A108300 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11135403336363296283.correct : P11135403336363296283.Spec := by
  sequence_tactic Tactics.keepers_merged [A108300] [A108300.P11135403336363296283.a, A108300.P1521954395106743104.a] []

end A108300

/-! ## A108300.P13794528588799683820

`Δ[a(n-2)+a(n-1)/(1-2/3)]` with `a(0)=1, a(1)=2`
-/

namespace A108300.P13794528588799683820
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (n - 2) + f1 (n - 1) / (1 - (2 : ℚ) / 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108300.P13794528588799683820

namespace A108300

/-- `Δ[a(n-2)+a(n-1)/(1-2/3)]` -/
def P13794528588799683820.Spec : Prop :=
  ∀ n, P13794528588799683820.a n = (A108300 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13794528588799683820.correct : P13794528588799683820.Spec := by
  sequence_tactic Tactics.offset_window_closers [A108300] [A108300.P13794528588799683820.f1, A108300.P13794528588799683820.a, A108300.P1521954395106743104.a] []

end A108300

/-! ## A108300.P1345751900578375646

`4*a(n-1)-(a(n-1)-a(n-2))` with `a(0)=1, a(1)=5`
-/

namespace A108300.P1345751900578375646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  4 * a (n - 1) - (a (n - 1) - a (n - 2))

end

end A108300.P1345751900578375646

namespace A108300

/-- `4*a(n-1)-(a(n-1)-a(n-2))` -/
def P1345751900578375646.Spec : Prop :=
  ∀ n, P1345751900578375646.a n = A108300 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1345751900578375646.correct : P1345751900578375646.Spec := by
  sequence_tactic Tactics.keepers_merged [A108300] [A108300.P1345751900578375646.a, A108300.P1521954395106743104.a] []

end A108300

/-! ## A108300.P2611024392065913189

`a(n-1)+a(n-1)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=5`
-/

namespace A108300.P2611024392065913189
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) + a (n - 2)))

end

end A108300.P2611024392065913189

namespace A108300

/-- `a(n-1)+a(n-1)+a(n-1)+a(n-2)` -/
def P2611024392065913189.Spec : Prop :=
  ∀ n, (P2611024392065913189.a n : ℤ) = A108300 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2611024392065913189.correct : P2611024392065913189.Spec := by
  intro n
  simp only [A108300, Nat.add_sub_cancel, A108300.P2611024392065913189.a, A108300.P1521954395106743104.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A108300

/-! ## A108300.P6493867645234263195

`Δ[A052924(n)]`
-/

namespace A108300.P6493867645234263195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052924 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108300.P6493867645234263195

namespace A108300

/-- `Δ[A052924(n)]` -/
def P6493867645234263195.Spec : Prop :=
  ∀ n, P6493867645234263195.a n = A108300 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6493867645234263195.correct : P6493867645234263195.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108300] [A108300.P6493867645234263195.f1, A108300.P6493867645234263195.a, A108300.P1521954395106743104.a] [A052924, A052924.P13041191417540024851.a]

end A108300

/-! ## A108300.P2848514735963003663

`∑[record[A107856(n+1)]]`
-/

namespace A108300.P2848514735963003663
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107856 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108300.P2848514735963003663

namespace A108300

/-- `∑[record[A107856(n+1)]]` -/
def P2848514735963003663.Spec : Prop :=
  ∀ n, P2848514735963003663.a n = A108300 n

end A108300

/-! ## A108300.P15431789772545910598

`abs(2-A134250(n+2))`
-/

namespace A108300.P15431789772545910598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A134250 (n + 2)|

end

end A108300.P15431789772545910598

namespace A108300

/-- `abs(2-A134250(n+2))` -/
def P15431789772545910598.Spec : Prop :=
  ∀ n, P15431789772545910598.a n = A108300 n

end A108300

/-! ## A108300.P13775167538452436940

`∑[A107856(2*n+3)]`
-/

namespace A108300.P13775167538452436940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107856 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108300.P13775167538452436940

namespace A108300

/-- `∑[A107856(2*n+3)]` -/
def P13775167538452436940.Spec : Prop :=
  ∀ n, P13775167538452436940.a n = A108300 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13775167538452436940.correct : P13775167538452436940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108300] [A108300.P13775167538452436940.f1, A108300.P13775167538452436940.a, A108300.P1521954395106743104.a] [A107856, A107856.P4372643739233997651.a]

end A108300

/-! ## A108300.P4190843640784582874

`Δ[A249579(4*n+2)]`
-/

namespace A108300.P4190843640784582874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249579 (4 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108300.P4190843640784582874

namespace A108300

/-- `Δ[A249579(4*n+2)]` -/
def P4190843640784582874.Spec : Prop :=
  ∀ n, P4190843640784582874.a n = A108300 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4190843640784582874.correct : P4190843640784582874.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108300] [A108300.P4190843640784582874.f1, A108300.P4190843640784582874.a, A108300.P1521954395106743104.a] [A249579, A249579.P2943114171069243972.a]

end A108300

/-! ## A108300.P7375623284306305505

`A282702(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A108300.P7375623284306305505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A282702 (n - 1) + a (n - 1)

end

end A108300.P7375623284306305505

namespace A108300

/-- `A282702(n-1)+a(n-1)` -/
def P7375623284306305505.Spec : Prop :=
  ∀ n, P7375623284306305505.a n = A108300 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7375623284306305505.correct : P7375623284306305505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108300] [A108300.P7375623284306305505.a, A108300.P1521954395106743104.a] [A282702, A282702.P14372766415453884995.a]

end A108300

/-! ## A108300.P16651005276770214549

`∑{#}[n+1, C(n+1, #)*A176737(#)]`
-/

namespace A108300.P16651005276770214549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A176737 k

end

end A108300.P16651005276770214549

namespace A108300

/-- `∑{#}[n+1, C(n+1, #)*A176737(#)]` -/
def P16651005276770214549.Spec : Prop :=
  ∀ n, P16651005276770214549.a n = A108300 n

end A108300

/-! ## A108300.P295561030014586989

`A006190(n)+A003688(n+1)`
-/

namespace A108300.P295561030014586989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006190 n + A003688 (n + 1)

end

end A108300.P295561030014586989

namespace A108300

/-- `A006190(n)+A003688(n+1)` -/
def P295561030014586989.Spec : Prop :=
  ∀ n, P295561030014586989.a n = A108300 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P295561030014586989.correct : P295561030014586989.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108300] [A108300.P295561030014586989.a, A108300.P1521954395106743104.a] [A003688, A003688.P16257799004263574507.a, A006190, A006190.P12879276129277905653.a]

end A108300

/-! ## A108300.P17156254755957818513

`A180148(n)-A006190(abs(1-n))`
-/

namespace A108300.P17156254755957818513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180148 n - A006190 |1 - (n : ℤ)|.toNat

end

end A108300.P17156254755957818513

namespace A108300

/-- `A180148(n)-A006190(abs(1-n))` -/
def P17156254755957818513.Spec : Prop :=
  ∀ n, P17156254755957818513.a n = A108300 n

end A108300

/-! ## A108300.P775285984672335560

`∑[A052924(n)]+2*A006190(n)`
-/

namespace A108300.P775285984672335560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052924 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * A006190 n

end

end A108300.P775285984672335560

namespace A108300

/-- `∑[A052924(n)]+2*A006190(n)` -/
def P775285984672335560.Spec : Prop :=
  ∀ n, P775285984672335560.a n = A108300 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P775285984672335560.correct : P775285984672335560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108300] [A108300.P775285984672335560.f1, A108300.P775285984672335560.a, A108300.P1521954395106743104.a] [A006190, A006190.P12879276129277905653.a, A052924, A052924.P13041191417540024851.a]

end A108300

/-! ## A108300.P15811628670364404854

`A010892(n)+Δ[2*A006189(n)]`
-/

namespace A108300.P15811628670364404854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006189 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 n + (f1 (n + 1) - f1 n)

end

end A108300.P15811628670364404854

namespace A108300

/-- `A010892(n)+Δ[2*A006189(n)]` -/
def P15811628670364404854.Spec : Prop :=
  ∀ n, P15811628670364404854.a n = A108300 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15811628670364404854.correct : P15811628670364404854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108300] [A108300.P15811628670364404854.f1, A108300.P15811628670364404854.a, A108300.P1521954395106743104.a] [A006189, A006189.P1038175083591752185.a, A010892, A010892.P4802983290749115514.a]

end A108300

/-! ## A108300.P14509264947621711369

`∑[2*A052906(n)-A052924(n)]`
-/

namespace A108300.P14509264947621711369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A052906 n - A052924 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108300.P14509264947621711369

namespace A108300

/-- `∑[2*A052906(n)-A052924(n)]` -/
def P14509264947621711369.Spec : Prop :=
  ∀ n, P14509264947621711369.a n = A108300 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14509264947621711369.correct : P14509264947621711369.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108300] [A108300.P14509264947621711369.f1, A108300.P14509264947621711369.a, A108300.P1521954395106743104.a] [A052906, A052906.P6195429938666532701.a, A052924, A052924.P13041191417540024851.a]

end A108300

/-!
# A108301: Digital sum of the Fermat number 2^(2^n) + 1.

The programs for A108301, there is no canonical definition to state claims against.
-/

/-! ## A108301.P6788399085880743444

`A065713(floor(2^(n-1)))+ceil(acot(n))`
-/

namespace A108301.P6788399085880743444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065713 ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋.toNat + ⌈SequenceMachineLib.acot (n : ℝ)⌉

end

end A108301.P6788399085880743444

/-! ## A108301.P2326005074615398306

`A065713(ceil(2^(n-1)))-(abs(1-n)-n)`
-/

namespace A108301.P2326005074615398306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065713 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat - (|1 - (n : ℤ)| - (n : ℤ))

end

end A108301.P2326005074615398306

/-! ## A108301.P16200333690923225815

`A158388(n)+A065713((2-C(2, n²))^(n-1))`
-/

namespace A108301.P16200333690923225815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n + A065713 (SequenceMachineLib.roundAway ((2 - (Nat.choose 2 (n ^ 2) : ℤ) : ℚ) ^ ((n : ℤ) - 1 : ℤ))).toNat

end

end A108301.P16200333690923225815

/-! ## A108301.P12577606191129956781

`A001370(2^n)+1`
-/

namespace A108301.P12577606191129956781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001370 (2 ^ n) + 1

end

end A108301.P12577606191129956781

/-! ## A108301.P10200558715866428179

`record[A001370(A001316(n))+1]`
-/

namespace A108301.P10200558715866428179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001370 (A001316 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108301.P10200558715866428179

/-!
# A108304: Number of set partitions of {1, ..., n} that avoid 3-crossings.

The programs for A108304, there is no canonical definition to state claims against.
-/

/-! ## A108304.P2544546078227862401

`A220913(n)-A210717(A091232(n))`
-/

namespace A108304.P2544546078227862401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220913 n - A210717 (A091232 n).toNat

end

end A108304.P2544546078227862401

/-! ## A108304.P14846292506860488587

`A220913(A095160(n))-char[9]`
-/

namespace A108304.P14846292506860488587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220913 (A095160 n).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A108304.P14846292506860488587

/-! ## A108304.P18357483682310644267

`A220913(A004860(n+1))-char[9]`
-/

namespace A108304.P18357483682310644267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220913 (A004860 (n + 1)).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A108304.P18357483682310644267

/-! ## A108304.P8725268796187347854

`A220913(A002998(n))-A035041(n)`
-/

namespace A108304.P8725268796187347854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220913 (A002998 n).toNat - A035041 n

end

end A108304.P8725268796187347854

/-! ## A108304.P4297847266431242344

`A220913(A002998(n))-A036640(n)`
-/

namespace A108304.P4297847266431242344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220913 (A002998 n).toNat - A036640 n

end

end A108304.P4297847266431242344

/-!
# A108305: Number of set partitions of {1, ..., n} that avoid 4-crossings.

The programs for A108305, there is no canonical definition to state claims against.
-/

/-! ## A108305.P16596525795045607018

`or(A141081(n), A243978(A014138(n)))`
-/

namespace A108305.P16596525795045607018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A141081 n) (A243978 (A014138 n).toNat)

end

end A108305.P16596525795045607018

/-! ## A108305.P17727966995720458244

`or(A243978(A014138(n)), A287256(n))`
-/

namespace A108305.P17727966995720458244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A243978 (A014138 n).toNat) (A287256 n)

end

end A108305.P17727966995720458244

/-! ## A108305.P16843565068538777192

`or(A243978(A014138(n)), A287668(n))`
-/

namespace A108305.P16843565068538777192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A243978 (A014138 n).toNat) (A287668 n)

end

end A108305.P16843565068538777192

/-! ## A108305.P14801623109247549369

`or(A141081(n), A325135(A108304(n)))`
-/

namespace A108305.P14801623109247549369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A141081 n) (A325135 (A108304 n).toNat)

end

end A108305.P14801623109247549369

/-! ## A108305.P13254309024620903387

`or(A141081(n), A141169(A328319(n)))`
-/

namespace A108305.P13254309024620903387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A141081 n) (A141169 (A328319 n).toNat)

end

end A108305.P13254309024620903387

/-!
# A108306: Expansion of (3*x+1)/(1-3*x-3*x^2).

The programs for A108306, the canonical program `A108306.P382534365414379543` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108306 has offset 0).

The definition of A108306 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+3x)/(1-3x-3x^2))` (program `A108306.P382534365414379543`, by `A108306.P382534365414379543.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108306.P382534365414379543

`ogf((1+3x)/(1-3x-3x^2))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108306

/-- `ogf((1+3x)/(1-3x-3x^2))` -/
def P382534365414379543.Spec : Prop :=
  ∀ n, P382534365414379543.a n = A108306 n

theorem P382534365414379543.correct : P382534365414379543.Spec := by
  intro n
  simp only [A108306]

end A108306

/-! ## A108306.P2854669205415179602

`3*a(n-1)+3*a(n-2)` with `a(0)=1, a(1)=6`
-/

namespace A108306.P2854669205415179602
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  3 * a (n - 1) + 3 * a (n - 2)

end

end A108306.P2854669205415179602

namespace A108306

/-- `3*a(n-1)+3*a(n-2)` -/
def P2854669205415179602.Spec : Prop :=
  ∀ n, (P2854669205415179602.a n : ℤ) = A108306 n

/-- Found by the tactic `generating_function`. -/
theorem P2854669205415179602.correct : P2854669205415179602.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108306, Nat.add_sub_cancel, A108306.P2854669205415179602.a, A108306.P382534365414379543.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A108306

/-! ## A108306.P1338069015505910774

`record[3*(T(n-1,k)+T(n-2,k))]` with `a(0)=1, a(1)=1`
-/

namespace A108306.P1338069015505910774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  3 * (SequenceMachineLib.triUp f1 n + SequenceMachineLib.triUp2 f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108306.P1338069015505910774

namespace A108306

/-- `record[3*(T(n-1,k)+T(n-2,k))]` -/
def P1338069015505910774.Spec : Prop :=
  ∀ n, (P1338069015505910774.a n : ℤ) = A108306 n

end A108306

/-! ## A108306.P8424968281711347584

`3*(a(n-1)+a(n-2))` with `a(0)=1, a(1)=6`
-/

namespace A108306.P8424968281711347584
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  3 * (a (n - 1) + a (n - 2))

end

end A108306.P8424968281711347584

namespace A108306

/-- `3*(a(n-1)+a(n-2))` -/
def P8424968281711347584.Spec : Prop :=
  ∀ n, (P8424968281711347584.a n : ℤ) = A108306 n

/-- Found by the tactic `generating_function`. -/
theorem P8424968281711347584.correct : P8424968281711347584.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108306, Nat.add_sub_cancel, A108306.P8424968281711347584.a, A108306.P382534365414379543.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A108306

/-! ## A108306.P798291728611795225

`3*(a(n-1)-floor(-a(n-2)))` with `a(0)=1, a(1)=6`

`floor` is left out, it is the identity on integers.
-/

namespace A108306.P798291728611795225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  3 * (a (n - 1) - (-a (n - 2)))

end

end A108306.P798291728611795225

namespace A108306

/-- `3*(a(n-1)-floor(-a(n-2)))` -/
def P798291728611795225.Spec : Prop :=
  ∀ n, P798291728611795225.a n = A108306 n

/-- Found by the tactic `generating_function`. -/
theorem P798291728611795225.correct : P798291728611795225.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108306, Nat.add_sub_cancel, A108306.P798291728611795225.a, A108306.P382534365414379543.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A108306

/-! ## A108306.P12492454413926488952

`3*(a(n-1)-(char[1]-a(n-2)))` with `a(0)=1, a(1)=6`
-/

namespace A108306.P12492454413926488952
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  3 * (a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2)))

end

end A108306.P12492454413926488952

namespace A108306

/-- `3*(a(n-1)-(char[1]-a(n-2)))` -/
def P12492454413926488952.Spec : Prop :=
  ∀ n, P12492454413926488952.a n = A108306 n

end A108306

/-! ## A108306.P1885211044663968291

`A134927(n+1)`
-/

namespace A108306.P1885211044663968291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134927 (n + 1)

end

end A108306.P1885211044663968291

namespace A108306

/-- `A134927(n+1)` -/
def P1885211044663968291.Spec : Prop :=
  ∀ n, P1885211044663968291.a n = A108306 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1885211044663968291.correct : P1885211044663968291.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108306] [A108306.P1885211044663968291.a, A108306.P382534365414379543.a] [A134927, A134927.P16958722895934101379.a]

end A108306

/-! ## A108306.P5764112885917387710

`floor(3*A180142(n)/2)`
-/

namespace A108306.P5764112885917387710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * ((A180142 n : ℚ) / 2)⌋

end

end A108306.P5764112885917387710

namespace A108306

/-- `floor(3*A180142(n)/2)` -/
def P5764112885917387710.Spec : Prop :=
  ∀ n, P5764112885917387710.a n = A108306 n

end A108306

/-! ## A108306.P17569284637797360827

`∑{#}[n, C(n, #)*A189732(#+1)]`
-/

namespace A108306.P17569284637797360827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A189732 (k + 1)

end

end A108306.P17569284637797360827

namespace A108306

/-- `∑{#}[n, C(n, #)*A189732(#+1)]` -/
def P17569284637797360827.Spec : Prop :=
  ∀ n, P17569284637797360827.a n = A108306 n

end A108306

/-! ## A108306.P8095743110155284641

`∑{#}[n+1, C(n+1, #)*A365824(#)]`
-/

namespace A108306.P8095743110155284641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A365824 k

end

end A108306.P8095743110155284641

namespace A108306

/-- `∑{#}[n+1, C(n+1, #)*A365824(#)]` -/
def P8095743110155284641.Spec : Prop :=
  ∀ n, P8095743110155284641.a n = A108306 n

end A108306

/-! ## A108306.P17185667254257687714

`A106435(n)+A030195(n+1)`
-/

namespace A108306.P17185667254257687714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106435 n + A030195 (n + 1)

end

end A108306.P17185667254257687714

namespace A108306

/-- `A106435(n)+A030195(n+1)` -/
def P17185667254257687714.Spec : Prop :=
  ∀ n, P17185667254257687714.a n = A108306 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17185667254257687714.correct : P17185667254257687714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108306] [A108306.P17185667254257687714.a, A108306.P382534365414379543.a] [A030195, A030195.P14060356971139714760.a, A106435, A106435.P7544487101135393436.a]

end A108306

/-! ## A108306.P3853827162033167558

`A106435(n+1)-A172012(n)`
-/

namespace A108306.P3853827162033167558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106435 (n + 1) - A172012 n

end

end A108306.P3853827162033167558

namespace A108306

/-- `A106435(n+1)-A172012(n)` -/
def P3853827162033167558.Spec : Prop :=
  ∀ n, P3853827162033167558.a n = A108306 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3853827162033167558.correct : P3853827162033167558.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108306] [A108306.P3853827162033167558.a, A108306.P382534365414379543.a] [A106435, A106435.P7544487101135393436.a, A172012, A172012.P13006306347062429257.a]

end A108306

/-! ## A108306.P13129567442884671957

`A125145(n)+2*A030195(n)`
-/

namespace A108306.P13129567442884671957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125145 n + 2 * A030195 n

end

end A108306.P13129567442884671957

namespace A108306

/-- `A125145(n)+2*A030195(n)` -/
def P13129567442884671957.Spec : Prop :=
  ∀ n, P13129567442884671957.a n = A108306 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13129567442884671957.correct : P13129567442884671957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108306] [A108306.P13129567442884671957.a, A108306.P382534365414379543.a] [A030195, A030195.P14060356971139714760.a, A125145, A125145.P8771103558545831814.a]

end A108306

/-! ## A108306.P13904568407110473875

`A202206(n+1)-∑[A202206(n)]`
-/

namespace A108306.P13904568407110473875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202206 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202206 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108306.P13904568407110473875

namespace A108306

/-- `A202206(n+1)-∑[A202206(n)]` -/
def P13904568407110473875.Spec : Prop :=
  ∀ n, P13904568407110473875.a n = A108306 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13904568407110473875.correct : P13904568407110473875.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108306] [A108306.P13904568407110473875.f1, A108306.P13904568407110473875.a, A108306.P382534365414379543.a] [A202206, A202206.P11998482121119376995.a]

end A108306

/-! ## A108306.P6130293457815097001

`A155116(n+1)-Δ[A030195(n)]`
-/

namespace A108306.P6130293457815097001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030195 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155116 (n + 1) - (f1 (n + 1) - f1 n)

end

end A108306.P6130293457815097001

namespace A108306

/-- `A155116(n+1)-Δ[A030195(n)]` -/
def P6130293457815097001.Spec : Prop :=
  ∀ n, P6130293457815097001.a n = A108306 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6130293457815097001.correct : P6130293457815097001.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108306] [A108306.P6130293457815097001.f1, A108306.P6130293457815097001.a, A108306.P382534365414379543.a] [A030195, A030195.P14060356971139714760.a, A155116, A155116.P6846200436500610728.a]

end A108306

/-! ## A108306.P6704257305780253935

`A202206(n+1)-A030195(n+1)`
-/

namespace A108306.P6704257305780253935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202206 (n + 1) - A030195 (n + 1)

end

end A108306.P6704257305780253935

namespace A108306

/-- `A202206(n+1)-A030195(n+1)` -/
def P6704257305780253935.Spec : Prop :=
  ∀ n, P6704257305780253935.a n = A108306 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6704257305780253935.correct : P6704257305780253935.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108306] [A108306.P6704257305780253935.a, A108306.P382534365414379543.a] [A030195, A030195.P14060356971139714760.a, A202206, A202206.P11998482121119376995.a]

end A108306

/-! ## A108306.P6402248420199268945

`A030195(n+1)+3*A030195(n)`
-/

namespace A108306.P6402248420199268945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030195 (n + 1) + 3 * A030195 n

end

end A108306.P6402248420199268945

namespace A108306

/-- `A030195(n+1)+3*A030195(n)` -/
def P6402248420199268945.Spec : Prop :=
  ∀ n, P6402248420199268945.a n = A108306 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6402248420199268945.correct : P6402248420199268945.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108306] [A108306.P6402248420199268945.a, A108306.P382534365414379543.a] [A030195, A030195.P14060356971139714760.a]

end A108306

/-! ## A108306.P14088256082351506929

`A106435(n)-(A030195(n)-A125145(n))`
-/

namespace A108306.P14088256082351506929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106435 n - (A030195 n - A125145 n)

end

end A108306.P14088256082351506929

namespace A108306

/-- `A106435(n)-(A030195(n)-A125145(n))` -/
def P14088256082351506929.Spec : Prop :=
  ∀ n, P14088256082351506929.a n = A108306 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14088256082351506929.correct : P14088256082351506929.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108306] [A108306.P14088256082351506929.a, A108306.P382534365414379543.a] [A030195, A030195.P14060356971139714760.a, A106435, A106435.P7544487101135393436.a, A125145, A125145.P8771103558545831814.a]

end A108306

/-! ## A108306.P11354629560112185306

`A189737(n+2)/3`
-/

namespace A108306.P11354629560112185306
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A189737 (n + 2) : ℚ) / 3

end

end A108306.P11354629560112185306

namespace A108306

/-- `A189737(n+2)/3` -/
def P11354629560112185306.Spec : Prop :=
  ∀ n, P11354629560112185306.a n = (A108306 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11354629560112185306.correct : P11354629560112185306.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108306] [A108306.P11354629560112185306.a, A108306.P382534365414379543.a] [A189737, A189737.P971851253199739709.a]

end A108306

/-! ## A108306.P13802048741473262681

`A125145(n+1)-A106435(n+1)`
-/

namespace A108306.P13802048741473262681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125145 (n + 1) - A106435 (n + 1)

end

end A108306.P13802048741473262681

namespace A108306

/-- `A125145(n+1)-A106435(n+1)` -/
def P13802048741473262681.Spec : Prop :=
  ∀ n, P13802048741473262681.a n = A108306 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13802048741473262681.correct : P13802048741473262681.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108306] [A108306.P13802048741473262681.a, A108306.P382534365414379543.a] [A106435, A106435.P7544487101135393436.a, A125145, A125145.P8771103558545831814.a]

end A108306

/-!
# A108307: Number of set partitions of {1, ..., n} that avoid enhanced 3-crossings (or enhanced 3-nestings).

The programs for A108307, there is no canonical definition to state claims against.
-/

/-! ## A108307.P7341664460373409444

`∑{#}[n, C(n, #)*A059710(#)]`
-/

namespace A108307.P7341664460373409444
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A059710 k

end

end A108307.P7341664460373409444

/-! ## A108307.P13725070115163300706

`A275605(n)-A070109(n!)`
-/

namespace A108307.P13725070115163300706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275605 n - A070109 (Nat.factorial n)

end

end A108307.P13725070115163300706

/-! ## A108307.P11653191299542663125

`A275605(n)-A070109(-∏[n-C(2, n+2)])`
-/

namespace A108307.P11653191299542663125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.choose 2 (n + 2) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275605 n - A070109 (-(∏ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A108307.P11653191299542663125

/-! ## A108307.P3802377161413136003

`A110656(A151288(n)+A083706(n))`
-/

namespace A108307.P3802377161413136003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (A151288 n + A083706 n).toNat

end

end A108307.P3802377161413136003

/-!
# A108308: Expansion of 1/(1-x^2*c(2*x)), c(x) the g.f. of A000108.

The programs for A108308, there is no canonical definition to state claims against.
-/

/-! ## A108308.P10704905615777086647

`A008617(A090595(n)+1-n)`
-/

namespace A108308.P10704905615777086647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008617 (A090595 n + (1 - (n : ℤ))).toNat

end

end A108308.P10704905615777086647

/-! ## A108308.P8944310218383126291

`ceil(A100196(A371018(n)+2)/ϕ)-1`
-/

namespace A108308.P8944310218383126291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A100196 (A371018 n + 2).toNat : ℝ) / Real.goldenRatio⌉ - 1

end

end A108308.P8944310218383126291

/-!
# A108309: Consider the triangle of odd numbers where the n-th row has the next n odd numbers. The sequence is the number of primes in the n-th row.

The programs for A108309, there is no canonical definition to state claims against.
-/

/-! ## A108309.P12307815150480260046

`A094189(n+1)+A089610(n+1)%A028310(n)`
-/

namespace A108309.P12307815150480260046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094189 (n + 1) + Int.tmod (A089610 (n + 1)) (A028310 n)

end

end A108309.P12307815150480260046

/-! ## A108309.P17527590192365054402

`Δ[fp[round(sqrt(p?[2*n+1]))]]`
-/

namespace A108309.P17527590192365054402
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n) : ℝ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A108309.P17527590192365054402

/-! ## A108309.P8448359644541275635

`Δ[fp[A248170(n+2)]]`
-/

namespace A108309.P8448359644541275635
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248170 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A108309.P8448359644541275635

/-! ## A108309.P4778725498443252581

`Δ[fp[A343541(n+2)]]`
-/

namespace A108309.P4778725498443252581
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343541 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A108309.P4778725498443252581

/-! ## A108309.P16020414979879341385

`Δ[A000720(abs(1-(n²+n))+1)]`
-/

namespace A108309.P16020414979879341385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (|1 - (n ^ 2 + n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108309.P16020414979879341385

/-! ## A108309.P6862977512306418965

`Δ[A000720(A182047(n))]%(n+1)²`
-/

namespace A108309.P6862977512306418965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A182047 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) ((n + 1) ^ 2 : ℤ)

end

end A108309.P6862977512306418965

/-! ## A108309.P2072679612579900549

`Δ[A061395(A182047(n))]%A016813(n)`
-/

namespace A108309.P2072679612579900549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A182047 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A016813 n)

end

end A108309.P2072679612579900549

/-! ## A108309.P6777735230567997978

`Δ[A061395(3*A182047(n))]`
-/

namespace A108309.P6777735230567997978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (3 * A182047 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108309.P6777735230567997978

/-! ## A108309.P4000053720722411635

`Δ[A278617(∑[n]+1)]`
-/

namespace A108309.P4000053720722411635
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278617 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108309.P4000053720722411635

/-! ## A108309.P7959318451247883871

`Δ[A084360(∑[2*n]+1)]`
-/

namespace A108309.P7959318451247883871
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084360 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108309.P7959318451247883871

/-! ## A108309.P16903605215534899702

`Δ[A099802(A179865(n+1))]`
-/

namespace A108309.P16903605215534899702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099802 (A179865 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108309.P16903605215534899702

/-! ## A108309.P13857244171328928781

`Δ[A082650(A103505(n+1))]`
-/

namespace A108309.P13857244171328928781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082650 (A103505 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108309.P13857244171328928781

/-! ## A108309.P2890464232208662224

`Δ[A082650(∑[A316571(n+1)])]`
-/

namespace A108309.P2890464232208662224
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316571 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082650 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108309.P2890464232208662224

/-!
# A108310: Successive maxima of log(n#)/n where n# is the product of the primes less than n.

The programs for A108310, there is no canonical definition to state claims against.
-/

/-! ## A108310.P11285417669859582833

`A252398(1+n)`
-/

namespace A108310.P11285417669859582833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252398 (1 + n)

end

end A108310.P11285417669859582833

/-! ## A108310.P3665643255809414829

`record[A252398(A008619(A014681(n)))]`
-/

namespace A108310.P3665643255809414829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252398 (A008619 (A014681 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108310.P3665643255809414829

/-! ## A108310.P13497370072771178314

`record[A252398(A004525(A263449(n)))]`
-/

namespace A108310.P13497370072771178314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252398 (A004525 (A263449 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108310.P13497370072771178314

/-! ## A108310.P8452724086941163893

`record[A252398(A052938(A230865(n)))]`
-/

namespace A108310.P8452724086941163893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252398 (A052938 (A230865 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108310.P8452724086941163893

/-! ## A108310.P12118594401858753503

`record[A252398(A052938(A131380(n)))]`
-/

namespace A108310.P12118594401858753503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252398 (A052938 (A131380 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108310.P12118594401858753503

/-! ## A108310.P7421288983009276059

`record[A252398(A008619(A008611(n)))]`
-/

namespace A108310.P7421288983009276059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252398 (A008619 (A008611 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108310.P7421288983009276059

/-! ## A108310.P17925048710189997362

`record[A252398(A094727(A008619(n)))]`
-/

namespace A108310.P17925048710189997362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252398 (A094727 (A008619 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108310.P17925048710189997362

/-!
# A108312: Integers n such that 10^n + 27 is prime.

The programs for A108312, there is no canonical definition to state claims against.
-/

/-! ## A108312.P261420465293715314

`eq[A034137(A033873(n)), A057427(n)]`
-/

namespace A108312.P261420465293715314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034137 (A033873 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108312.P261420465293715314

/-!
# A108313: Sum of primes q with prime(n) < q < 2*prime(n).

The programs for A108313, there is no canonical definition to state claims against.
-/

/-! ## A108313.P17833751644060113284

`A063955(A100484(n+1))`
-/

namespace A108313.P17833751644060113284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063955 (A100484 (n + 1)).toNat

end

end A108313.P17833751644060113284

/-! ## A108313.P4080944380183269226

`A294487(A072055(n+1))`
-/

namespace A108313.P4080944380183269226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294487 (A072055 (n + 1)).toNat

end

end A108313.P4080944380183269226

/-! ## A108313.P266278036941961538

`A073837(A000040(n+1))-A000040(n+1)`
-/

namespace A108313.P266278036941961538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073837 (A000040 (n + 1)).toNat - A000040 (n + 1)

end

end A108313.P266278036941961538

/-! ## A108313.P8703019098848261719

`A179545(n+1)-A179628(n)`
-/

namespace A108313.P8703019098848261719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179545 (n + 1) - A179628 n

end

end A108313.P8703019098848261719

/-! ## A108313.P17728396837165190342

`A341700(A390240(n))`
-/

namespace A108313.P17728396837165190342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341700 (A390240 n).toNat

end

end A108313.P17728396837165190342

/-!
# A108314: Sum of primes p with n^2 < p < (n+1)^2.

The programs for A108314, there is no canonical definition to state claims against.
-/

/-! ## A108314.P7882922633586170461

`A320688(n+1)+(n+1)²*A014085(n+1)`
-/

namespace A108314.P7882922633586170461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320688 (n + 1) + ((n + 1) ^ 2 : ℤ) * A014085 (n + 1)

end

end A108314.P7882922633586170461

/-! ## A108314.P4532905609067924145

`Δ[A139562(1+n)]`
-/

namespace A108314.P4532905609067924145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139562 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108314.P4532905609067924145

/-! ## A108314.P17365885688474389588

`A139562(n+2)-A139562(n+1)`
-/

namespace A108314.P17365885688474389588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139562 (n + 2) - A139562 (n + 1)

end

end A108314.P17365885688474389588

/-! ## A108314.P13706522142646360977

`Δ[A007504(∑[A014085(n)])]`
-/

namespace A108314.P13706522142646360977
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014085 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108314.P13706522142646360977

/-! ## A108314.P9654741652482353385

`Δ[A007504(A038107(1+n))]`
-/

namespace A108314.P9654741652482353385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A038107 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108314.P9654741652482353385

/-! ## A108314.P1997003209399773055

`Δ[A007504(A000720((1+n)²))]`
-/

namespace A108314.P1997003209399773055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A000720 ((1 + n) ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108314.P1997003209399773055

/-! ## A108314.P9830294861006886931

`Δ[A034387((n+1)²)]`
-/

namespace A108314.P9830294861006886931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108314.P9830294861006886931

/-! ## A108314.P10234306294279430959

`Δ[A158662((n+1)²)]`
-/

namespace A108314.P10234306294279430959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158662 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108314.P10234306294279430959

/-! ## A108314.P9682414830005812657

`Δ[A063960(2*(n+1)²)]`
-/

namespace A108314.P9682414830005812657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063960 (2 * (n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108314.P9682414830005812657

/-!
# A108316: Least k such that (k*n)^2 + k*n -1 and (k*n)^2 + k*n +1 are twin primes.

The programs for A108316, there is no canonical definition to state claims against.
-/

/-! ## A108316.P14126197274620402107

`A006968(A140356(n)+A064879(3*n))`
-/

namespace A108316.P14126197274620402107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006968 (A140356 n + A064879 (3 * n)).toNat

end

end A108316.P14126197274620402107

/-! ## A108316.P4319287233995309952

`A284569(A090165(n)+A007368(n))`
-/

namespace A108316.P4319287233995309952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284569 (A090165 n + A007368 n).toNat

end

end A108316.P4319287233995309952

/-! ## A108316.P16710476061521844431

`A333267(A130321(n)+A024958(n+1))`
-/

namespace A108316.P16710476061521844431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333267 (A130321 n + A024958 (n + 1)).toNat

end

end A108316.P16710476061521844431

/-! ## A108316.P16967583357589585545

`gcd(A124914(n+1), A284121(A220398(n+1)))`
-/

namespace A108316.P16967583357589585545
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A124914 (n + 1)) (A284121 (A220398 (n + 1)).toNat)

end

end A108316.P16967583357589585545

/-!
# A108318: Numbers k such that (k+1)*k^k - 1 is prime.

The programs for A108318, there is no canonical definition to state claims against.
-/

/-! ## A108318.P16059829839238889642

`A283314(n)+A029931(A017984(n))`
-/

namespace A108318.P16059829839238889642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283314 n + A029931 (A017984 n).toNat

end

end A108318.P16059829839238889642

/-! ## A108318.P8958946841337119616

`A325368(n+1)+A089851(A210540(n))`
-/

namespace A108318.P8958946841337119616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325368 (n + 1) + A089851 (A210540 n).toNat

end

end A108318.P8958946841337119616

/-! ## A108318.P13980845178881275124

`A102450(A371726(n)+A166401(n+1))`
-/

namespace A108318.P13980845178881275124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102450 (A371726 n + A166401 (n + 1)).toNat

end

end A108318.P13980845178881275124

/-! ## A108318.P12296460308757175167

`A000196(or(A003147(n+1), A261134(n)))`
-/

namespace A108318.P12296460308757175167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (Int.lor (A003147 (n + 1)) (A261134 n)).toNat

end

end A108318.P12296460308757175167

/-! ## A108318.P14695911974223209529

`A056239(A035079(n)*A138370(3*n+4))`
-/

namespace A108318.P14695911974223209529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A035079 n * A138370 (3 * n + 4)).toNat

end

end A108318.P14695911974223209529

/-!
# A108319: Numbers of the form (2^i)*(3^j)*(7^k), with i, j, k >= 0.

The programs for A108319, there is no canonical definition to state claims against.
-/

/-! ## A108319.P5619105654540561151

`∩[A002473(n+1), A219174(n+1)]`
-/

namespace A108319.P5619105654540561151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219174 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P5619105654540561151

/-! ## A108319.P9729350980263313122

`∩[A051038(n+1), A219174(n+1)]`
-/

namespace A108319.P9729350980263313122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051038 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219174 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P9729350980263313122

/-! ## A108319.P9998601775996355560

`∩[A002473(n+1), A318400(n+1)]`
-/

namespace A108319.P9998601775996355560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318400 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P9998601775996355560

/-! ## A108319.P12238624291864636799

`∩[A051038(n+1), A318400(n+1)]`
-/

namespace A108319.P12238624291864636799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051038 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318400 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P12238624291864636799

/-! ## A108319.P7968922889052072949

`∩[A084034(n+1), A219174(n+1)]`
-/

namespace A108319.P7968922889052072949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219174 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P7968922889052072949

/-! ## A108319.P7317307607338208862

`∩[A084034(n+1), A318400(n+1)]`
-/

namespace A108319.P7317307607338208862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318400 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P7317307607338208862

/-! ## A108319.P13103586730483145166

`∩[A080197(n+1), A219174(n+1)]`
-/

namespace A108319.P13103586730483145166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080197 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219174 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P13103586730483145166

/-! ## A108319.P1191161980594404238

`∩[A080197(n+1), A318400(n+1)]`
-/

namespace A108319.P1191161980594404238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080197 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318400 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P1191161980594404238

/-! ## A108319.P13671274750220544393

`∩[A033637(n+1), A318400(n+1)]`
-/

namespace A108319.P13671274750220544393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033637 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318400 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P13671274750220544393

/-! ## A108319.P15487183869034382865

`∩[A080681(n+1), A219174(n+1)]`
-/

namespace A108319.P15487183869034382865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080681 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219174 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P15487183869034382865

/-! ## A108319.P8189116068862602985

`∩[A080681(n+1), A318400(n+1)]`
-/

namespace A108319.P8189116068862602985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080681 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318400 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P8189116068862602985

/-! ## A108319.P3095318726418289315

`∩[A080682(n+1), A219174(n+1)]`
-/

namespace A108319.P3095318726418289315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080682 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219174 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P3095318726418289315

/-! ## A108319.P2854326427543917497

`∩[A033620(n+1), A219174(n+1)]`
-/

namespace A108319.P2854326427543917497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033620 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219174 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P2854326427543917497

/-! ## A108319.P4238206573301096875

`∩[A002473(n+1), A201010(n+1)]`
-/

namespace A108319.P4238206573301096875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201010 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P4238206573301096875

/-! ## A108319.P9615547431790245235

`∩[A201010(n+1), A342950(n+1)]`
-/

namespace A108319.P9615547431790245235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201010 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342950 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P9615547431790245235

/-! ## A108319.P16585999721422582516

`∩[A080683(n+1), A219174(n+1)]`
-/

namespace A108319.P16585999721422582516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219174 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P16585999721422582516

/-! ## A108319.P303364909480899347

`∩[A122260(n+1), A219174(n+1)]`
-/

namespace A108319.P303364909480899347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122260 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219174 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108319.P303364909480899347

/-! ## A108319.P2759181855345708164

`filter[A002473(n+1), A364252(#)]`
-/

namespace A108319.P2759181855345708164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A364252 (f1 j).toNat = 1) n)

end

end A108319.P2759181855345708164

/-! ## A108319.P9429759851201785149

`filter[A033620(n+1), A364252(#)]`
-/

namespace A108319.P9429759851201785149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033620 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A364252 (f1 j).toNat = 1) n)

end

end A108319.P9429759851201785149

/-! ## A108319.P18127772920492940979

`filter[A051038(n+1), A364252(#)]`
-/

namespace A108319.P18127772920492940979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051038 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A364252 (f1 j).toNat = 1) n)

end

end A108319.P18127772920492940979

/-!
# A108320: Numbers k such that 609 * 10^k - 1 is prime.

The programs for A108320, there is no canonical definition to state claims against.
-/

/-! ## A108320.P14025598289523046683

`∑[A304098(A353401(n)!)]`
-/

namespace A108320.P14025598289523046683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304098 (Nat.factorial (A353401 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108320.P14025598289523046683

/-! ## A108320.P1149256218228173000

`record[A003983(record[A290208(n)])]`
-/

namespace A108320.P1149256218228173000
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290208 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003983 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108320.P1149256218228173000

/-! ## A108320.P10663587299949106123

`∑[A242639(A049885(n+1))]`
-/

namespace A108320.P10663587299949106123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242639 (A049885 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108320.P10663587299949106123

/-! ## A108320.P14963489308355290007

`A117592(A159308(n))+A001129(n)`
-/

namespace A108320.P14963489308355290007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117592 (A159308 n).toNat + A001129 n

end

end A108320.P14963489308355290007

/-!
# A108321: a(n) = n^2 if n^2 is not the difference of two primes; otherwise a(n) = 0.

The programs for A108321, the canonical program `A108321.P5991281429611494977` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108321 has offset 0).

The definition of A108321 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108321.P5991281429611494977

`(n+1)²-A106546(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A108321

/-- `(n+1)²-A106546(n+1)` -/
def P5991281429611494977.Spec : Prop :=
  ∀ n, P5991281429611494977.a n = A108321 n

theorem P5991281429611494977.correct : P5991281429611494977.Spec := by
  intro n
  simp only [A108321]

end A108321

/-! ## A108321.P4940883262699152403

`((1+n)*A355450(n+1))²`
-/

namespace A108321.P4940883262699152403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n : ℤ) * A355450 (n + 1)) ^ 2

end

end A108321.P4940883262699152403

namespace A108321

/-- `((1+n)*A355450(n+1))²` -/
def P4940883262699152403.Spec : Prop :=
  ∀ n, P4940883262699152403.a n = A108321 n

end A108321

/-! ## A108321.P10550465921335930757

`(n+1)²-∑{e}[A300817(n+1), ((n+1)/#)²]`
-/

namespace A108321.P10550465921335930757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300817 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) - ∑ p ∈ Nat.primeFactors (f1 n).natAbs, ((n + 1 : ℚ) / (Nat.factorization (f1 n).natAbs p : ℚ)) ^ 2

end

end A108321.P10550465921335930757

namespace A108321

/-- `(n+1)²-∑{e}[A300817(n+1), ((n+1)/#)²]` -/
def P10550465921335930757.Spec : Prop :=
  ∀ n, P10550465921335930757.a n = (A108321 n : ℚ)

end A108321

/-! ## A108321.P10979878985785688848

`A080335(n)*A355450(n+1)`
-/

namespace A108321.P10979878985785688848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080335 n * A355450 (n + 1)

end

end A108321.P10979878985785688848

namespace A108321

/-- `A080335(n)*A355450(n+1)` -/
def P10979878985785688848.Spec : Prop :=
  ∀ n, P10979878985785688848.a n = A108321 n

end A108321

/-! ## A108321.P6031915574335718161

`A081346(n)*A355450(n+1)`
-/

namespace A108321.P6031915574335718161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081346 n * A355450 (n + 1)

end

end A108321.P6031915574335718161

namespace A108321

/-- `A081346(n)*A355450(n+1)` -/
def P6031915574335718161.Spec : Prop :=
  ∀ n, P6031915574335718161.a n = A108321 n

end A108321

/-! ## A108321.P12525439820547099466

`A081351(n)*A355450(n+1)`
-/

namespace A108321.P12525439820547099466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081351 n * A355450 (n + 1)

end

end A108321.P12525439820547099466

namespace A108321

/-- `A081351(n)*A355450(n+1)` -/
def P12525439820547099466.Spec : Prop :=
  ∀ n, P12525439820547099466.a n = A108321 n

end A108321

/-! ## A108321.P64904991084068148

`A086955(n)*A355450(n+1)`
-/

namespace A108321.P64904991084068148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086955 n * A355450 (n + 1)

end

end A108321.P64904991084068148

namespace A108321

/-- `A086955(n)*A355450(n+1)` -/
def P64904991084068148.Spec : Prop :=
  ∀ n, P64904991084068148.a n = A108321 n

end A108321

/-! ## A108321.P11200022546686216290

`A000290(A355450(n+1)*(n+1))`
-/

namespace A108321.P11200022546686216290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A355450 (n + 1) * (n + 1 : ℤ)).toNat

end

end A108321.P11200022546686216290

namespace A108321

/-- `A000290(A355450(n+1)*(n+1))` -/
def P11200022546686216290.Spec : Prop :=
  ∀ n, P11200022546686216290.a n = A108321 n

end A108321

/-! ## A108321.P14712012634850702526

`A085046(n+1)*A355450(n+1)`
-/

namespace A108321.P14712012634850702526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085046 (n + 1) * A355450 (n + 1)

end

end A108321.P14712012634850702526

namespace A108321

/-- `A085046(n+1)*A355450(n+1)` -/
def P14712012634850702526.Spec : Prop :=
  ∀ n, P14712012634850702526.a n = A108321 n

end A108321

/-! ## A108321.P4516748058642148170

`A085960(n+1)*A355450(n+1)`
-/

namespace A108321.P4516748058642148170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085960 (n + 1) * A355450 (n + 1)

end

end A108321.P4516748058642148170

namespace A108321

/-- `A085960(n+1)*A355450(n+1)` -/
def P4516748058642148170.Spec : Prop :=
  ∀ n, P4516748058642148170.a n = A108321 n

end A108321

/-! ## A108321.P11052287389370336252

`A091519(n+1)*A355450(n+1)`
-/

namespace A108321.P11052287389370336252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091519 (n + 1) * A355450 (n + 1)

end

end A108321.P11052287389370336252

namespace A108321

/-- `A091519(n+1)*A355450(n+1)` -/
def P11052287389370336252.Spec : Prop :=
  ∀ n, P11052287389370336252.a n = A108321 n

end A108321

/-! ## A108321.P5616381147876145679

`A110349(n+1)*A355450(n+1)`
-/

namespace A108321.P5616381147876145679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110349 (n + 1) * A355450 (n + 1)

end

end A108321.P5616381147876145679

namespace A108321

/-- `A110349(n+1)*A355450(n+1)` -/
def P5616381147876145679.Spec : Prop :=
  ∀ n, P5616381147876145679.a n = A108321 n

end A108321

/-! ## A108321.P8033240632000448509

`A152020(n+1)*A355450(n+1)`
-/

namespace A108321.P8033240632000448509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152020 (n + 1) * A355450 (n + 1)

end

end A108321.P8033240632000448509

namespace A108321

/-- `A152020(n+1)*A355450(n+1)` -/
def P8033240632000448509.Spec : Prop :=
  ∀ n, P8033240632000448509.a n = A108321 n

end A108321

/-! ## A108321.P12127172819801427173

`A162395(n+1)*A355450(n+1)`
-/

namespace A108321.P12127172819801427173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162395 (n + 1) * A355450 (n + 1)

end

end A108321.P12127172819801427173

namespace A108321

/-- `A162395(n+1)*A355450(n+1)` -/
def P12127172819801427173.Spec : Prop :=
  ∀ n, P12127172819801427173.a n = A108321 n

end A108321

/-! ## A108321.P14536171186301418252

`A183207(n+1)*A355450(n+1)`
-/

namespace A108321.P14536171186301418252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183207 (n + 1) * A355450 (n + 1)

end

end A108321.P14536171186301418252

namespace A108321

/-- `A183207(n+1)*A355450(n+1)` -/
def P14536171186301418252.Spec : Prop :=
  ∀ n, P14536171186301418252.a n = A108321 n

end A108321

/-! ## A108321.P10232556395225625449

`A328407(n+1)*A355450(n+1)`
-/

namespace A108321.P10232556395225625449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328407 (n + 1) * A355450 (n + 1)

end

end A108321.P10232556395225625449

namespace A108321

/-- `A328407(n+1)*A355450(n+1)` -/
def P10232556395225625449.Spec : Prop :=
  ∀ n, P10232556395225625449.a n = A108321 n

end A108321

/-! ## A108321.P2357017911023948754

`A347535(n+1)*A355450(n+1)`
-/

namespace A108321.P2357017911023948754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347535 (n + 1) * A355450 (n + 1)

end

end A108321.P2357017911023948754

namespace A108321

/-- `A347535(n+1)*A355450(n+1)` -/
def P2357017911023948754.Spec : Prop :=
  ∀ n, P2357017911023948754.a n = A108321 n

end A108321

/-! ## A108321.P12580696849999049926

`∑{#}[1, A355450(A028310(n)+1)*(n+1)*C(n, #)]`
-/

namespace A108321.P12580696849999049926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A355450 (A028310 n + 1).toNat * (n + 1 : ℤ) * (Nat.choose n k : ℤ)

end

end A108321.P12580696849999049926

namespace A108321

/-- `∑{#}[1, A355450(A028310(n)+1)*(n+1)*C(n, #)]` -/
def P12580696849999049926.Spec : Prop :=
  ∀ n, P12580696849999049926.a n = A108321 n

end A108321

/-! ## A108321.P53838115860082658

`A106545(n+1)+A106547(n+1)-A106548(n+1)`
-/

namespace A108321.P53838115860082658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106545 (n + 1) + (A106547 (n + 1) - A106548 (n + 1))

end

end A108321.P53838115860082658

namespace A108321

/-- `A106545(n+1)+A106547(n+1)-A106548(n+1)` -/
def P53838115860082658.Spec : Prop :=
  ∀ n, P53838115860082658.a n = A108321 n

end A108321

/-! ## A108321.P1665216993645657105

`xor(∑[A214682(2*n+1)], A106546(n+1))`
-/

namespace A108321.P1665216993645657105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214682 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (∑ j ∈ Finset.range (n + 1), f1 j) (A106546 (n + 1))

end

end A108321.P1665216993645657105

namespace A108321

/-- `xor(∑[A214682(2*n+1)], A106546(n+1))` -/
def P1665216993645657105.Spec : Prop :=
  ∀ n, P1665216993645657105.a n = A108321 n

end A108321

/-!
# A108322: "Binary prime squares": a(n) = n^2 written in base 2 and interpreted as a base-10 number, if that number is prime; a(n) = 0 otherwise.

The programs for A108322, there is no canonical definition to state claims against.
-/

/-! ## A108322.P17417374732436886208

`A007088((n+1)²)*A010052(A219173(n+1))`
-/

namespace A108322.P17417374732436886208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 ((n + 1) ^ 2) * A010052 (A219173 (n + 1)).toNat

end

end A108322.P17417374732436886208

/-! ## A108322.P541834428750569257

`A010052(A219173(n+1))*A056143(A028378(n))`
-/

namespace A108322.P541834428750569257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A219173 (n + 1)).toNat * A056143 (A028378 n).toNat

end

end A108322.P541834428750569257

/-! ## A108322.P2851793640701598475

`A001737(C(A065183(n), A131762(n+1)))`
-/

namespace A108322.P2851793640701598475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001737 (Nat.choose (A065183 n).toNat (A131762 (n + 1)).toNat)

end

end A108322.P2851793640701598475

/-! ## A108322.P5738508517261082325

`A007088(C(A050399(n+1), A050429(n+1)))`
-/

namespace A108322.P5738508517261082325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (Nat.choose (A050399 (n + 1)).toNat (A050429 (n + 1)).toNat)

end

end A108322.P5738508517261082325

/-!
# A108323: "Binary prime squares": squares whose binary expansions, read as decimal expansions, are primes.

The programs for A108323, there is no canonical definition to state claims against.
-/

/-! ## A108323.P118339781645319764

`A001737(A108325(1+n))`
-/

namespace A108323.P118339781645319764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001737 (A108325 (1 + n)).toNat

end

end A108323.P118339781645319764

/-! ## A108323.P2326381428125610898

`A108322(A108325(n+1))`
-/

namespace A108323.P2326381428125610898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108322 (A108325 (n + 1)).toNat

end

end A108323.P2326381428125610898

/-! ## A108323.P1297531513549049105

`∩[A020449(n+1), A001737(n)]`
-/

namespace A108323.P1297531513549049105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020449 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001737 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108323.P1297531513549049105

/-! ## A108323.P18200931935746009669

`A007088(A108324(n+1))`
-/

namespace A108323.P18200931935746009669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A108324 (n + 1)).toNat

end

end A108323.P18200931935746009669

/-!
# A108324: "Binary prime squares": squares whose binary expansions, read as decimal expansions, are primes.

The programs for A108324, there is no canonical definition to state claims against.
-/

/-! ## A108324.P12325010938424456821

`A108325(1+n)²`
-/

namespace A108324.P12325010938424456821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108325 (1 + n) ^ 2

end

end A108324.P12325010938424456821

/-! ## A108324.P4068556637566678754

`A108325(n+1)^2`
-/

namespace A108324.P4068556637566678754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108325 (n + 1) ^ 2

end

end A108324.P4068556637566678754

/-! ## A108324.P4888935482463863750

`A000290(A108325(n+1))`
-/

namespace A108324.P4888935482463863750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A108325 (n + 1)).toNat

end

end A108324.P4888935482463863750

/-! ## A108324.P12023502755034434475

`A002620(2*A108325(n+1))`
-/

namespace A108324.P12023502755034434475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (2 * A108325 (n + 1)).toNat

end

end A108324.P12023502755034434475

/-! ## A108324.P1516519778573693349

`∩[n², A036952(n+1)]`
-/

namespace A108324.P1516519778573693349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036952 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108324.P1516519778573693349

/-!
# A108325: "Binary prime squares": values of k for which k^2, expressed in base two and read as a decimal number, is a prime.

The programs for A108325, there is no canonical definition to state claims against.
-/

/-! ## A108325.P1041057552198661625

`sqrt(A108324(1+n))`
-/

namespace A108325.P1041057552198661625
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A108324 (1 + n) : ℝ)

end

end A108325.P1041057552198661625

/-! ## A108325.P18346687396843193785

`root(A108324(n+1), 2)`
-/

namespace A108325.P18346687396843193785
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A108324 (n + 1) : ℝ) ^ (1 / (2 : ℝ))

end

end A108325.P18346687396843193785

/-! ## A108325.P5519605945098772843

`lt[1, A108322(n+1)]+1`
-/

namespace A108325.P5519605945098772843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108322 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A108325.P5519605945098772843

/-! ## A108325.P5196394396723326456

`A052410(A108324(n+1))`
-/

namespace A108325.P5196394396723326456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (A108324 (n + 1)).toNat

end

end A108325.P5196394396723326456

/-! ## A108325.P14055967903772998206

`A018851(A108324(n+1))`
-/

namespace A108325.P14055967903772998206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018851 (A108324 (n + 1)).toNat

end

end A108325.P14055967903772998206

/-!
# A108327: Integers n such that 10^n-21 is a prime number.

The programs for A108327, there is no canonical definition to state claims against.
-/

/-! ## A108327.P10447961866844071522

`A194383(A203840(n+1))`
-/

namespace A108327.P10447961866844071522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194383 (A203840 (n + 1)).toNat

end

end A108327.P10447961866844071522

/-!
# A108328: Integers k such that 10^k - 23 is a prime number.

The programs for A108328, there is no canonical definition to state claims against.
-/

/-! ## A108328.P8897485770054089991

`record[A256598(A383641(n+1)+1)]`
-/

namespace A108328.P8897485770054089991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256598 (A383641 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108328.P8897485770054089991

/-! ## A108328.P12025153952172022272

`A348748(A328316(n)+A092046(n+1))`
-/

namespace A108328.P12025153952172022272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348748 (A328316 n + A092046 (n + 1)).toNat

end

end A108328.P12025153952172022272

/-!
# A108329: Integers k such that 10^k - 27 is prime.

The programs for A108329, there is no canonical definition to state claims against.
-/

/-! ## A108329.P16781449425830621961

`val(Δ[A176987(n+1)], 2)`
-/

namespace A108329.P16781449425830621961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176987 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A108329.P16781449425830621961

/-!
# A108333: Numbers k such that the string 97101k is prime.

The programs for A108333, there is no canonical definition to state claims against.
-/

/-! ## A108333.P18446404713710499144

`A326774(A326788(n+3)+A134914(2*n+3))`
-/

namespace A108333.P18446404713710499144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326774 (A326788 (n + 3) + A134914 (2 * n + 3)).toNat

end

end A108333.P18446404713710499144

/-!
# A108334: Numbers k such that the string 10197k is prime.

The programs for A108334, there is no canonical definition to state claims against.
-/

/-! ## A108334.P4213162233841470584

`A002267(comp[∑[A001190(n)]])`
-/

namespace A108334.P4213162233841470584
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001190 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002267 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A108334.P4213162233841470584

/-! ## A108334.P10926528440406475437

`filter[A002267(n+3), A286726(#)]`
-/

namespace A108334.P10926528440406475437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002267 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A286726 (f1 j).toNat = 1) n)

end

end A108334.P10926528440406475437

/-!
# A108335: A084202 read mod 4.

The programs for A108335, there is no canonical definition to state claims against.
-/

/-! ## A108335.P10936937276155510974

`and(3, A084202(n))`
-/

namespace A108335.P10936937276155510974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (A084202 n)

end

end A108335.P10936937276155510974

/-! ## A108335.P17452891417594947683

`(A084202(n)+A020707(n))%4`
-/

namespace A108335.P17452891417594947683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A084202 n + A020707 n) 4

end

end A108335.P17452891417594947683

/-! ## A108335.P14240694027807675779

`A010873(A084202(n)+A064200(2*(n+2)))`
-/

namespace A108335.P14240694027807675779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A084202 n + A064200 (2 * (n + 2))).toNat

end

end A108335.P14240694027807675779

/-! ## A108335.P6630565180072522676

`A010873(A235098(n+1)+A084202(n))`
-/

namespace A108335.P6630565180072522676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A235098 (n + 1) + A084202 n).toNat

end

end A108335.P6630565180072522676

/-! ## A108335.P12505279368286581307

`A010873(A084202(n)+A035287(n+1))`
-/

namespace A108335.P12505279368286581307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A084202 n + A035287 (n + 1)).toNat

end

end A108335.P12505279368286581307

/-!
# A108336: Unique sequence of 1's and 0's such that (Sum_{n >= 0} a(n)*x^n)^2 mod 4 has coefficients which are all 1's and 2's (A083952).

The programs for A108336, there is no canonical definition to state claims against.
-/

/-! ## A108336.P17831368375274765248

`2-A083952(2*n)`
-/

namespace A108336.P17831368375274765248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A083952 (2 * n)

end

end A108336.P17831368375274765248

/-! ## A108336.P12296416960055599805

`A108115(2*n)%2`
-/

namespace A108336.P12296416960055599805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108115 (2 * n)) 2

end

end A108336.P12296416960055599805

/-! ## A108336.P1259591031191297618

`A000035(A108115(2*n))`
-/

namespace A108336.P1259591031191297618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A108115 (2 * n)).toNat

end

end A108336.P1259591031191297618

/-! ## A108336.P16364505992189335015

`A083952(A005843(n))%2`
-/

namespace A108336.P16364505992189335015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083952 (A005843 n).toNat) 2

end

end A108336.P16364505992189335015

/-! ## A108336.P1765873433738484486

`and(A000328(n), A083952(2*n))`
-/

namespace A108336.P1765873433738484486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000328 n) (A083952 (2 * n))

end

end A108336.P1765873433738484486

/-! ## A108336.P5589678648300002033

`and(A001513(n), A083952(2*n))`
-/

namespace A108336.P5589678648300002033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001513 n) (A083952 (2 * n))

end

end A108336.P5589678648300002033

/-! ## A108336.P10382225307893772505

`and(A001535(n), A083952(2*n))`
-/

namespace A108336.P10382225307893772505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001535 n) (A083952 (2 * n))

end

end A108336.P10382225307893772505

/-! ## A108336.P3299879637693535454

`and(A001546(n), A083952(2*n))`
-/

namespace A108336.P3299879637693535454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001546 n) (A083952 (2 * n))

end

end A108336.P3299879637693535454

/-! ## A108336.P15580769011091505614

`and(A001844(n), A083952(2*n))`
-/

namespace A108336.P15580769011091505614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001844 n) (A083952 (2 * n))

end

end A108336.P15580769011091505614

/-! ## A108336.P16383225013336664213

`and(A001846(n), A083952(2*n))`
-/

namespace A108336.P16383225013336664213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001846 n) (A083952 (2 * n))

end

end A108336.P16383225013336664213

/-! ## A108336.P2223214471880358916

`and(A001848(n), A083952(2*n))`
-/

namespace A108336.P2223214471880358916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001848 n) (A083952 (2 * n))

end

end A108336.P2223214471880358916

/-! ## A108336.P3849939379775934752

`and(A003185(n), A083952(2*n))`
-/

namespace A108336.P3849939379775934752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003185 n) (A083952 (2 * n))

end

end A108336.P3849939379775934752

/-! ## A108336.P13430357372418638027

`and(A004768(n), A083952(2*n))`
-/

namespace A108336.P13430357372418638027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004768 n) (A083952 (2 * n))

end

end A108336.P13430357372418638027

/-! ## A108336.P9984469721236810810

`and(A007204(n), A083952(2*n))`
-/

namespace A108336.P9984469721236810810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007204 n) (A083952 (2 * n))

end

end A108336.P9984469721236810810

/-! ## A108336.P14883836108848507634

`and(A008349(n), A083952(2*n))`
-/

namespace A108336.P14883836108848507634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008349 n) (A083952 (2 * n))

end

end A108336.P14883836108848507634

/-! ## A108336.P5909949499217602024

`val(A083952(2*n)+A005408(2*n), 2)`
-/

namespace A108336.P5909949499217602024
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A083952 (2 * n) + A005408 (2 * n)).toNat 2

end

end A108336.P5909949499217602024

/-! ## A108336.P12969865740355040785

`and(A001232(2*n+1), A083952(2*n))`
-/

namespace A108336.P12969865740355040785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001232 (2 * n + 1)) (A083952 (2 * n))

end

end A108336.P12969865740355040785

/-! ## A108336.P8347754424787822619

`and(A001361(2*n+1), A083952(2*n))`
-/

namespace A108336.P8347754424787822619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001361 (2 * n + 1)) (A083952 (2 * n))

end

end A108336.P8347754424787822619

/-! ## A108336.P13770880253392326628

`and(A001134(2*n+1)²², A083952(2*n))`
-/

namespace A108336.P13770880253392326628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((A001134 (2 * n + 1) ^ 2) ^ 2) (A083952 (2 * n))

end

end A108336.P13770880253392326628

/-! ## A108336.P4457605565973510879

`A108335(n)%2`
-/

namespace A108336.P4457605565973510879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108335 n) 2

end

end A108336.P4457605565973510879

/-!
# A108337: Positions of the odd terms in A084202, which gives the coefficients b(n) such that (B(x))^2 has coefficients 1 and 2.

The programs for A108337, there is no canonical definition to state claims against.
-/

/-! ## A108337.P1207734909051361740

`lt[0, A108336(n)]`
-/

namespace A108337.P1207734909051361740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108336 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A108337.P1207734909051361740

/-! ## A108337.P3510465587776200012

`eq[1, A110627(n)]`
-/

namespace A108337.P3510465587776200012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110627 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108337.P3510465587776200012

/-! ## A108337.P9530807551911276915

`A108783(1+n)/2`
-/

namespace A108337.P9530807551911276915
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108783 (1 + n) : ℚ) / 2

end

end A108337.P9530807551911276915

/-! ## A108337.P15665872547114564374

`eq[1, A083952(2*n)]`
-/

namespace A108337.P15665872547114564374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083952 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108337.P15665872547114564374

/-! ## A108337.P7087693217934485929

`eq[1, A108340(2*n)]`
-/

namespace A108337.P7087693217934485929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108340 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108337.P7087693217934485929

/-! ## A108337.P18333661943031360561

`eq[1, A083952(n)]/2`
-/

namespace A108337.P18333661943031360561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083952 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2

end

end A108337.P18333661943031360561

/-! ## A108337.P4619365150660514616

`eq[1, A083952(n+n)²]`
-/

namespace A108337.P4619365150660514616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083952 (n + n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108337.P4619365150660514616

/-! ## A108337.P16544462984697284542

`(A111363(n+1)-1)/2`
-/

namespace A108337.P16544462984697284542
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111363 (n + 1) - 1 : ℚ) / 2

end

end A108337.P16544462984697284542

/-! ## A108337.P17706974800599635603

`eq[1, A108115(2*n)%2]`
-/

namespace A108337.P17706974800599635603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108115 (2 * n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108337.P17706974800599635603

/-! ## A108337.P1846227524466099998

`A001281(A108783(n+1))`
-/

namespace A108337.P1846227524466099998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A108783 (n + 1)).toNat

end

end A108337.P1846227524466099998

/-!
# A108338: First difference of A108337.

The programs for A108338, there is no canonical definition to state claims against.
-/

/-! ## A108338.P2957035922143598550

`runs[∑[A108336(n)]]`
-/

namespace A108338.P2957035922143598550
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108336 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A108338.P2957035922143598550

/-! ## A108338.P4517827327885906595

`Δ[eq[1, A110627(n)]]`
-/

namespace A108338.P4517827327885906595
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110627 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A108338.P4517827327885906595

/-! ## A108338.P14603329249342776737

`runs[∑[A108340(2*n)]]`
-/

namespace A108338.P14603329249342776737
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108340 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A108338.P14603329249342776737

/-! ## A108338.P8213053005355729825

`Δ[A108783(1+n)/2]`
-/

namespace A108338.P8213053005355729825
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108783 (1 + n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108338.P8213053005355729825

/-! ## A108338.P9288315794600081699

`Δ[A111363(n+1)/2]`
-/

namespace A108338.P9288315794600081699
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111363 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108338.P9288315794600081699

/-! ## A108338.P7759237561922973879

`Δ[eq[1, A083952(2*n)]]`
-/

namespace A108338.P7759237561922973879
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083952 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A108338.P7759237561922973879

/-! ## A108338.P11181931482118680694

`Δ[eq[1, A083952(n)]/2]`
-/

namespace A108338.P11181931482118680694
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083952 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108338.P11181931482118680694

/-! ## A108338.P4635161855624080635

`Δ[A108783(-xor(n, -1))]/2`
-/

namespace A108338.P4635161855624080635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108783 (-Int.xor (n : ℤ) (-1)).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 2

end

end A108338.P4635161855624080635

/-! ## A108338.P4503252064856406439

`Δ[or(1, A108783(1-(n-2*n)))/2]`
-/

namespace A108338.P4503252064856406439
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor 1 (A108783 (1 - ((n : ℤ) - (2 * n : ℤ))).toNat) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108338.P4503252064856406439

/-! ## A108338.P2510484153686943631

`A001281(Δ[A108783(n+1)])`
-/

namespace A108338.P2510484153686943631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108783 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (f1 (n + 1) - f1 n).toNat

end

end A108338.P2510484153686943631

/-!
# A108339: Number of self-conjugate wide partitions of n.

The programs for A108339, there is no canonical definition to state claims against.
-/

/-! ## A108339.P3998317074140508780

`A005090(∑[A030528(n+1)!])`
-/

namespace A108339.P3998317074140508780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A030528 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005090 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108339.P3998317074140508780

/-! ## A108339.P18324275302314854535

`A124761(or(A292712(n), A311202(n)))`
-/

namespace A108339.P18324275302314854535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124761 (Int.lor (A292712 n) (A311202 n)).toNat

end

end A108339.P18324275302314854535

/-! ## A108339.P16858208749839875020

`A325616(A164817(n+1))`
-/

namespace A108339.P16858208749839875020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325616 (A164817 (n + 1)).toNat

end

end A108339.P16858208749839875020

/-! ## A108339.P13784157253794763127

`A363795(A361332(n+1))`
-/

namespace A108339.P13784157253794763127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363795 (A361332 (n + 1)).toNat

end

end A108339.P13784157253794763127

/-!
# A108340: A083952 read mod 2.

The programs for A108340, there is no canonical definition to state claims against.
-/

/-! ## A108340.P439283992811376081

`2-A083952(n)`
-/

namespace A108340.P439283992811376081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A083952 n

end

end A108340.P439283992811376081

/-! ## A108340.P9040326769045024920

`A108115(n)%2`
-/

namespace A108340.P9040326769045024920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108115 n) 2

end

end A108340.P9040326769045024920

/-! ## A108340.P11245547621401017645

`char[A108783(n+1)]`
-/

namespace A108340.P11245547621401017645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108783 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A108340.P11245547621401017645

/-! ## A108340.P14403357401877288316

`and(-3, A083952(n+char[4]))`
-/

namespace A108340.P14403357401877288316
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-3) (A083952 (n + (if ∃ j, f1 j = n then 1 else 0)))

end

end A108340.P14403357401877288316

/-! ## A108340.P5048652016898146068

`A000035(A108115(n))`
-/

namespace A108340.P5048652016898146068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A108115 n).toNat

end

end A108340.P5048652016898146068

/-! ## A108340.P7459748564643419540

`A000007(col(A083952(n)))`
-/

namespace A108340.P7459748564643419540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (SequenceMachineLib.triCol (A083952 n).toNat)

end

end A108340.P7459748564643419540

/-! ## A108340.P15316859713533314147

`A000166(col(A083952(n)))`
-/

namespace A108340.P15316859713533314147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000166 (SequenceMachineLib.triCol (A083952 n).toNat)

end

end A108340.P15316859713533314147

/-! ## A108340.P12252798874977642377

`A026729(col(A083952(n)))`
-/

namespace A108340.P12252798874977642377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 (SequenceMachineLib.triCol (A083952 n).toNat)

end

end A108340.P12252798874977642377

/-! ## A108340.P13880833504746247964

`and(A083952(n), A209275(n))`
-/

namespace A108340.P13880833504746247964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083952 n) (A209275 n)

end

end A108340.P13880833504746247964

/-! ## A108340.P10903010934197403296

`and(A083952(n), A218503(n))`
-/

namespace A108340.P10903010934197403296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083952 n) (A218503 n)

end

end A108340.P10903010934197403296

/-! ## A108340.P15142003537743057030

`and(A083952(n), A305724(n))`
-/

namespace A108340.P15142003537743057030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083952 n) (A305724 n)

end

end A108340.P15142003537743057030

/-! ## A108340.P8097693843376596497

`and(A083952(n), A087355(n+1))`
-/

namespace A108340.P8097693843376596497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083952 n) (A087355 (n + 1))

end

end A108340.P8097693843376596497

/-! ## A108340.P12588975884656798433

`and(A083952(n), A119860(n+1))`
-/

namespace A108340.P12588975884656798433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083952 n) (A119860 (n + 1))

end

end A108340.P12588975884656798433

/-! ## A108340.P8477641137192262550

`and(A083952(n), A230746(n+1))`
-/

namespace A108340.P8477641137192262550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083952 n) (A230746 (n + 1))

end

end A108340.P8477641137192262550

/-! ## A108340.P8600728484502420142

`and(A083952(n), A130600(n+1))`
-/

namespace A108340.P8600728484502420142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083952 n) (A130600 (n + 1))

end

end A108340.P8600728484502420142

/-! ## A108340.P6828771442116349439

`Δ[fp[A111363(n+1)]]`
-/

namespace A108340.P6828771442116349439
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111363 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A108340.P6828771442116349439

/-! ## A108340.P6211088966816190783

`and(A083952(n), A195744(n))`
-/

namespace A108340.P6211088966816190783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083952 n) (A195744 n)

end

end A108340.P6211088966816190783

/-! ## A108340.P14827985562107788822

`and(A108115(n), A195744(n))`
-/

namespace A108340.P14827985562107788822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108115 n) (A195744 n)

end

end A108340.P14827985562107788822

/-! ## A108340.P6116097348117037782

`and(A083952(n), A275163(n))`
-/

namespace A108340.P6116097348117037782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083952 n) (A275163 n)

end

end A108340.P6116097348117037782

/-! ## A108340.P8696218240137002033

`and(A083952(n), A305154(n))`
-/

namespace A108340.P8696218240137002033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083952 n) (A305154 n)

end

end A108340.P8696218240137002033

/-!
# A108343: Gapful numbers >= 100: numbers that are divisible by the number formed by their first and last digit. Numbers up to 100 trivially have this property and are excluded.

The programs for A108343, there is no canonical definition to state claims against.
-/

/-! ## A108343.P13129353391564677551

`A349771(n+1)`
-/

namespace A108343.P13129353391564677551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349771 (n + 1)

end

end A108343.P13129353391564677551

/-! ## A108343.P16174201111162612217

`record[A349771(A038568(n))]`
-/

namespace A108343.P16174201111162612217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349771 (A038568 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108343.P16174201111162612217

/-! ## A108343.P11761755478040796005

`record[A349771(A065648(n))]`
-/

namespace A108343.P11761755478040796005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349771 (A065648 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108343.P11761755478040796005

/-! ## A108343.P18326564232448755343

`record[A349771(A126759(n))]`
-/

namespace A108343.P18326564232448755343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349771 (A126759 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108343.P18326564232448755343

/-! ## A108343.P12675692829599230305

`record[A349771(A133310(n))]`
-/

namespace A108343.P12675692829599230305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349771 (A133310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108343.P12675692829599230305

/-! ## A108343.P7701177877576929076

`record[A349771(A137734(n))]`
-/

namespace A108343.P7701177877576929076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349771 (A137734 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108343.P7701177877576929076

/-!
# A108345: The set N such that each positive integer can be written in the form s^2 + n, s>=0, n in N, in an even number of ways.

The programs for A108345, there is no canonical definition to state claims against.
-/

/-! ## A108345.P11159984026550191991

`eq[1, and(1, A317665(n))]`
-/

namespace A108345.P11159984026550191991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A317665 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108345.P11159984026550191991

/-! ## A108345.P6904256511544914661

`eq[1, A239327(n)%2]`
-/

namespace A108345.P6904256511544914661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A239327 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108345.P6904256511544914661

/-! ## A108345.P9070604254960889180

`eq[1, A006456(n)%2]`
-/

namespace A108345.P9070604254960889180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006456 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108345.P9070604254960889180

/-! ## A108345.P10514728012275395398

`eq[1, A003242(n)%2]`
-/

namespace A108345.P10514728012275395398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003242 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108345.P10514728012275395398

/-! ## A108345.P562889652771174347

`eq[1, A000079(val(A003242(n), 2))]`
-/

namespace A108345.P562889652771174347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (SequenceMachineLib.valuation (A003242 n).toNat 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108345.P562889652771174347

/-! ## A108345.P3002562139673098270

`eq[2, A000032(val(A003242(n), 2))]`
-/

namespace A108345.P3002562139673098270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (SequenceMachineLib.valuation (A003242 n).toNat 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108345.P3002562139673098270

/-! ## A108345.P4378798173344881204

`eq[lcm(2, A285981(n)), A285981(n)]`
-/

namespace A108345.P4378798173344881204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A285981 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285981 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108345.P4378798173344881204

/-!
# A108347: Numbers of the form (3^i)*(5^j)*(7^k), with i, j, k >= 0.

The programs for A108347, there is no canonical definition to state claims against.
-/

/-! ## A108347.P8390380559787836582

`filter[A002473(n+1), #%2]`
-/

namespace A108347.P8390380559787836582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 2 = 1) n)

end

end A108347.P8390380559787836582

/-! ## A108347.P8637834847049593956

`record[lcm(2, A002473(1+n))/2]`
-/

namespace A108347.P8637834847049593956
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A002473 (1 + n)) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108347.P8637834847049593956

/-! ## A108347.P15525540049753646399

`A002473(eq[0, val(A002473(n+1), 2)]+1)`
-/

namespace A108347.P15525540049753646399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A002473 (n + 1)).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A108347.P15525540049753646399

/-! ## A108347.P11379289099489506229

`∩[A002473(n+1), A342572(n+1)]`
-/

namespace A108347.P11379289099489506229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108347.P11379289099489506229

/-! ## A108347.P17034369512707780105

`∩[A051038(n+1), A342572(n+1)]`
-/

namespace A108347.P17034369512707780105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051038 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108347.P17034369512707780105

/-! ## A108347.P2640244793502192851

`∩[A080197(n+1), A342572(n+1)]`
-/

namespace A108347.P2640244793502192851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080197 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108347.P2640244793502192851

/-! ## A108347.P13164930250731015925

`∩[A084034(n+1), A342572(n+1)]`
-/

namespace A108347.P13164930250731015925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108347.P13164930250731015925

/-! ## A108347.P16524027899056554694

`∩[A342572(n+1), A342950(n+1)]`
-/

namespace A108347.P16524027899056554694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342572 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342950 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108347.P16524027899056554694

/-! ## A108347.P11737986932283568720

`∩[A002473(n+1), A376857(n+1)]`
-/

namespace A108347.P11737986932283568720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376857 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108347.P11737986932283568720

/-! ## A108347.P14145555290147320476

`∩[A051038(n+1), A376857(n+1)]`
-/

namespace A108347.P14145555290147320476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051038 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376857 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108347.P14145555290147320476

/-! ## A108347.P8064600692542722310

`∩[A084034(n+1), A376857(n+1)]`
-/

namespace A108347.P8064600692542722310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376857 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108347.P8064600692542722310

/-! ## A108347.P518032649431218482

`∩[A342950(n+1), A376857(n+1)]`
-/

namespace A108347.P518032649431218482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342950 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376857 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108347.P518032649431218482

/-! ## A108347.P17327919456532837355

`∩[A033637(n+1), A342572(n+1)]`
-/

namespace A108347.P17327919456532837355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033637 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108347.P17327919456532837355

/-! ## A108347.P17139492834549657887

`∩[A033637(n+1), A376857(n+1)]`
-/

namespace A108347.P17139492834549657887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033637 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376857 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108347.P17139492834549657887

/-! ## A108347.P9156595748528311281

`∩[A002473(n+1), A305409(n+1)]`
-/

namespace A108347.P9156595748528311281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305409 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108347.P9156595748528311281

/-! ## A108347.P7775158097888618060

`∩[A305409(n+1), A342950(n+1)]`
-/

namespace A108347.P7775158097888618060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305409 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342950 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108347.P7775158097888618060

/-! ## A108347.P13538611004530714177

`∩[2*n+1, A342950(n+1)]`
-/

namespace A108347.P13538611004530714177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342950 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108347.P13538611004530714177

/-! ## A108347.P8019646529340962143

`∩[A002473(n+1), A062505(n+1)]`
-/

namespace A108347.P8019646529340962143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108347.P8019646529340962143

/-!
# A108348: Numbers of the form p^k + p^(k-1) + ... + p + 1 (where p is a prime and k>=0) in ascending order.

The programs for A108348, the canonical program `A108348.P13438347884663860953` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108348 has offset 1).

The definition of A108348 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 710 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108348.P6046602602235294222

`eq[1, char[A086455(n+1)]]`
-/

namespace A108348.P6046602602235294222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086455 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108348.P6046602602235294222

namespace A108348

/-- `eq[1, char[A086455(n+1)]]` -/
def P6046602602235294222.Spec : Prop :=
  ∀ n, (P6046602602235294222.a n : ℤ) = A108348 (n + 1)

end A108348

/-! ## A108348.P14401249741869053530

`record[A023888(A085790(n+1))]`
-/

namespace A108348.P14401249741869053530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023888 (A085790 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108348.P14401249741869053530

namespace A108348

/-- `record[A023888(A085790(n+1))]` -/
def P14401249741869053530.Spec : Prop :=
  ∀ n, P14401249741869053530.a n = A108348 (n + 1)

end A108348

/-! ## A108348.P11802885882696601215

`eq[1, char[A000203(A000961(n+1))]]`
-/

namespace A108348.P11802885882696601215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A000961 (n + 1)).toNat

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108348.P11802885882696601215

namespace A108348

/-- `eq[1, char[A000203(A000961(n+1))]]` -/
def P11802885882696601215.Spec : Prop :=
  ∀ n, (P11802885882696601215.a n : ℤ) = A108348 (n + 1)

end A108348

/-! ## A108348.P17821169733898527073

`eq[1, char[A000203(A028233(n+1))]]`
-/

namespace A108348.P17821169733898527073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A028233 (n + 1)).toNat

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108348.P17821169733898527073

namespace A108348

/-- `eq[1, char[A000203(A028233(n+1))]]` -/
def P17821169733898527073.Spec : Prop :=
  ∀ n, (P17821169733898527073.a n : ℤ) = A108348 (n + 1)

end A108348

/-! ## A108348.P13438347884663860953

`eq[1, char[A000203(A053585(n+1))]]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A108348

/-- `eq[1, char[A000203(A053585(n+1))]]` -/
def P13438347884663860953.Spec : Prop :=
  ∀ n, (P13438347884663860953.a n : ℤ) = A108348 (n + 1)

theorem P13438347884663860953.correct : P13438347884663860953.Spec := by
  intro n
  simp only [A108348, Nat.add_sub_cancel]

end A108348

/-!
# A108349: Main diagonal of Fibonacci-type array in which each term is equal to the term above multiplied by the term to the left.

The programs for A108349, there is no canonical definition to state claims against.
-/

/-! ## A108349.P2419939914509976003

`(n+1)*(3*a(n-1))^a(n-2)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A108349.P2419939914509976003
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  (n + 1) * (3 * a (n - 1)) ^ a (n - 2)

end

end A108349.P2419939914509976003

/-!
# A108350: Number triangle T(n,k) = Sum_{j=0..n-k} binomial(k,j)*binomial(n-j,k)*((j+1) mod 2).

The programs for A108350, the canonical program `A108350.P11437475503482129211` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108350 has offset 0).

The definition of A108350 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108350.P11437475503482129211

`ceil(A008288(n)/2)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108350

/-- `ceil(A008288(n)/2)` -/
def P11437475503482129211.Spec : Prop :=
  ∀ n, P11437475503482129211.a n = A108350 n

theorem P11437475503482129211.correct : P11437475503482129211.Spec := by
  intro n
  simp only [A108350]

end A108350

/-! ## A108350.P3380243977078498691

`ceil(A047671(1+n)/3)`
-/

namespace A108350.P3380243977078498691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A047671 (1 + n) : ℚ) / 3⌉

end

end A108350.P3380243977078498691

namespace A108350

/-- `ceil(A047671(1+n)/3)` -/
def P3380243977078498691.Spec : Prop :=
  ∀ n, P3380243977078498691.a n = A108350 n

end A108350

/-! ## A108350.P8825940169646892201

`(A047671(n+1)+2)/3`
-/

namespace A108350.P8825940169646892201
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047671 (n + 1) + 2 : ℚ) / 3

end

end A108350.P8825940169646892201

namespace A108350

/-- `(A047671(n+1)+2)/3` -/
def P8825940169646892201.Spec : Prop :=
  ∀ n, P8825940169646892201.a n = (A108350 n : ℚ)

end A108350

/-! ## A108350.P18064838066953505448

`round(A008288(n-char[1])/2)`
-/

namespace A108350.P18064838066953505448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A008288 (n - (if ∃ j, f1 j = n then 1 else 0)) : ℚ) / 2)

end

end A108350.P18064838066953505448

namespace A108350

/-- `round(A008288(n-char[1])/2)` -/
def P18064838066953505448.Spec : Prop :=
  ∀ n, P18064838066953505448.a n = A108350 n

end A108350

/-! ## A108350.P713004801816724183

`(A008288(C(2, n)+n)+1)/2`
-/

namespace A108350.P713004801816724183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008288 (Nat.choose 2 n + n) + 1 : ℚ) / 2

end

end A108350.P713004801816724183

namespace A108350

/-- `(A008288(C(2, n)+n)+1)/2` -/
def P713004801816724183.Spec : Prop :=
  ∀ n, P713004801816724183.a n = (A108350 n : ℚ)

end A108350

/-! ## A108350.P7881841606287062290

`A047666(n+1)-A391318(n)`
-/

namespace A108350.P7881841606287062290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047666 (n + 1) - A391318 n

end

end A108350.P7881841606287062290

namespace A108350

/-- `A047666(n+1)-A391318(n)` -/
def P7881841606287062290.Spec : Prop :=
  ∀ n, P7881841606287062290.a n = A108350 n

/-- Found by the tactic `unfold_references`. -/
theorem P7881841606287062290.correct : P7881841606287062290.Spec := by
  intro n
  simp only [A108350, Nat.add_sub_cancel, A108350.P7881841606287062290.a, A108350.P11437475503482129211.a, A008288, A008288.P3441482626856859975.a, A047666, A047666.P2227435095313128948.a, A391318, A391318.P15599043090370941963.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108350

/-! ## A108350.P3599327173746122373

`A047671(n+1)+1-A008288(n)`
-/

namespace A108350.P3599327173746122373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047671 (n + 1) + (1 - A008288 n)

end

end A108350.P3599327173746122373

namespace A108350

/-- `A047671(n+1)+1-A008288(n)` -/
def P3599327173746122373.Spec : Prop :=
  ∀ n, P3599327173746122373.a n = A108350 n

end A108350

/-! ## A108350.P10455401244963855278

`ceil(A112475(comp[∑[n]])/2)`
-/

namespace A108350.P10455401244963855278
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A112475 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℚ) / 2⌉

end

end A108350.P10455401244963855278

namespace A108350

/-- `ceil(A112475(comp[∑[n]])/2)` -/
def P10455401244963855278.Spec : Prop :=
  ∀ n, P10455401244963855278.a n = A108350 n

end A108350

/-! ## A108350.P12086634695231046323

`round(sqrt((1-(T(n-1,k-1)+T(n-1,k)+T(n-2,k-1)))²+1))` with `a(0)=1, a(1)=1`
-/

namespace A108350.P12086634695231046323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.roundAway (Real.sqrt ((1 - (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + SequenceMachineLib.triUp2Left a n)) ^ 2 + 1 : ℝ))

end

end A108350.P12086634695231046323

namespace A108350

/-- `round(sqrt((1-(T(n-1,k-1)+T(n-1,k)+T(n-2,k-1)))²+1))` -/
def P12086634695231046323.Spec : Prop :=
  ∀ n, P12086634695231046323.a n = A108350 n

end A108350

/-! ## A108350.P17234931186474352933

`A225413(n)+A007318(n)`
-/

namespace A108350.P17234931186474352933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225413 n + A007318 n

end

end A108350.P17234931186474352933

namespace A108350

/-- `A225413(n)+A007318(n)` -/
def P17234931186474352933.Spec : Prop :=
  ∀ n, P17234931186474352933.a n = A108350 n

end A108350

/-! ## A108350.P4152485503339433522

`A014473(n)+A225413(n)+1`
-/

namespace A108350.P4152485503339433522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n + (A225413 n + 1)

end

end A108350.P4152485503339433522

namespace A108350

/-- `A014473(n)+A225413(n)+1` -/
def P4152485503339433522.Spec : Prop :=
  ∀ n, P4152485503339433522.a n = A108350 n

end A108350

/-! ## A108350.P10532872144238093485

`A101164(n)+1-A225413(n)`
-/

namespace A108350.P10532872144238093485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101164 n + (1 - A225413 n)

end

end A108350.P10532872144238093485

namespace A108350

/-- `A101164(n)+1-A225413(n)` -/
def P10532872144238093485.Spec : Prop :=
  ∀ n, P10532872144238093485.a n = A108350 n

end A108350

/-! ## A108350.P16718573686157159538

`A008288(n)-A014473(n)-A225413(n)`
-/

namespace A108350.P16718573686157159538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008288 n - A014473 n - A225413 n

end

end A108350.P16718573686157159538

namespace A108350

/-- `A008288(n)-A014473(n)-A225413(n)` -/
def P16718573686157159538.Spec : Prop :=
  ∀ n, P16718573686157159538.a n = A108350 n

end A108350

/-! ## A108350.P331712985200277077

`A008288(n)-(A101164(n)-A225413(n))`
-/

namespace A108350.P331712985200277077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008288 n - (A101164 n - A225413 n)

end

end A108350.P331712985200277077

namespace A108350

/-- `A008288(n)-(A101164(n)-A225413(n))` -/
def P331712985200277077.Spec : Prop :=
  ∀ n, P331712985200277077.a n = A108350 n

end A108350

/-! ## A108350.P3910956739151473951

`A014682(A008288(n)+1)`
-/

namespace A108350.P3910956739151473951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A008288 n + 1).toNat

end

end A108350.P3910956739151473951

namespace A108350

/-- `A014682(A008288(n)+1)` -/
def P3910956739151473951.Spec : Prop :=
  ∀ n, P3910956739151473951.a n = A108350 n

end A108350

/-! ## A108350.P16918451157897660280

`A273943(A008288(n)+1)`
-/

namespace A108350.P16918451157897660280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A008288 n + 1).toNat

end

end A108350.P16918451157897660280

namespace A108350

/-- `A273943(A008288(n)+1)` -/
def P16918451157897660280.Spec : Prop :=
  ∀ n, P16918451157897660280.a n = A108350 n

end A108350

/-!
# A108351: Diagonal sums of symmetric triangle A108350.

The programs for A108351, the canonical program `A108351.P7252876573703792507` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108351 has offset 0).

The definition of A108351 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108351.P12027517614641467202

`ogf((1-x-x^2)/(1-2x-x^2+2x^3+x^4-x^6))`
-/

namespace A108351.P12027517614641467202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -2, -1, 2, 1, 0, -1] n

end

end A108351.P12027517614641467202

namespace A108351

/-- `ogf((1-x-x^2)/(1-2x-x^2+2x^3+x^4-x^6))` -/
def P12027517614641467202.Spec : Prop :=
  ∀ n, P12027517614641467202.a n = A108351 n

/-- Found by the tactic `generating_function`. -/
theorem P12027517614641467202.correct : P12027517614641467202.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108351, Nat.add_sub_cancel, A108351.P12027517614641467202.a, A108351.P7252876573703792507.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A108351

/-! ## A108351.P7252876573703792507

`2*a(n-1)+a(n-2)-2*a(n-3)-a(n-4)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=5, a(5)=8`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108351

/-- `2*a(n-1)+a(n-2)-2*a(n-3)-a(n-4)+a(n-6)` -/
def P7252876573703792507.Spec : Prop :=
  ∀ n, P7252876573703792507.a n = A108351 n

theorem P7252876573703792507.correct : P7252876573703792507.Spec := by
  intro n
  simp only [A108351]

end A108351

/-! ## A108351.P7874868689181620095

`∑[ceil(A001590(1+n)/2)]`
-/

namespace A108351.P7874868689181620095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A001590 (1 + n) : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108351.P7874868689181620095

namespace A108351

/-- `∑[ceil(A001590(1+n)/2)]` -/
def P7874868689181620095.Spec : Prop :=
  ∀ n, P7874868689181620095.a n = A108351 n

end A108351

/-! ## A108351.P9712687699011971852

`A192804(n)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A108351.P9712687699011971852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A192804 n + a (n - 2)

end

end A108351.P9712687699011971852

namespace A108351

/-- `A192804(n)+a(n-2)` -/
def P9712687699011971852.Spec : Prop :=
  ∀ n, P9712687699011971852.a n = A108351 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9712687699011971852.correct : P9712687699011971852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108351] [A108351.P9712687699011971852.a, A108351.P7252876573703792507.a] [A192804, A192804.P8468806043529360004.a]

end A108351

/-! ## A108351.P545493865619897041

`A325473(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A108351.P545493865619897041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A325473 (n + 1) - a (n - 1)

end

end A108351.P545493865619897041

namespace A108351

/-- `A325473(n+1)-a(n-1)` -/
def P545493865619897041.Spec : Prop :=
  ∀ n, P545493865619897041.a n = A108351 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P545493865619897041.correct : P545493865619897041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108351] [A108351.P545493865619897041.a, A108351.P7252876573703792507.a] [A325473, A325473.P7376271496463965132.a]

end A108351

/-! ## A108351.P6837177025659322233

`ceil(a(n-2)+A000213(n)/2)` with `a(0)=1, a(1)=1`
-/

namespace A108351.P6837177025659322233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ⌈(a (n - 2) : ℚ) + (A000213 n : ℚ) / 2⌉

end

end A108351.P6837177025659322233

namespace A108351

/-- `ceil(a(n-2)+A000213(n)/2)` -/
def P6837177025659322233.Spec : Prop :=
  ∀ n, P6837177025659322233.a n = A108351 n

end A108351

/-! ## A108351.P1893424587026161317

`A283834(n)+A110655(n)`
-/

namespace A108351.P1893424587026161317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283834 n + A110655 n

end

end A108351.P1893424587026161317

namespace A108351

/-- `A283834(n)+A110655(n)` -/
def P1893424587026161317.Spec : Prop :=
  ∀ n, P1893424587026161317.a n = A108351 n

end A108351

/-! ## A108351.P1850960316488748449

`A283834(n)+A110656(2*n)`
-/

namespace A108351.P1850960316488748449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283834 n + A110656 (2 * n)

end

end A108351.P1850960316488748449

namespace A108351

/-- `A283834(n)+A110656(2*n)` -/
def P1850960316488748449.Spec : Prop :=
  ∀ n, P1850960316488748449.a n = A108351 n

end A108351

/-! ## A108351.P9877128520529354731

`A283834(n)+A008624(A004442(n))`
-/

namespace A108351.P9877128520529354731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283834 n + A008624 (A004442 n).toNat

end

end A108351.P9877128520529354731

namespace A108351

/-- `A283834(n)+A008624(A004442(n))` -/
def P9877128520529354731.Spec : Prop :=
  ∀ n, P9877128520529354731.a n = A108351 n

end A108351

/-! ## A108351.P12864506059961935452

`A283834(n)+A004526(A080513(n))`
-/

namespace A108351.P12864506059961935452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283834 n + A004526 (A080513 n).toNat

end

end A108351.P12864506059961935452

namespace A108351

/-- `A283834(n)+A004526(A080513(n))` -/
def P12864506059961935452.Spec : Prop :=
  ∀ n, P12864506059961935452.a n = A108351 n

end A108351

/-! ## A108351.P7625185764792748442

`A283834(n)+A008624(A098180(n))`
-/

namespace A108351.P7625185764792748442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283834 n + A008624 (A098180 n).toNat

end

end A108351.P7625185764792748442

namespace A108351

/-- `A283834(n)+A008624(A098180(n))` -/
def P7625185764792748442.Spec : Prop :=
  ∀ n, P7625185764792748442.a n = A108351 n

end A108351

/-! ## A108351.P12435780171857987502

`ceil((A135491(n)+n)/4)`
-/

namespace A108351.P12435780171857987502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A135491 n + (n : ℤ) : ℚ) / 4⌉

end

end A108351.P12435780171857987502

namespace A108351

/-- `ceil((A135491(n)+n)/4)` -/
def P12435780171857987502.Spec : Prop :=
  ∀ n, P12435780171857987502.a n = A108351 n

end A108351

/-! ## A108351.P4401192268351866521

`(A008619(n)+Δ[A008937(n)])/2`
-/

namespace A108351.P4401192268351866521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008937 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008619 n + (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A108351.P4401192268351866521

namespace A108351

/-- `(A008619(n)+Δ[A008937(n)])/2` -/
def P4401192268351866521.Spec : Prop :=
  ∀ n, P4401192268351866521.a n = (A108351 n : ℚ)

end A108351

/-!
# A108352: a(n) = primal code characteristic of n, which is the least positive integer, if any, such that (n o)^k = 1, otherwise equal to 0. Here "o" denotes the primal composition operator, as illustrated in A106177 and A108371 and (n o)^k = n o ... o n, with k occurrences of n.

The programs for A108352, there is no canonical definition to state claims against.
-/

/-! ## A108352.P9932174281984320652

`and(2, a(n-1)-A247573(n+2))` with `a(0)=1`
-/

namespace A108352.P9932174281984320652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land 2 (a (n - 1) - A247573 (n + 2))

end

end A108352.P9932174281984320652

/-! ## A108352.P11839954503867379888

`2-A143432(A324363(n+1))`
-/

namespace A108352.P11839954503867379888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A143432 (A324363 (n + 1)).toNat

end

end A108352.P11839954503867379888

/-! ## A108352.P5409603974085533613

`A035153(A098025(record[A204389(n)]))`
-/

namespace A108352.P5409603974085533613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204389 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035153 (A098025 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat).toNat

end

end A108352.P5409603974085533613

/-! ## A108352.P8279827275106715790

`A193680(lcm(A006355(n), A032742(n+1)))`
-/

namespace A108352.P8279827275106715790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193680 (Int.lcm (A006355 n) (A032742 (n + 1)))

end

end A108352.P8279827275106715790

/-! ## A108352.P13954803519945949548

`A010873(A278240(n+1)*A331299(n+1))`
-/

namespace A108352.P13954803519945949548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A278240 (n + 1) * A331299 (n + 1)).toNat

end

end A108352.P13954803519945949548

/-!
# A108353: For each nonnegative integer n, a(n) is the smallest positive integer j whose primal code characteristic is n, that is, the smallest j such that A108352(j) = n.

The programs for A108353, there is no canonical definition to state claims against.
-/

/-! ## A108353.P9538114769587304489

`A144254(A213242(n+2))`
-/

namespace A108353.P9538114769587304489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144254 (A213242 (n + 2)).toNat

end

end A108353.P9538114769587304489

/-!
# A108354: Expansion of 1/((1-x)^2(1+x^2)^2) in powers of x.

The programs for A108354, the canonical program `A108354.P2799203900694244941` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108354 has offset 0).

The definition of A108354 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x+3x^2-4x^3+3x^4-2x^5+x^6))` (program `A108354.P2799203900694244941`, by `A108354.P2799203900694244941.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108354.P2799203900694244941

`ogf(1/(1-2x+3x^2-4x^3+3x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108354

/-- `ogf(1/(1-2x+3x^2-4x^3+3x^4-2x^5+x^6))` -/
def P2799203900694244941.Spec : Prop :=
  ∀ n, P2799203900694244941.a n = A108354 n

theorem P2799203900694244941.correct : P2799203900694244941.Spec := by
  intro n
  simp only [A108354]

end A108354

/-! ## A108354.P9464337498367947406

`∑[∑[ogf(1/(1+2x^2+x^4))]]`
-/

namespace A108354.P9464337498367947406
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, 2, 0, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108354.P9464337498367947406

namespace A108354

/-- `∑[∑[ogf(1/(1+2x^2+x^4))]]` -/
def P9464337498367947406.Spec : Prop :=
  ∀ n, P9464337498367947406.a n = A108354 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9464337498367947406.correct : P9464337498367947406.Spec := by
  sequence_tactic Tactics.keepers_merged [A108354] [A108354.P9464337498367947406.f2, A108354.P9464337498367947406.f1, A108354.P9464337498367947406.a, A108354.P2799203900694244941.a] []

end A108354

/-! ## A108354.P14290409078534215619

`∑[(1-and(2, n))*∑[char[4*n]]]`
-/

namespace A108354.P14290409078534215619
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (Nat.land 2 n : ℤ)) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108354.P14290409078534215619

namespace A108354

/-- `∑[(1-and(2, n))*∑[char[4*n]]]` -/
def P14290409078534215619.Spec : Prop :=
  ∀ n, P14290409078534215619.a n = A108354 n

end A108354

/-! ## A108354.P11076900248334088449

`a(n-4)+a(n%4)` with `a(0)=1, a(1)=2, a(2)=1, a(3)=0`
-/

namespace A108354.P11076900248334088449
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 0] fun n a =>
  a (n - 4) + a (n % 4)

end

end A108354.P11076900248334088449

namespace A108354

/-- `a(n-4)+a(n%4)` -/
def P11076900248334088449.Spec : Prop :=
  ∀ n, (P11076900248334088449.a n : ℤ) = A108354 n

end A108354

/-! ## A108354.P3371332718358296914

`(floor(n/4)+1)*∑[1-and(2, n)]`
-/

namespace A108354.P3371332718358296914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.land 2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊(n : ℚ) / 4⌋ + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108354.P3371332718358296914

namespace A108354

/-- `(floor(n/4)+1)*∑[1-and(2, n)]` -/
def P3371332718358296914.Spec : Prop :=
  ∀ n, P3371332718358296914.a n = A108354 n

end A108354

/-! ## A108354.P3948464680685538050

`(floor(n/4)+1)*and(3, ∑[or(1, n)])`
-/

namespace A108354.P3948464680685538050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊(n : ℚ) / 4⌋ + 1) * (Nat.land 3 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)

end

end A108354.P3948464680685538050

namespace A108354

/-- `(floor(n/4)+1)*and(3, ∑[or(1, n)])` -/
def P3948464680685538050.Spec : Prop :=
  ∀ n, P3948464680685538050.a n = A108354 n

end A108354

/-! ## A108354.P16155435099993821284

`∑[∑[n-1]%2-a(n-2)]` with `a(0)=1, a(1)=1`
-/

namespace A108354.P16155435099993821284
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f2 j) 2 - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108354.P16155435099993821284

namespace A108354

/-- `∑[∑[n-1]%2-a(n-2)]` -/
def P16155435099993821284.Spec : Prop :=
  ∀ n, P16155435099993821284.a n = A108354 n

end A108354

/-! ## A108354.P3030542940057193216

`Δ[∑[n-a(n-2)]-a(n-2)]` with `a(0)=0, a(1)=1`
-/

namespace A108354.P3030542940057193216
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  (n : ℤ) - f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  ∑ j ∈ Finset.range (n + 1), f2 j - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108354.P3030542940057193216

namespace A108354

/-- `Δ[∑[n-a(n-2)]-a(n-2)]` -/
def P3030542940057193216.Spec : Prop :=
  ∀ n, P3030542940057193216.a n = A108354 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3030542940057193216.correct : P3030542940057193216.Spec := by
  sequence_tactic Tactics.keepers_merged [A108354] [A108354.P3030542940057193216.f2, A108354.P3030542940057193216.f1, A108354.P3030542940057193216.a, A108354.P2799203900694244941.a] []

end A108354

/-! ## A108354.P15913408247933013537

`∑[floor(a(n-2)/n)²-a(n-2)]` with `a(0)=1, a(1)=1`
-/

namespace A108354.P15913408247933013537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  ⌊(f1 (n - 2) : ℚ) / (n : ℚ)⌋ ^ 2 - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108354.P15913408247933013537

namespace A108354

/-- `∑[floor(a(n-2)/n)²-a(n-2)]` -/
def P15913408247933013537.Spec : Prop :=
  ∀ n, P15913408247933013537.a n = A108354 n

end A108354

/-! ## A108354.P7286742976055346152

`∑[∑[∑[(-1)^a(n-1)-a(n-2)]]]` with `a(0)=1, a(1)=-1`
-/

namespace A108354.P7286742976055346152
noncomputable section

def f3 : ℕ → ℝ := SequenceMachineLib.rec [1, -1] fun n f3 =>
  (-1 : ℝ) ^ (f3 (n - 1)) - f3 (n - 2)

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108354.P7286742976055346152

namespace A108354

/-- `∑[∑[∑[(-1)^a(n-1)-a(n-2)]]]` -/
def P7286742976055346152.Spec : Prop :=
  ∀ n, P7286742976055346152.a n = (A108354 n : ℝ)

end A108354

/-! ## A108354.P18293052655543408079

`∑[A001057(∑[char[2*n]])]`
-/

namespace A108354.P18293052655543408079
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108354.P18293052655543408079

namespace A108354

/-- `∑[A001057(∑[char[2*n]])]` -/
def P18293052655543408079.Spec : Prop :=
  ∀ n, P18293052655543408079.a n = A108354 n

end A108354

/-! ## A108354.P3843570972123343324

`A092038(n)-a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A108354.P3843570972123343324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A092038 n - a (n - 2)

end

end A108354.P3843570972123343324

namespace A108354

/-- `A092038(n)-a(n-2)` -/
def P3843570972123343324.Spec : Prop :=
  ∀ n, P3843570972123343324.a n = A108354 n

end A108354

/-! ## A108354.P6261860884079381246

`A133872(n)+A131728(n)`
-/

namespace A108354.P6261860884079381246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133872 n + A131728 n

end

end A108354.P6261860884079381246

namespace A108354

/-- `A133872(n)+A131728(n)` -/
def P6261860884079381246.Spec : Prop :=
  ∀ n, P6261860884079381246.a n = A108354 n

end A108354

/-! ## A108354.P9125638823520923989

`abs(∑[A130472(A008619(n))])`
-/

namespace A108354.P9125638823520923989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130472 (A008619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A108354.P9125638823520923989

namespace A108354

/-- `abs(∑[A130472(A008619(n))])` -/
def P9125638823520923989.Spec : Prop :=
  ∀ n, P9125638823520923989.a n = A108354 n

end A108354

/-! ## A108354.P16376275357236306401

`abs(∑[A130472(A004526(n)+1)])`
-/

namespace A108354.P16376275357236306401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130472 (A004526 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A108354.P16376275357236306401

namespace A108354

/-- `abs(∑[A130472(A004526(n)+1)])` -/
def P16376275357236306401.Spec : Prop :=
  ∀ n, P16376275357236306401.a n = A108354 n

end A108354

/-! ## A108354.P17748496375203074016

`∑[(A002265(n)+1)*A057077(n)]`
-/

namespace A108354.P17748496375203074016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002265 n + 1) * A057077 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108354.P17748496375203074016

namespace A108354

/-- `∑[(A002265(n)+1)*A057077(n)]` -/
def P17748496375203074016.Spec : Prop :=
  ∀ n, P17748496375203074016.a n = A108354 n

end A108354

/-! ## A108354.P15358943643395998237

`∑[∑[A003602(n+1)*A056594(n)]]`
-/

namespace A108354.P15358943643395998237
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (n + 1) * A056594 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108354.P15358943643395998237

namespace A108354

/-- `∑[∑[A003602(n+1)*A056594(n)]]` -/
def P15358943643395998237.Spec : Prop :=
  ∀ n, P15358943643395998237.a n = A108354 n

end A108354

/-! ## A108354.P15194870978194866818

`A008621(n)+A001057(∑[A001057(n)])`
-/

namespace A108354.P15194870978194866818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 n + A001057 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A108354.P15194870978194866818

namespace A108354

/-- `A008621(n)+A001057(∑[A001057(n)])` -/
def P15194870978194866818.Spec : Prop :=
  ∀ n, P15194870978194866818.a n = A108354 n

end A108354

/-! ## A108354.P3119209490878185890

`A087620(n+1)%(n+2)`
-/

namespace A108354.P3119209490878185890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A087620 (n + 1)) (n + 2 : ℤ)

end

end A108354.P3119209490878185890

namespace A108354

/-- `A087620(n+1)%(n+2)` -/
def P3119209490878185890.Spec : Prop :=
  ∀ n, P3119209490878185890.a n = A108354 n

end A108354

/-! ## A108354.P6340373978289116313

`A029906(A116966(n))`
-/

namespace A108354.P6340373978289116313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029906 (A116966 n).toNat

end

end A108354.P6340373978289116313

namespace A108354

/-- `A029906(A116966(n))` -/
def P6340373978289116313.Spec : Prop :=
  ∀ n, P6340373978289116313.a n = A108354 n

end A108354

/-!
# A108355: Expansion of (1+2x^2)/((1-x)^2(1+x^2)^2).

The programs for A108355, the canonical program `A108355.P2202414833960925634` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108355 has offset 0).

The definition of A108355 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x^2)/(1-2x+3x^2-4x^3+3x^4-2x^5+x^6))` (program `A108355.P2202414833960925634`, by `A108355.P2202414833960925634.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108355.P2202414833960925634

`ogf((1+2x^2)/(1-2x+3x^2-4x^3+3x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108355

/-- `ogf((1+2x^2)/(1-2x+3x^2-4x^3+3x^4-2x^5+x^6))` -/
def P2202414833960925634.Spec : Prop :=
  ∀ n, P2202414833960925634.a n = A108355 n

theorem P2202414833960925634.correct : P2202414833960925634.Spec := by
  intro n
  simp only [A108355]

end A108355

/-! ## A108355.P7313373045019940373

`∑[gcd(2, ∑[n+1])-a(n-2)]` with `a(0)=1, a(1)=1`
-/

namespace A108355.P7313373045019940373
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  (Nat.gcd 2 (∑ j ∈ Finset.range (n + 1), f2 j) : ℤ) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108355.P7313373045019940373

namespace A108355

/-- `∑[gcd(2, ∑[n+1])-a(n-2)]` -/
def P7313373045019940373.Spec : Prop :=
  ∀ n, P7313373045019940373.a n = A108355 n

end A108355

/-! ## A108355.P13692576643282853662

`n+1-(n^3+1)%4*floor(n/4)`
-/

namespace A108355.P13692576643282853662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (((n ^ 3 + 1) % 4 : ℕ) : ℤ) * ⌊(n : ℚ) / 4⌋

end

end A108355.P13692576643282853662

namespace A108355

/-- `n+1-(n^3+1)%4*floor(n/4)` -/
def P13692576643282853662.Spec : Prop :=
  ∀ n, P13692576643282853662.a n = A108355 n

end A108355

/-! ## A108355.P11715122147519295481

`∑[Δ[n-a(n-2)]+1-a(n-2)]` with `a(0)=1, a(1)=1`
-/

namespace A108355.P11715122147519295481
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  (n : ℤ) - f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f2 (n + 1) - f2 n + (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108355.P11715122147519295481

namespace A108355

/-- `∑[Δ[n-a(n-2)]+1-a(n-2)]` -/
def P11715122147519295481.Spec : Prop :=
  ∀ n, P11715122147519295481.a n = A108355 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11715122147519295481.correct : P11715122147519295481.Spec := by
  sequence_tactic Tactics.keepers_merged [A108355] [A108355.P11715122147519295481.f2, A108355.P11715122147519295481.f1, A108355.P11715122147519295481.a, A108355.P2202414833960925634.a] []

end A108355

/-! ## A108355.P5540908799648570810

`∑[1-(a(n-2)-Δ[n-a(n-2)])]` with `a(0)=1, a(1)=1`
-/

namespace A108355.P5540908799648570810
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  (n : ℤ) - f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  1 - (f1 (n - 2) - (f2 (n + 1) - f2 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108355.P5540908799648570810

namespace A108355

/-- `∑[1-(a(n-2)-Δ[n-a(n-2)])]` -/
def P5540908799648570810.Spec : Prop :=
  ∀ n, P5540908799648570810.a n = A108355 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5540908799648570810.correct : P5540908799648570810.Spec := by
  sequence_tactic Tactics.keepers_merged [A108355] [A108355.P5540908799648570810.f2, A108355.P5540908799648570810.f1, A108355.P5540908799648570810.a, A108355.P2202414833960925634.a] []

end A108355

/-! ## A108355.P10753499131379252619

`∑[A097140(∑[char[2*n]])]`
-/

namespace A108355.P10753499131379252619
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097140 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108355.P10753499131379252619

namespace A108355

/-- `∑[A097140(∑[char[2*n]])]` -/
def P10753499131379252619.Spec : Prop :=
  ∀ n, P10753499131379252619.a n = A108355 n

end A108355

/-! ## A108355.P9681324485841777926

`A098181(n)-A131728(n)`
-/

namespace A108355.P9681324485841777926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098181 n - A131728 n

end

end A108355.P9681324485841777926

namespace A108355

/-- `A098181(n)-A131728(n)` -/
def P9681324485841777926.Spec : Prop :=
  ∀ n, P9681324485841777926.a n = A108355 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9681324485841777926.correct : P9681324485841777926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108355] [A108355.P9681324485841777926.a, A108355.P2202414833960925634.a] [A098181, A098181.P9277033077450917774.a, A131728, A131728.P3488711437183404180.a, A077814, A077814.P14443698375759428085.a]

end A108355

/-! ## A108355.P17699300923618162408

`∑[1-A002265(n)*A057077(n)]`
-/

namespace A108355.P17699300923618162408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A002265 n * A057077 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108355.P17699300923618162408

namespace A108355

/-- `∑[1-A002265(n)*A057077(n)]` -/
def P17699300923618162408.Spec : Prop :=
  ∀ n, P17699300923618162408.a n = A108355 n

end A108355

/-!
# A108356: Count, repeating multiples of 3 four times, all other numbers twice.

The programs for A108356, the canonical program `A108356.P4667786733769356892` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108356 has offset 0).

The definition of A108356 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108356.P4667786733769356892

`floor(n/2)-floor((n+2)/8)+1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108356

/-- `floor(n/2)-floor((n+2)/8)+1` -/
def P4667786733769356892.Spec : Prop :=
  ∀ n, P4667786733769356892.a n = A108356 n

theorem P4667786733769356892.correct : P4667786733769356892.Spec := by
  intro n
  simp only [A108356]

end A108356

/-! ## A108356.P8595757324291814280

`ogf((1+x^2+x^4)/(1-x-x^8+x^9))`
-/

namespace A108356.P8595757324291814280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1, 0, 1] [1, -1, 0, 0, 0, 0, 0, 0, -1, 1] n

end

end A108356.P8595757324291814280

namespace A108356

/-- `ogf((1+x^2+x^4)/(1-x-x^8+x^9))` -/
def P8595757324291814280.Spec : Prop :=
  ∀ n, P8595757324291814280.a n = A108356 n

end A108356

/-! ## A108356.P9641952208951968923

`a(n-1)+a(n-8)-a(n-9)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2, a(4)=3, a(5)=3, a(6)=3, a(7)=3, a(8)=4`
-/

namespace A108356.P9641952208951968923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 2, 3, 3, 3, 3, 4] fun n a =>
  a (n - 1) + a (n - 8) - a (n - 9)

end

end A108356.P9641952208951968923

namespace A108356

/-- `a(n-1)+a(n-8)-a(n-9)` -/
def P9641952208951968923.Spec : Prop :=
  ∀ n, P9641952208951968923.a n = A108356 n

end A108356

/-! ## A108356.P9102814108226214028

`∑[char[and(3+n, n)]]`
-/

namespace A108356.P9102814108226214028
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (3 + n) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108356.P9102814108226214028

namespace A108356

/-- `∑[char[and(3+n, n)]]` -/
def P9102814108226214028.Spec : Prop :=
  ∀ n, (P9102814108226214028.a n : ℤ) = A108356 n

end A108356

/-! ## A108356.P1262447746741593711

`fp[record[and(n, n+3)]]`
-/

namespace A108356.P1262447746741593711
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (n + 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A108356.P1262447746741593711

namespace A108356

/-- `fp[record[and(n, n+3)]]` -/
def P1262447746741593711.Spec : Prop :=
  ∀ n, (P1262447746741593711.a n : ℤ) = A108356 n

end A108356

/-! ## A108356.P13527986109298133988

`ceil(∑[log2(gcd(4, n))/2])`
-/

namespace A108356.P13527986109298133988
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 4 n : ℝ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A108356.P13527986109298133988

namespace A108356

/-- `ceil(∑[log2(gcd(4, n))/2])` -/
def P13527986109298133988.Spec : Prop :=
  ∀ n, P13527986109298133988.a n = A108356 n

end A108356

/-! ## A108356.P7707946246777889093

`∑[char[lcm(2, and(n, -3))]]`
-/

namespace A108356.P7707946246777889093
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (Int.land (n : ℤ) (-3))

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108356.P7707946246777889093

namespace A108356

/-- `∑[char[lcm(2, and(n, -3))]]` -/
def P7707946246777889093.Spec : Prop :=
  ∀ n, (P7707946246777889093.a n : ℤ) = A108356 n

end A108356

/-! ## A108356.P11898474427179946072

`∑[char[2*comp[or(3, n)]]]`
-/

namespace A108356.P11898474427179946072
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108356.P11898474427179946072

namespace A108356

/-- `∑[char[2*comp[or(3, n)]]]` -/
def P11898474427179946072.Spec : Prop :=
  ∀ n, (P11898474427179946072.a n : ℤ) = A108356 n

end A108356

/-! ## A108356.P9092750533513251300

`∑[char[∑[and(6, n%5)]]]`
-/

namespace A108356.P9092750533513251300
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 6 (n % 5)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108356.P9092750533513251300

namespace A108356

/-- `∑[char[∑[and(6, n%5)]]]` -/
def P9092750533513251300.Spec : Prop :=
  ∀ n, (P9092750533513251300.a n : ℤ) = A108356 n

end A108356

/-! ## A108356.P7203567614685174783

`ceil(∑[val(or(4, n), 2)]/2)`
-/

namespace A108356.P7203567614685174783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Nat.lor 4 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2⌉

end

end A108356.P7203567614685174783

namespace A108356

/-- `ceil(∑[val(or(4, n), 2)]/2)` -/
def P7203567614685174783.Spec : Prop :=
  ∀ n, P7203567614685174783.a n = A108356 n

end A108356

/-! ## A108356.P11033775097443316655

`round(∑[val(or(4, n), 2)]/2)`
-/

namespace A108356.P11033775097443316655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Nat.lor 4 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2)

end

end A108356.P11033775097443316655

namespace A108356

/-- `round(∑[val(or(4, n), 2)]/2)` -/
def P11033775097443316655.Spec : Prop :=
  ∀ n, P11033775097443316655.a n = A108356 n

end A108356

/-! ## A108356.P5718698910181754950

`fp[a(n-3)+8]` with `a(0)=0, a(1)=2, a(2)=4`
-/

namespace A108356.P5718698910181754950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 4] fun n f1 =>
  f1 (n - 3) + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A108356.P5718698910181754950

namespace A108356

/-- `fp[a(n-3)+8]` -/
def P5718698910181754950.Spec : Prop :=
  ∀ n, (P5718698910181754950.a n : ℤ) = A108356 n

end A108356

/-! ## A108356.P8560079074830680786

`∑[(((n+1)%8)%7)%2]`
-/

namespace A108356.P8560079074830680786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 8 % 7 % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108356.P8560079074830680786

namespace A108356

/-- `∑[(((n+1)%8)%7)%2]` -/
def P8560079074830680786.Spec : Prop :=
  ∀ n, (P8560079074830680786.a n : ℤ) = A108356 n

end A108356

/-! ## A108356.P6845388816254678084

`∑[char[a(n-3)+8]]` with `a(0)=0, a(1)=2, a(2)=4`
-/

namespace A108356.P6845388816254678084
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 4] fun n f2 =>
  f2 (n - 3) + 8

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108356.P6845388816254678084

namespace A108356

/-- `∑[char[a(n-3)+8]]` -/
def P6845388816254678084.Spec : Prop :=
  ∀ n, (P6845388816254678084.a n : ℤ) = A108356 n

end A108356

/-! ## A108356.P8166450058409110369

`floor(∑[3-a(n-1)]/4)` with `a(0)=6, a(1)=0`
-/

namespace A108356.P8166450058409110369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6, 0] fun n f1 =>
  3 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4⌋

end

end A108356.P8166450058409110369

namespace A108356

/-- `floor(∑[3-a(n-1)]/4)` -/
def P8166450058409110369.Spec : Prop :=
  ∀ n, P8166450058409110369.a n = A108356 n

end A108356

/-! ## A108356.P3087400142324777549

`∑[char[ogf((2x+2x^2+4x^3)/(1-x-x^3+x^4))]]`
-/

namespace A108356.P3087400142324777549
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 2, 4] [1, -1, 0, -1, 1] n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108356.P3087400142324777549

namespace A108356

/-- `∑[char[ogf((2x+2x^2+4x^3)/(1-x-x^3+x^4))]]` -/
def P3087400142324777549.Spec : Prop :=
  ∀ n, (P3087400142324777549.a n : ℤ) = A108356 n

end A108356

/-! ## A108356.P7459995985039034372

`fp[2*∪[2*n+2*n+1, 2*n]]`
-/

namespace A108356.P7459995985039034372
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + (2 * n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A108356.P7459995985039034372

namespace A108356

/-- `fp[2*∪[2*n+2*n+1, 2*n]]` -/
def P7459995985039034372.Spec : Prop :=
  ∀ n, (P7459995985039034372.a n : ℤ) = A108356 n

end A108356

/-! ## A108356.P11970517591991936653

`∑[A108357(n)]`
-/

namespace A108356.P11970517591991936653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108357 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108356.P11970517591991936653

namespace A108356

/-- `∑[A108357(n)]` -/
def P11970517591991936653.Spec : Prop :=
  ∀ n, P11970517591991936653.a n = A108356 n

end A108356

/-! ## A108356.P11224835351338277612

`fp[A047464(n+1)]`
-/

namespace A108356.P11224835351338277612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047464 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A108356.P11224835351338277612

namespace A108356

/-- `fp[A047464(n+1)]` -/
def P11224835351338277612.Spec : Prop :=
  ∀ n, (P11224835351338277612.a n : ℤ) = A108356 n

end A108356

/-! ## A108356.P17378888763181104692

`∑[char[2*A131452(n)]]`
-/

namespace A108356.P17378888763181104692
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A131452 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108356.P17378888763181104692

namespace A108356

/-- `∑[char[2*A131452(n)]]` -/
def P17378888763181104692.Spec : Prop :=
  ∀ n, (P17378888763181104692.a n : ℤ) = A108356 n

end A108356

/-!
# A108357: Expansion of (1+x^2+x^4)/(1-x^8).

The programs for A108357, the canonical program `A108357.P16261361243069920264` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108357 has offset 0).

The definition of A108357 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^2+x^4)/(1-x^8))` (program `A108357.P16261361243069920264`, by `A108357.P16261361243069920264.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108357.P16261361243069920264

`ogf((1+x^2+x^4)/(1-x^8))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108357

/-- `ogf((1+x^2+x^4)/(1-x^8))` -/
def P16261361243069920264.Spec : Prop :=
  ∀ n, P16261361243069920264.a n = A108357 n

theorem P16261361243069920264.correct : P16261361243069920264.Spec := by
  intro n
  simp only [A108357]

end A108357

/-!
# A108358: A mod 2 triangle based on floor((n+2)/2).

The programs for A108358, the canonical program `A108358.P7658013607143002871` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108358 has offset 0).

The definition of A108358 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108358.P1163449944167767258

`A108359(C(row(n)+1, 2)+col(n))%2`
-/

namespace A108358.P1163449944167767258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108359 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n)) 2

end

end A108358.P1163449944167767258

namespace A108358

/-- `A108359(C(row(n)+1, 2)+col(n))%2` -/
def P1163449944167767258.Spec : Prop :=
  ∀ n, P1163449944167767258.a n = A108358 n

end A108358

/-! ## A108358.P7658013607143002871

`1-T(col(n)*T(row(n)-2, col(n)), 2)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108358

/-- `1-T(col(n)*T(row(n)-2, col(n)), 2)` -/
def P7658013607143002871.Spec : Prop :=
  ∀ n, P7658013607143002871.a n = A108358 n

theorem P7658013607143002871.correct : P7658013607143002871.Spec := by
  intro n
  simp only [A108358]

end A108358

/-! ## A108358.P15058941363717046411

`A108359(n)%2`
-/

namespace A108358.P15058941363717046411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108359 n) 2

end

end A108358.P15058941363717046411

namespace A108358

/-- `A108359(n)%2` -/
def P15058941363717046411.Spec : Prop :=
  ∀ n, P15058941363717046411.a n = A108358 n

end A108358

/-! ## A108358.P9630923345502551409

`round(A119329(n)/2)%2`
-/

namespace A108358.P9630923345502551409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A119329 n : ℚ) / 2)) 2

end

end A108358.P9630923345502551409

namespace A108358

/-- `round(A119329(n)/2)%2` -/
def P9630923345502551409.Spec : Prop :=
  ∀ n, P9630923345502551409.a n = A108358 n

end A108358

/-! ## A108358.P2549133699158119396

`(C(A004198(n), 2)+1)%2`
-/

namespace A108358.P2549133699158119396
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A004198 n).toNat 2 + 1) % 2

end

end A108358.P2549133699158119396

namespace A108358

/-- `(C(A004198(n), 2)+1)%2` -/
def P2549133699158119396.Spec : Prop :=
  ∀ n, (P2549133699158119396.a n : ℤ) = A108358 n

end A108358

/-! ## A108358.P4894350857421815650

`A133872(A004198(n))`
-/

namespace A108358.P4894350857421815650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133872 (A004198 n).toNat

end

end A108358.P4894350857421815650

namespace A108358

/-- `A133872(A004198(n))` -/
def P4894350857421815650.Spec : Prop :=
  ∀ n, P4894350857421815650.a n = A108358 n

end A108358

/-! ## A108358.P6604523363315951089

`A021913(A004198(n)+2)`
-/

namespace A108358.P6604523363315951089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021913 (A004198 n + 2).toNat

end

end A108358.P6604523363315951089

namespace A108358

/-- `A021913(A004198(n)+2)` -/
def P6604523363315951089.Spec : Prop :=
  ∀ n, P6604523363315951089.a n = A108358 n

end A108358

/-! ## A108358.P15827178207903371861

`and(A108359(n), A131843(n))`
-/

namespace A108358.P15827178207903371861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108359 n) (A131843 n)

end

end A108358.P15827178207903371861

namespace A108358

/-- `and(A108359(n), A131843(n))` -/
def P15827178207903371861.Spec : Prop :=
  ∀ n, P15827178207903371861.a n = A108358 n

end A108358

/-! ## A108358.P3150626516231993789

`and(A077860(n), A108359(n))`
-/

namespace A108358.P3150626516231993789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A077860 n) (A108359 n)

end

end A108358.P3150626516231993789

namespace A108358

/-- `and(A077860(n), A108359(n))` -/
def P3150626516231993789.Spec : Prop :=
  ∀ n, P3150626516231993789.a n = A108358 n

end A108358

/-! ## A108358.P1522695726485069501

`and(A077924(n), A108359(n))`
-/

namespace A108358.P1522695726485069501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A077924 n) (A108359 n)

end

end A108358.P1522695726485069501

namespace A108358

/-- `and(A077924(n), A108359(n))` -/
def P1522695726485069501.Spec : Prop :=
  ∀ n, P1522695726485069501.a n = A108358 n

end A108358

/-! ## A108358.P11088547515720796971

`and(A077853(n), A108359(n))`
-/

namespace A108358.P11088547515720796971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A077853 n) (A108359 n)

end

end A108358.P11088547515720796971

namespace A108358

/-- `and(A077853(n), A108359(n))` -/
def P11088547515720796971.Spec : Prop :=
  ∀ n, P11088547515720796971.a n = A108358 n

end A108358

/-! ## A108358.P16246999185517640347

`and(A077891(n), A108359(n))`
-/

namespace A108358.P16246999185517640347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A077891 n) (A108359 n)

end

end A108358.P16246999185517640347

namespace A108358

/-- `and(A077891(n), A108359(n))` -/
def P16246999185517640347.Spec : Prop :=
  ∀ n, P16246999185517640347.a n = A108358 n

end A108358

/-! ## A108358.P15724065877669890260

`and(A077881(n), A108359(n))`
-/

namespace A108358.P15724065877669890260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A077881 n) (A108359 n)

end

end A108358.P15724065877669890260

namespace A108358

/-- `and(A077881(n), A108359(n))` -/
def P15724065877669890260.Spec : Prop :=
  ∀ n, P15724065877669890260.a n = A108358 n

end A108358

/-! ## A108358.P15210451956493787586

`and(A083318(n), A108359(n))`
-/

namespace A108358.P15210451956493787586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083318 n) (A108359 n)

end

end A108358.P15210451956493787586

namespace A108358

/-- `and(A083318(n), A108359(n))` -/
def P15210451956493787586.Spec : Prop :=
  ∀ n, P15210451956493787586.a n = A108358 n

end A108358

/-! ## A108358.P16995859030257851732

`and(A048578(n), A108359(n))`
-/

namespace A108358.P16995859030257851732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A048578 n) (A108359 n)

end

end A108358.P16995859030257851732

namespace A108358

/-- `and(A048578(n), A108359(n))` -/
def P16995859030257851732.Spec : Prop :=
  ∀ n, P16995859030257851732.a n = A108358 n

end A108358

/-! ## A108358.P4484415611795107567

`and(A108359(n), A114001(n))`
-/

namespace A108358.P4484415611795107567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108359 n) (A114001 n)

end

end A108358.P4484415611795107567

namespace A108358

/-- `and(A108359(n), A114001(n))` -/
def P4484415611795107567.Spec : Prop :=
  ∀ n, P4484415611795107567.a n = A108358 n

end A108358

/-! ## A108358.P4877390384786836861

`and(A020737(n), A108359(n))`
-/

namespace A108358.P4877390384786836861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A020737 n) (A108359 n)

end

end A108358.P4877390384786836861

namespace A108358

/-- `and(A020737(n), A108359(n))` -/
def P4877390384786836861.Spec : Prop :=
  ∀ n, P4877390384786836861.a n = A108358 n

end A108358

/-! ## A108358.P17300656617638257341

`and(A033622(n), A108359(n))`
-/

namespace A108358.P17300656617638257341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033622 n) (A108359 n)

end

end A108358.P17300656617638257341

namespace A108358

/-- `and(A033622(n), A108359(n))` -/
def P17300656617638257341.Spec : Prop :=
  ∀ n, P17300656617638257341.a n = A108358 n

end A108358

/-! ## A108358.P11092765943201575423

`and(A108359(n), A195744(n))`
-/

namespace A108358.P11092765943201575423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108359 n) (A195744 n)

end

end A108358.P11092765943201575423

namespace A108358

/-- `and(A108359(n), A195744(n))` -/
def P11092765943201575423.Spec : Prop :=
  ∀ n, P11092765943201575423.a n = A108358 n

end A108358

/-! ## A108358.P16281352561160604345

`and(A108359(n), A122041(n+1))`
-/

namespace A108358.P16281352561160604345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108359 n) (A122041 (n + 1))

end

end A108358.P16281352561160604345

namespace A108358

/-- `and(A108359(n), A122041(n+1))` -/
def P16281352561160604345.Spec : Prop :=
  ∀ n, P16281352561160604345.a n = A108358 n

end A108358

/-!
# A108359: A symmetric number triangle based on floor((n+2)/2).

The programs for A108359, there is no canonical definition to state claims against.
-/

/-! ## A108359.P3876557412402367573

`A100936(n)-A308857(A010894(n))`
-/

namespace A108359.P3876557412402367573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100936 n - A308857 (A010894 (n + 21)).toNat

end

end A108359.P3876557412402367573

/-!
# A108360: Expansion of (1-2x)^2/((1-x)^2(1-2x-x^2)^2).

The programs for A108360, the canonical program `A108360.P9356856718778475976` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108360 has offset 0).

The definition of A108360 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-4x+4x^2)/(1-6x+11x^2-4x^3-5x^4+2x^5+x^6))` (program `A108360.P9356856718778475976`, by `A108360.P9356856718778475976.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108360.P9356856718778475976

`ogf((1-4x+4x^2)/(1-6x+11x^2-4x^3-5x^4+2x^5+x^6))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108360

/-- `ogf((1-4x+4x^2)/(1-6x+11x^2-4x^3-5x^4+2x^5+x^6))` -/
def P9356856718778475976.Spec : Prop :=
  ∀ n, P9356856718778475976.a n = A108360 n

theorem P9356856718778475976.correct : P9356856718778475976.Spec := by
  intro n
  simp only [A108360]

end A108360

/-! ## A108360.P11543105952861114773

`∑{#}[n, A171842(#)*A171842(n-#)]`
-/

namespace A108360.P11543105952861114773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A171842 k * A171842 (n - k)

end

end A108360.P11543105952861114773

namespace A108360

/-- `∑{#}[n, A171842(#)*A171842(n-#)]` -/
def P11543105952861114773.Spec : Prop :=
  ∀ n, P11543105952861114773.a n = A108360 n

end A108360

/-! ## A108360.P15563532672908890628

`∑[A291142(n+1)-∑[A291142(n)]]`
-/

namespace A108360.P15563532672908890628
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291142 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291142 (n + 1) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108360.P15563532672908890628

namespace A108360

/-- `∑[A291142(n+1)-∑[A291142(n)]]` -/
def P15563532672908890628.Spec : Prop :=
  ∀ n, P15563532672908890628.a n = A108360 n

end A108360

/-! ## A108360.P16341890541203420546

`∑[∑[A188285(∑[n+1]+1)]]`
-/

namespace A108360.P16341890541203420546
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188285 (∑ j ∈ Finset.range (n + 1), f3 j + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108360.P16341890541203420546

namespace A108360

/-- `∑[∑[A188285(∑[n+1]+1)]]` -/
def P16341890541203420546.Spec : Prop :=
  ∀ n, P16341890541203420546.a n = A108360 n

end A108360

/-! ## A108360.P13239354716565094712

`A051163(n)-A230595(A038561(n))`
-/

namespace A108360.P13239354716565094712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051163 n - A230595 (A038561 n).toNat

end

end A108360.P13239354716565094712

namespace A108360

/-- `A051163(n)-A230595(A038561(n))` -/
def P13239354716565094712.Spec : Prop :=
  ∀ n, P13239354716565094712.a n = A108360 n

end A108360

/-!
# A108361: Diagonal sums of number triangle A108359.

The programs for A108361, the canonical program `A108361.P85387957791751587` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108361 has offset 0).

The definition of A108361 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 374 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108361.P85387957791751587

`ogf((1-2x-x^2+2x^3+x^4)/(1-3x+4x^3+2x^4-2x^5-4x^6+x^8+x^9))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108361

/-- `ogf((1-2x-x^2+2x^3+x^4)/(1-3x+4x^3+2x^4-2x^5-4x^6+x^8+x^9))` -/
def P85387957791751587.Spec : Prop :=
  ∀ n, P85387957791751587.a n = A108361 n

theorem P85387957791751587.correct : P85387957791751587.Spec := by
  intro n
  simp only [A108361]

end A108361

/-! ## A108361.P1799090518094635130

`A008619(A172534(n+1)+A017994(n))`
-/

namespace A108361.P1799090518094635130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A172534 (n + 1) + A017994 n).toNat

end

end A108361.P1799090518094635130

namespace A108361

/-- `A008619(A172534(n+1)+A017994(n))` -/
def P1799090518094635130.Spec : Prop :=
  ∀ n, P1799090518094635130.a n = A108361 n

end A108361

/-! ## A108361.P8258708822124479852

`A100196(A000636(n+1))`
-/

namespace A108361.P8258708822124479852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A000636 (n + 1)).toNat

end

end A108361.P8258708822124479852

namespace A108361

/-- `A100196(A000636(n+1))` -/
def P8258708822124479852.Spec : Prop :=
  ∀ n, P8258708822124479852.a n = A108361 n

end A108361

/-! ## A108361.P6452210148814293038

`A008618(9*A017994(n))`
-/

namespace A108361.P6452210148814293038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 (9 * A017994 n).toNat

end

end A108361.P6452210148814293038

namespace A108361

/-- `A008618(9*A017994(n))` -/
def P6452210148814293038.Spec : Prop :=
  ∀ n, P6452210148814293038.a n = A108361 n

end A108361

/-! ## A108361.P1867977337785466229

`A008651(15*A017994(n))`
-/

namespace A108361.P1867977337785466229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (15 * A017994 n).toNat

end

end A108361.P1867977337785466229

namespace A108361

/-- `A008651(15*A017994(n))` -/
def P1867977337785466229.Spec : Prop :=
  ∀ n, P1867977337785466229.a n = A108361 n

end A108361

/-!
# A108362: Pair reversal of Fibonacci numbers.

The programs for A108362, the canonical program `A108362.P1052182436485309533` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108362 has offset 0).

The definition of A108362 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108362.P10259131318538180252

`ogf((1-x^2+x^3)/(1-3x^2+x^4))`
-/

namespace A108362.P10259131318538180252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, 1] [1, 0, -3, 0, 1] n

end

end A108362.P10259131318538180252

namespace A108362

/-- `ogf((1-x^2+x^3)/(1-3x^2+x^4))` -/
def P10259131318538180252.Spec : Prop :=
  ∀ n, P10259131318538180252.a n = A108362 n

/-- Found by the tactic `generating_function`. -/
theorem P10259131318538180252.correct : P10259131318538180252.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108362, Nat.add_sub_cancel, A108362.P10259131318538180252.a, A108362.P1052182436485309533.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A108362

/-! ## A108362.P1052182436485309533

`3*a(n-2)-a(n-4)` with `a(0)=1, a(1)=0, a(2)=2, a(3)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108362

/-- `3*a(n-2)-a(n-4)` -/
def P1052182436485309533.Spec : Prop :=
  ∀ n, P1052182436485309533.a n = A108362 n

theorem P1052182436485309533.correct : P1052182436485309533.Spec := by
  intro n
  simp only [A108362]

end A108362

/-! ## A108362.P11701299926016320628

`A000045(n+(-1)^n)`
-/

namespace A108362.P11701299926016320628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 ((n : ℤ) + (-1) ^ n).toNat

end

end A108362.P11701299926016320628

namespace A108362

/-- `A000045(n+(-1)^n)` -/
def P11701299926016320628.Spec : Prop :=
  ∀ n, P11701299926016320628.a n = A108362 n

end A108362

/-! ## A108362.P4198183551531566048

`A000045(xor(1, n))`
-/

namespace A108362.P4198183551531566048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.xor 1 n)

end

end A108362.P4198183551531566048

namespace A108362

/-- `A000045(xor(1, n))` -/
def P4198183551531566048.Spec : Prop :=
  ∀ n, P4198183551531566048.a n = A108362 n

end A108362

/-! ## A108362.P5152069669889768805

`abs(A236191(xor(1, n)))`
-/

namespace A108362.P5152069669889768805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A236191 (Nat.xor 1 n)|

end

end A108362.P5152069669889768805

namespace A108362

/-- `abs(A236191(xor(1, n)))` -/
def P5152069669889768805.Spec : Prop :=
  ∀ n, P5152069669889768805.a n = A108362 n

end A108362

/-! ## A108362.P4836667527823267895

`A098054(2*n+5)`
-/

namespace A108362.P4836667527823267895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098054 (2 * n + 5)

end

end A108362.P4836667527823267895

namespace A108362

/-- `A098054(2*n+5)` -/
def P4836667527823267895.Spec : Prop :=
  ∀ n, P4836667527823267895.a n = A108362 n

end A108362

/-! ## A108362.P14147232402401292754

`A212804(xor(1, n)+1)`
-/

namespace A108362.P14147232402401292754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (Nat.xor 1 n + 1)

end

end A108362.P14147232402401292754

namespace A108362

/-- `A212804(xor(1, n)+1)` -/
def P14147232402401292754.Spec : Prop :=
  ∀ n, P14147232402401292754.a n = A108362 n

end A108362

/-! ## A108362.P15240878302592494192

`A001611(xor(1, n))-1`
-/

namespace A108362.P15240878302592494192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (Nat.xor 1 n) - 1

end

end A108362.P15240878302592494192

namespace A108362

/-- `A001611(xor(1, n))-1` -/
def P15240878302592494192.Spec : Prop :=
  ∀ n, P15240878302592494192.a n = A108362 n

end A108362

/-! ## A108362.P14487583554462763058

`A053602(2*xor(1, n))`
-/

namespace A108362.P14487583554462763058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (2 * Nat.xor 1 n)

end

end A108362.P14487583554462763058

namespace A108362

/-- `A053602(2*xor(1, n))` -/
def P14487583554462763058.Spec : Prop :=
  ∀ n, P14487583554462763058.a n = A108362 n

end A108362

/-! ## A108362.P8892650605764622316

`A103609(2*xor(1, n))`
-/

namespace A108362.P8892650605764622316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (2 * Nat.xor 1 n)

end

end A108362.P8892650605764622316

namespace A108362

/-- `A103609(2*xor(1, n))` -/
def P8892650605764622316.Spec : Prop :=
  ∀ n, P8892650605764622316.a n = A108362 n

end A108362

/-! ## A108362.P6791412866188403789

`A302126(2*xor(1, n))`
-/

namespace A108362.P6791412866188403789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302126 (2 * Nat.xor 1 n)

end

end A108362.P6791412866188403789

namespace A108362

/-- `A302126(2*xor(1, n))` -/
def P6791412866188403789.Spec : Prop :=
  ∀ n, P6791412866188403789.a n = A108362 n

end A108362

/-! ## A108362.P10760274389255689114

`A129982(xor(3, 2*n))`
-/

namespace A108362.P10760274389255689114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129982 (Nat.xor 3 (2 * n))

end

end A108362.P10760274389255689114

namespace A108362

/-- `A129982(xor(3, 2*n))` -/
def P10760274389255689114.Spec : Prop :=
  ∀ n, P10760274389255689114.a n = A108362 n

end A108362

/-! ## A108362.P2069396343838417540

`A133586(n)-a(n-1)` with `a(0)=1`
-/

namespace A108362.P2069396343838417540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A133586 n - a (n - 1)

end

end A108362.P2069396343838417540

namespace A108362

/-- `A133586(n)-a(n-1)` -/
def P2069396343838417540.Spec : Prop :=
  ∀ n, P2069396343838417540.a n = A108362 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2069396343838417540.correct : P2069396343838417540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108362] [A108362.P2069396343838417540.a, A108362.P1052182436485309533.a] [A133586, A133586.P4276307540648654568.a]

end A108362

/-! ## A108362.P394562833760276321

`A000032(n-1)+a(n-2)-a(n-1)` with `a(0)=1, a(1)=0`
-/

namespace A108362.P394562833760276321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A000032 (n - 1) + (a (n - 2) - a (n - 1))

end

end A108362.P394562833760276321

namespace A108362

/-- `A000032(n-1)+a(n-2)-a(n-1)` -/
def P394562833760276321.Spec : Prop :=
  ∀ n, P394562833760276321.a n = A108362 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P394562833760276321.correct : P394562833760276321.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108362] [A108362.P394562833760276321.a, A108362.P1052182436485309533.a] [A000032, A000032.P8352177345629330861.a]

end A108362

/-! ## A108362.P7140257600234960805

`A327035(A047238(n+1))`
-/

namespace A108362.P7140257600234960805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327035 (A047238 (n + 1)).toNat

end

end A108362.P7140257600234960805

namespace A108362

/-- `A327035(A047238(n+1))` -/
def P7140257600234960805.Spec : Prop :=
  ∀ n, P7140257600234960805.a n = A108362 n

end A108362

/-! ## A108362.P6659380971561874710

`A094966(n+1)-A000045(n)`
-/

namespace A108362.P6659380971561874710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094966 (n + 1) - A000045 n

end

end A108362.P6659380971561874710

namespace A108362

/-- `A094966(n+1)-A000045(n)` -/
def P6659380971561874710.Spec : Prop :=
  ∀ n, P6659380971561874710.a n = A108362 n

end A108362

/-! ## A108362.P8464162667691065499

`A000045(n+1)-A000045(n*A000035(n))`
-/

namespace A108362.P8464162667691065499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) - A000045 ((n : ℤ) * A000035 n).toNat

end

end A108362.P8464162667691065499

namespace A108362

/-- `A000045(n+1)-A000045(n*A000035(n))` -/
def P8464162667691065499.Spec : Prop :=
  ∀ n, P8464162667691065499.a n = A108362 n

end A108362

/-! ## A108362.P566194549037253999

`A000045(n+1)-A000045(n)*A059841(n+1)`
-/

namespace A108362.P566194549037253999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) - A000045 n * A059841 (n + 1)

end

end A108362.P566194549037253999

namespace A108362

/-- `A000045(n+1)-A000045(n)*A059841(n+1)` -/
def P566194549037253999.Spec : Prop :=
  ∀ n, P566194549037253999.a n = A108362 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P566194549037253999.correct : P566194549037253999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108362] [A108362.P566194549037253999.a, A108362.P1052182436485309533.a] [A000045, A000045.P11838749114346432762.a, A059841, A059841.P7264174615531153985.a]

end A108362

/-! ## A108362.P3940817854781092679

`A109794(n)-A094966(n)`
-/

namespace A108362.P3940817854781092679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109794 n - A094966 n

end

end A108362.P3940817854781092679

namespace A108362

/-- `A109794(n)-A094966(n)` -/
def P3940817854781092679.Spec : Prop :=
  ∀ n, P3940817854781092679.a n = A108362 n

end A108362

/-!
# A108363: Triangle read by rows, generated from A108350.

The programs for A108363, there is no canonical definition to state claims against.
-/

/-! ## A108363.P6167908156814893299

`A122180(A034327(n))+A007318(n)`
-/

namespace A108363.P6167908156814893299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122180 (A034327 n).toNat + A007318 n

end

end A108363.P6167908156814893299

/-! ## A108363.P5228658776122387392

`A025442(A208673(n))+A007318(n)`
-/

namespace A108363.P5228658776122387392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025442 (A208673 n).toNat + A007318 n

end

end A108363.P5228658776122387392

/-! ## A108363.P15501185477390168089

`A259195(A004070(n))+A007318(n)`
-/

namespace A108363.P15501185477390168089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259195 (A004070 n).toNat + A007318 n

end

end A108363.P15501185477390168089

/-! ## A108363.P10000506697006781497

`A263442(A054124(n))+A014473(n)`
-/

namespace A108363.P10000506697006781497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263442 (A054124 n).toNat + A014473 n

end

end A108363.P10000506697006781497

/-! ## A108363.P15629369275807029275

`A337620(A060701(n))+A007318(n)`
-/

namespace A108363.P15629369275807029275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337620 (A060701 n).toNat + A007318 n

end

end A108363.P15629369275807029275

/-!
# A108366: L(n,n), where L is defined as in A108299.

The programs for A108366, the canonical program `A108366.P9454822049679144965` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108366 has offset 0).

The definition of A108366 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108366.P9454822049679144965

`∑{#}[n, C(n+#, 2*#)*(n-2)^#]`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108366

/-- `∑{#}[n, C(n+#, 2*#)*(n-2)^#]` -/
def P9454822049679144965.Spec : Prop :=
  ∀ n, P9454822049679144965.a n = A108366 n

theorem P9454822049679144965.correct : P9454822049679144965.Spec := by
  intro n
  simp only [A108366]

end A108366

/-! ## A108366.P10110775029722374524

`abs(A299045(2*n²+1))`
-/

namespace A108366.P10110775029722374524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A299045 (2 * n ^ 2 + 1)|

end

end A108366.P10110775029722374524

namespace A108366

/-- `abs(A299045(2*n²+1))` -/
def P10110775029722374524.Spec : Prop :=
  ∀ n, P10110775029722374524.a n = A108366 n

end A108366

/-! ## A108366.P16792827246154970336

`A218220(2*(n+1)²)`
-/

namespace A108366.P16792827246154970336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218220 (2 * (n + 1) ^ 2)

end

end A108366.P16792827246154970336

namespace A108366

/-- `A218220(2*(n+1)²)` -/
def P16792827246154970336.Spec : Prop :=
  ∀ n, P16792827246154970336.a n = A108366 n

end A108366

/-!
# A108367: L(n,-n), where L is defined as in A108299.

The programs for A108367, the canonical program `A108367.P11052575469943500746` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108367 has offset 0).

The definition of A108367 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108367.P11052575469943500746

`∑{#}[n, (-1)^#*C(n+#, 2*#)*(n+2)^#]`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108367

/-- `∑{#}[n, (-1)^#*C(n+#, 2*#)*(n+2)^#]` -/
def P11052575469943500746.Spec : Prop :=
  ∀ n, P11052575469943500746.a n = A108367 n

theorem P11052575469943500746.correct : P11052575469943500746.Spec := by
  intro n
  simp only [A108367]

end A108367

/-! ## A108367.P14693677588649929333

`A098495(∑[record[2*(n+2)/gcd(4, n)]])`
-/

namespace A108367.P14693677588649929333
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((n + 2 : ℚ) / (Nat.gcd 4 n : ℚ))

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098495 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A108367.P14693677588649929333

namespace A108367

/-- `A098495(∑[record[2*(n+2)/gcd(4, n)]])` -/
def P14693677588649929333.Spec : Prop :=
  ∀ n, P14693677588649929333.a n = A108367 n

end A108367

/-!
# A108368: Coefficients of x/(1-3*x-3*x^2-x^3).

The programs for A108368, the canonical program `A108368.P8854178705552761750` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108368 has offset 0).

The definition of A108368 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108368.P4808183049615872076

`ogf(x/(1-3x-3x^2-x^3))`
-/

namespace A108368.P4808183049615872076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -3, -3, -1] n

end

end A108368.P4808183049615872076

namespace A108368

/-- `ogf(x/(1-3x-3x^2-x^3))` -/
def P4808183049615872076.Spec : Prop :=
  ∀ n, P4808183049615872076.a n = A108368 n

/-- Found by the tactic `generating_function`. -/
theorem P4808183049615872076.correct : P4808183049615872076.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108368, Nat.add_sub_cancel, A108368.P4808183049615872076.a, A108368.P8854178705552761750.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A108368

/-! ## A108368.P8854178705552761750

`3*a(n-1)+3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=3`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108368

/-- `3*a(n-1)+3*a(n-2)+a(n-3)` -/
def P8854178705552761750.Spec : Prop :=
  ∀ n, (P8854178705552761750.a n : ℤ) = A108368 n

theorem P8854178705552761750.correct : P8854178705552761750.Spec := by
  intro n
  simp only [A108368]

end A108368

/-! ## A108368.P7506460831122841797

`round(a(n-1)/(2^(1/3)-1))` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A108368.P7506460831122841797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℝ) / ((2 : ℝ) ^ ((1 : ℚ) / 3 : ℝ) - 1))

end

end A108368.P7506460831122841797

namespace A108368

/-- `round(a(n-1)/(2^(1/3)-1))` -/
def P7506460831122841797.Spec : Prop :=
  ∀ n, P7506460831122841797.a n = A108368 n

end A108368

/-! ## A108368.P450421384656143238

`a(n-3)+3*(a(n-1)+a(n-2))` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A108368.P450421384656143238
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  a (n - 3) + 3 * (a (n - 1) + a (n - 2))

end

end A108368.P450421384656143238

namespace A108368

/-- `a(n-3)+3*(a(n-1)+a(n-2))` -/
def P450421384656143238.Spec : Prop :=
  ∀ n, (P450421384656143238.a n : ℤ) = A108368 n

/-- Found by the tactic `keepers_merged`. -/
theorem P450421384656143238.correct : P450421384656143238.Spec := by
  sequence_tactic Tactics.keepers_merged [A108368] [A108368.P450421384656143238.a, A108368.P8854178705552761750.a] []

end A108368

/-! ## A108368.P922162778816614265

`∑{#}[n, C(n, #)*A377119(#)]`
-/

namespace A108368.P922162778816614265
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A377119 k

end

end A108368.P922162778816614265

namespace A108368

/-- `∑{#}[n, C(n, #)*A377119(#)]` -/
def P922162778816614265.Spec : Prop :=
  ∀ n, P922162778816614265.a n = A108368 n

end A108368

/-! ## A108368.P3800418532192335778

`∑[A237988(abs(1-n)+2*n-1)]`
-/

namespace A108368.P3800418532192335778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237988 (|1 - (n : ℤ)| + ((2 * n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108368.P3800418532192335778

namespace A108368

/-- `∑[A237988(abs(1-n)+2*n-1)]` -/
def P3800418532192335778.Spec : Prop :=
  ∀ n, P3800418532192335778.a n = A108368 n

end A108368

/-! ## A108368.P12673228186490542021

`∑[A109528(3*n)]`
-/

namespace A108368.P12673228186490542021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109528 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108368.P12673228186490542021

namespace A108368

/-- `∑[A109528(3*n)]` -/
def P12673228186490542021.Spec : Prop :=
  ∀ n, P12673228186490542021.a n = A108368 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12673228186490542021.correct : P12673228186490542021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108368] [A108368.P12673228186490542021.f1, A108368.P12673228186490542021.a, A108368.P8854178705552761750.a] [A109528, A109528.P466323676009869903.a]

end A108368

/-! ## A108368.P1354279629538941650

`∑[A237988(3*n+1)]-A237988(3*n+1)`
-/

namespace A108368.P1354279629538941650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237988 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A237988 (3 * n + 1)

end

end A108368.P1354279629538941650

namespace A108368

/-- `∑[A237988(3*n+1)]-A237988(3*n+1)` -/
def P1354279629538941650.Spec : Prop :=
  ∀ n, P1354279629538941650.a n = A108368 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1354279629538941650.correct : P1354279629538941650.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108368] [A108368.P1354279629538941650.f1, A108368.P1354279629538941650.a, A108368.P8854178705552761750.a] [A237988, A237988.P14902175178545943520.a]

end A108368

/-! ## A108368.P6049893981508938275

`∑[A109530(2*n+1+n)]`
-/

namespace A108368.P6049893981508938275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109530 (2 * n + 1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108368.P6049893981508938275

namespace A108368

/-- `∑[A109530(2*n+1+n)]` -/
def P6049893981508938275.Spec : Prop :=
  ∀ n, P6049893981508938275.a n = A108368 n

end A108368

/-!
# A108369: Coefficients of x/(1+3*x+3*x^2-x^3).

The programs for A108369, the canonical program `A108369.P14254000629739705594` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108369 has offset 0).

The definition of A108369 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108369.P14254000629739705594

`ogf(x/(1+3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108369

/-- `ogf(x/(1+3x+3x^2-x^3))` -/
def P14254000629739705594.Spec : Prop :=
  ∀ n, P14254000629739705594.a n = A108369 n

theorem P14254000629739705594.correct : P14254000629739705594.Spec := by
  intro n
  simp only [A108369]

end A108369

/-!
# A108370: Numbers whose primal code characteristic = 0, that is, positive n for which A108352(n) = 0.

The programs for A108370, there is no canonical definition to state claims against.
-/

/-! ## A108370.P3968808486302733862

`eq[char[A001747(n+1)], A108352(n+1)]+1`
-/

namespace A108370.P3968808486302733862
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001747 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108352 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n + 1

end

end A108370.P3968808486302733862

/-! ## A108370.P3161384577963203591

`eq[round(A070014(n+2)/10), A108352(n+1)]+1`
-/

namespace A108370.P3161384577963203591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A070014 (n + 2) : ℚ) / 10)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108352 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A108370.P3161384577963203591

/-! ## A108370.P6933849936473892137

`eq[char[2*A000040(n+3)], A108352(n+1)]+1`
-/

namespace A108370.P6933849936473892137
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000040 (n + 3)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108352 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n + 1

end

end A108370.P6933849936473892137

/-! ## A108370.P2608550832786211846

`eq[A048298(n+1), A108352(A233583(n+1))]`
-/

namespace A108370.P2608550832786211846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048298 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108352 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108370.P2608550832786211846

/-! ## A108370.P4221942582588830102

`comp[A111801(n+1)-1]+1`
-/

namespace A108370.P4221942582588830102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111801 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A108370.P4221942582588830102

/-!
# A108371: Table of primal compositional powers (n o)^k, where "o" denotes the primal composition operator, as illustrated in sequence A106177 and where (n o)^k = n o ... o n, with k occurrences of n.

The programs for A108371, there is no canonical definition to state claims against.
-/

/-! ## A108371.P6971222503027602926

`gcd(A004736(n+1), A343811(A219347(n)))`
-/

namespace A108371.P6971222503027602926
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004736 (n + 1)) (A343811 (A219347 n).toNat)

end

end A108371.P6971222503027602926

/-! ## A108371.P7400109616648334748

`gcd(A184973(A200370(n+1)), A200370(n+2))`
-/

namespace A108371.P7400109616648334748
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A184973 (A200370 (n + 1)).toNat) (A200370 (n + 2))

end

end A108371.P7400109616648334748

/-! ## A108371.P2126200991085480386

`A004736(n+1)^A341743(A331461(n))`
-/

namespace A108371.P2126200991085480386
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004736 (n + 1) : ℚ) ^ (A341743 (A331461 n).toNat : ℤ)

end

end A108371.P2126200991085480386

/-! ## A108371.P15136160846629743532

`A004736(n+1)^A233427(n)^A152151(n)`
-/

namespace A108371.P15136160846629743532
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A004736 (n + 1) : ℝ) ^ ((A233427 n : ℚ) ^ (A152151 n : ℤ) : ℝ)

end

end A108371.P15136160846629743532

/-! ## A108371.P5576907849987901474

`gcd(C(comp[∑[n]]-n, 2)-n, A127710(A057728(n+1)))`
-/

namespace A108371.P5576907849987901474
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ)) (A127710 (A057728 (n + 1)).toNat)

end

end A108371.P5576907849987901474

/-!
# A108372: Numbers whose primal code characteristic = 2, that is, positive n for which A108352(n) = 2.

The programs for A108372, there is no canonical definition to state claims against.
-/

/-! ## A108372.P6179136121301423555

`eq[2, A108352(n*A368247(n+2)+1)]+1`
-/

namespace A108372.P6179136121301423555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108352 ((n : ℤ) * A368247 (n + 2) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A108372.P6179136121301423555

/-! ## A108372.P16583946534090474368

`eq[2, A108352(n*A366906(2*n+1)+1)]+1`
-/

namespace A108372.P16583946534090474368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108352 ((n : ℤ) * A366906 (2 * n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A108372.P16583946534090474368

/-! ## A108372.P16645318074845302395

`∪[A000225(2*(n+2)), A325131(n+2)]`
-/

namespace A108372.P16645318074845302395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325131 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A108372.P16645318074845302395

/-! ## A108372.P6444169983991766026

`∪[A325131(n+2), A394295(A014137(n+4))]`
-/

namespace A108372.P6444169983991766026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325131 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394295 (A014137 (n + 4)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A108372.P6444169983991766026

/-! ## A108372.P75145830245114264

`∪[A203849(A270890(n+5)), A325131(n+2)]`
-/

namespace A108372.P75145830245114264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203849 (A270890 (n + 5)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325131 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A108372.P75145830245114264

/-!
# A108373: Numbers whose primal code characteristic = 3, that is, positive n for which A108352(n) = 3.

The programs for A108373, there is no canonical definition to state claims against.
-/

/-! ## A108373.P8175257593524193369

`lt[2, A108352(n+1)]+1`
-/

namespace A108373.P8175257593524193369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108352 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A108373.P8175257593524193369

/-! ## A108373.P2237672316865191589

`lt[2, A108352(A028310(n))]`
-/

namespace A108373.P2237672316865191589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108352 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A108373.P2237672316865191589

/-! ## A108373.P9363996379966678159

`eq[3, A108352(A060000(n+1))]`
-/

namespace A108373.P9363996379966678159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108352 (A060000 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108373.P9363996379966678159

/-! ## A108373.P11452633808019945921

`A153152(eq[3, A108352(n+1)])`
-/

namespace A108373.P11452633808019945921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108352 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A108373.P11452633808019945921

/-! ## A108373.P7821612835296520976

`eq[3, A108352(A233583(n+1))]`
-/

namespace A108373.P7821612835296520976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108352 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108373.P7821612835296520976

/-! ## A108373.P8552159269589845589

`eq[3, A108352(A065033(2*n))]`
-/

namespace A108373.P8552159269589845589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108352 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108373.P8552159269589845589

/-!
# A108374: Numbers whose primal code characteristic = 4, that is, positive n for which A108352(n) = 4.

The programs for A108374, there is no canonical definition to state claims against.
-/

/-! ## A108374.P16711935165634011394

`eq[4, A108352(A028310(n))]`
-/

namespace A108374.P16711935165634011394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108352 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108374.P16711935165634011394

/-! ## A108374.P13685162567834568893

`A108355(eq[4, A108352(n+1)])`
-/

namespace A108374.P13685162567834568893
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108352 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108355 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A108374.P13685162567834568893

/-!
# A108376: First "domino" sequence.

The programs for A108376, there is no canonical definition to state claims against.
-/

/-! ## A108376.P12439139256403000450

`xor(A025457(A007947(n+1)), A108392(n))`
-/

namespace A108376.P12439139256403000450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A025457 (A007947 (n + 1)).toNat) (A108392 n)

end

end A108376.P12439139256403000450

/-! ## A108376.P15058916602688394424

`A108379(n)-A179828(abs(A108390(n)))`
-/

namespace A108376.P15058916602688394424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108379 n - A179828 |A108390 n|.toNat

end

end A108376.P15058916602688394424

/-! ## A108376.P8740168721828805141

`A108379(n)-A016389(A275422(n))-char[10]`
-/

namespace A108376.P8740168721828805141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108379 n - A016389 (A275422 n).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A108376.P8740168721828805141

/-! ## A108376.P8249439648435533981

`A108379(n)-A328831(A000043(n+2))`
-/

namespace A108376.P8249439648435533981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108379 n - A328831 (A000043 (n + 2)).toNat

end

end A108376.P8249439648435533981

/-! ## A108376.P1048745842999489823

`A108392(n)-A328831(A005286(3*(n+1)))`
-/

namespace A108376.P1048745842999489823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108392 n - A328831 (A005286 (3 * (n + 1))).toNat

end

end A108376.P1048745842999489823

/-!
# A108377: Second "domino" sequence.

The programs for A108377, there is no canonical definition to state claims against.
-/

/-! ## A108377.P12064795810443415097

`A328831(A057813(n))+A108378(n)`
-/

namespace A108377.P12064795810443415097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328831 (A057813 n).toNat + A108378 n

end

end A108377.P12064795810443415097

/-! ## A108377.P18398338526158055220

`A341258(A111673(n))+A108378(n)`
-/

namespace A108377.P18398338526158055220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341258 (A111673 n).toNat + A108378 n

end

end A108377.P18398338526158055220

/-! ## A108377.P11682126446705733871

`A321537(A188403(n+1))+A108378(n)`
-/

namespace A108377.P11682126446705733871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321537 (A188403 (n + 1)).toNat + A108378 n

end

end A108377.P11682126446705733871

/-! ## A108377.P17123172334123157354

`A108379(n)+val(A108378(n+1), A108376(n+2))`
-/

namespace A108377.P17123172334123157354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108379 n + (SequenceMachineLib.valuation (A108378 (n + 1)).toNat (A108376 (n + 2)).toNat : ℤ)

end

end A108377.P17123172334123157354

/-! ## A108377.P6600078020177212536

`A108378(n)+val(A108378(n+1), A108392(n+2))`
-/

namespace A108377.P6600078020177212536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108378 n + (SequenceMachineLib.valuation (A108378 (n + 1)).toNat (A108392 (n + 2)).toNat : ℤ)

end

end A108377.P6600078020177212536

/-!
# A108378: Third "domino" sequence.

The programs for A108378, there is no canonical definition to state claims against.
-/

/-! ## A108378.P11761569584075607542

`xor(char[A199207(n)], A108379(n))`
-/

namespace A108378.P11761569584075607542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199207 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A108379 n)

end

end A108378.P11761569584075607542

/-! ## A108378.P4612270239163669358

`xor(char[A155578(n+1)], A108379(n))`
-/

namespace A108378.P4612270239163669358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155578 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A108379 n)

end

end A108378.P4612270239163669358

/-! ## A108378.P3530871940863464968

`A004525(A108379(n)+A108377(n))`
-/

namespace A108378.P3530871940863464968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A108379 n + A108377 n).toNat

end

end A108378.P3530871940863464968

/-! ## A108378.P13300403442706483305

`A108377(n)-A185124(Δ[A005286(n+1)])`
-/

namespace A108378.P13300403442706483305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005286 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108377 n - A185124 (f1 (n + 1) - f1 n).toNat

end

end A108378.P13300403442706483305

/-! ## A108378.P736858069793198078

`A108377(n)-A328831(A057813(n))`
-/

namespace A108378.P736858069793198078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108377 n - A328831 (A057813 n).toNat

end

end A108378.P736858069793198078

/-!
# A108379: Fourth "domino" sequence.

The programs for A108379, there is no canonical definition to state claims against.
-/

/-! ## A108379.P14047966434634296529

`xor(char[A199207(n)], A108378(n))`
-/

namespace A108379.P14047966434634296529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199207 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A108378 n)

end

end A108379.P14047966434634296529

/-! ## A108379.P10159746206356306647

`xor(char[A155578(n+1)], A108378(n))`
-/

namespace A108379.P10159746206356306647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155578 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A108378 n)

end

end A108379.P10159746206356306647

/-! ## A108379.P5113531645594225228

`A108377(n)-A328831(A057813(n))-char[8]`
-/

namespace A108379.P5113531645594225228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108377 n - A328831 (A057813 n).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A108379.P5113531645594225228

/-! ## A108379.P1698908671486981099

`A108377(n)-A341258(A111673(n))-char[8]`
-/

namespace A108379.P1698908671486981099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108377 n - A341258 (A111673 n).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A108379.P1698908671486981099

/-! ## A108379.P4781531140250230818

`A108377(n)-A321537(A188403(n+1))-char[8]`
-/

namespace A108379.P4781531140250230818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108377 n - A321537 (A188403 (n + 1)).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A108379.P4781531140250230818

/-!
# A108380: Least number of distinct n-th roots of unity summing to the smallest possible nonzero magnitude.

The programs for A108380, there is no canonical definition to state claims against.
-/

/-! ## A108380.P4303834064023734578

`A213911(xor(1, A167348(n+1)))`
-/

namespace A108380.P4303834064023734578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213911 (Int.xor 1 (A167348 (n + 1))).toNat

end

end A108380.P4303834064023734578

/-!
# A108382: Primes p such that p's set of distinct digits is {1,3,7}.

The programs for A108382, the canonical program `A108382.P2177617604254778483` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108382 has offset 1).

The definition of A108382 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 270 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108382.P2177617604254778483

`∩[A235155(n+1), A260379(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A108382

/-- `∩[A235155(n+1), A260379(n+1)]` -/
def P2177617604254778483.Spec : Prop :=
  ∀ n, (P2177617604254778483.a n : ℤ) = A108382 (n + 1)

theorem P2177617604254778483.correct : P2177617604254778483.Spec := by
  intro n
  simp only [A108382, Nat.add_sub_cancel]

end A108382

/-!
# A108383: Primes p such that p's set of distinct digits is {1,3,9}.

The programs for A108383, the canonical program `A108383.P2780555083051376542` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108383 has offset 1).

The definition of A108383 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 294 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108383.P7723646014130292054

`∩[A243536(n+1), A329761(n+1)]`
-/

namespace A108383.P7723646014130292054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243536 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329761 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108383.P7723646014130292054

namespace A108383

/-- `∩[A243536(n+1), A329761(n+1)]` -/
def P7723646014130292054.Spec : Prop :=
  ∀ n, (P7723646014130292054.a n : ℤ) = A108383 (n + 1)

end A108383

/-! ## A108383.P2780555083051376542

`∩[A174813(n+1), A235155(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A108383

/-- `∩[A174813(n+1), A235155(n+1)]` -/
def P2780555083051376542.Spec : Prop :=
  ∀ n, (P2780555083051376542.a n : ℤ) = A108383 (n + 1)

theorem P2780555083051376542.correct : P2780555083051376542.Spec := by
  intro n
  simp only [A108383, Nat.add_sub_cancel]

end A108383

/-! ## A108383.P677857473252029669

`∩[A235155(n+1), A329761(n+1)]`
-/

namespace A108383.P677857473252029669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235155 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329761 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108383.P677857473252029669

namespace A108383

/-- `∩[A235155(n+1), A329761(n+1)]` -/
def P677857473252029669.Spec : Prop :=
  ∀ n, (P677857473252029669.a n : ℤ) = A108383 (n + 1)

end A108383

/-!
# A108384: Primes p such that p's set of distinct digits is {1,7,9}.

The programs for A108384, the canonical program `A108384.P3420882242700772071` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108384 has offset 1).

The definition of A108384 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 242 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108384.P3420882242700772071

`∩[A235155(n+1), A260893(n+1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A108384

/-- `∩[A235155(n+1), A260893(n+1)]` -/
def P3420882242700772071.Spec : Prop :=
  ∀ n, (P3420882242700772071.a n : ℤ) = A108384 (n + 1)

theorem P3420882242700772071.correct : P3420882242700772071.Spec := by
  intro n
  simp only [A108384, Nat.add_sub_cancel]

end A108384

/-!
# A108386: Primes p such that p's set of distinct digits is {1,3,7,9}.

The programs for A108386, there is no canonical definition to state claims against.
-/

/-! ## A108386.P2732039039104300234

`A323579(n+25)`
-/

namespace A108386.P2732039039104300234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323579 (n + 25)

end

end A108386.P2732039039104300234

/-! ## A108386.P17989630805016175682

`filter[A086259(n+1), A178788(#)]`
-/

namespace A108386.P17989630805016175682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086259 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A178788 (f1 j).toNat = 1) n)

end

end A108386.P17989630805016175682

/-! ## A108386.P6960542153012294648

`∩[A086259(n+1), A155045(n+1)]`
-/

namespace A108386.P6960542153012294648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086259 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155045 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108386.P6960542153012294648

/-!
# A108388: Transmutable primes: Primes with distinct digits d_i, i=1,m (2<=m<=4) such that simultaneously exchanging all occurrences of any one pair (d_i,d_j), i<>j results in a prime.

The programs for A108388, there is no canonical definition to state claims against.
-/

/-! ## A108388.P16309352963729086029

`∩[A090934(n+1), A296520(n+1)]`
-/

namespace A108388.P16309352963729086029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090934 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296520 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108388.P16309352963729086029

/-!
# A108390: Expansion of (-1-x-x^2-4*x^3-4*x^4+4*x^5+x^6+x^7+x^8) / ((x+1)*(x^2-x+1)*(x^2+x-1)*(x^4-x^3+2*x^2+x+1)).

The programs for A108390, the canonical program `A108390.P11654535511807540295` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108390 has offset 0).

The definition of A108390 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x+x^2+4x^3+4x^4-4x^5-x^6-x^7-x^8)/(1-3x^3-5x^6-x^9))` (program `A108390.P11654535511807540295`, by `A108390.P11654535511807540295.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108390.P9431224858553052858

`3*a(n-3)+5*a(n-6)+a(n-9)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=7, a(4)=7, a(5)=-1, a(6)=25, a(7)=25, a(8)=1`
-/

namespace A108390.P9431224858553052858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 7, 7, -1, 25, 25, 1] fun n a =>
  3 * a (n - 3) + 5 * a (n - 6) + a (n - 9)

end

end A108390.P9431224858553052858

namespace A108390

/-- `3*a(n-3)+5*a(n-6)+a(n-9)` -/
def P9431224858553052858.Spec : Prop :=
  ∀ n, P9431224858553052858.a n = A108390 n

/-- Found by the tactic `generating_function`. -/
theorem P9431224858553052858.correct : P9431224858553052858.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108390, Nat.add_sub_cancel, A108390.P9431224858553052858.a, A108390.P11654535511807540295.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A108390

/-! ## A108390.P11654535511807540295

`ogf((1+x+x^2+4x^3+4x^4-4x^5-x^6-x^7-x^8)/(1-3x^3-5x^6-x^9))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108390

/-- `ogf((1+x+x^2+4x^3+4x^4-4x^5-x^6-x^7-x^8)/(1-3x^3-5x^6-x^9))` -/
def P11654535511807540295.Spec : Prop :=
  ∀ n, P11654535511807540295.a n = A108390 n

theorem P11654535511807540295.correct : P11654535511807540295.Spec := by
  intro n
  simp only [A108390]

end A108390

/-!
# A108391: Expansion of (1 - x + 3*x^2 + 4*x^4 + 8*x^5 + 3*x^6 + x^7 + x^8) / ((1 + x)*(1 - x + x^2)*(1 - x - x^2)*(1 + x + 2*x^2 - x^3 + x^4)).

The programs for A108391, the canonical program `A108391.P11012521163416688504` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108391 has offset 0).

The definition of A108391 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x+3x^2+4x^4+8x^5+3x^6+x^7+x^8)/(1-3x^3-5x^6-x^9))` (program `A108391.P11012521163416688504`, by `A108391.P11012521163416688504.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108391.P1557744097195101757

`3*a(n-3)+5*a(n-6)+a(n-9)` with `a(0)=1, a(1)=-1, a(2)=3, a(3)=3, a(4)=1, a(5)=17, a(6)=17, a(7)=-1, a(8)=67`
-/

namespace A108391.P1557744097195101757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 3, 3, 1, 17, 17, -1, 67] fun n a =>
  3 * a (n - 3) + 5 * a (n - 6) + a (n - 9)

end

end A108391.P1557744097195101757

namespace A108391

/-- `3*a(n-3)+5*a(n-6)+a(n-9)` -/
def P1557744097195101757.Spec : Prop :=
  ∀ n, P1557744097195101757.a n = A108391 n

/-- Found by the tactic `generating_function`. -/
theorem P1557744097195101757.correct : P1557744097195101757.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108391, Nat.add_sub_cancel, A108391.P1557744097195101757.a, A108391.P11012521163416688504.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A108391

/-! ## A108391.P11012521163416688504

`ogf((1-x+3x^2+4x^4+8x^5+3x^6+x^7+x^8)/(1-3x^3-5x^6-x^9))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108391

/-- `ogf((1-x+3x^2+4x^4+8x^5+3x^6+x^7+x^8)/(1-3x^3-5x^6-x^9))` -/
def P11012521163416688504.Spec : Prop :=
  ∀ n, P11012521163416688504.a n = A108391 n

theorem P11012521163416688504.correct : P11012521163416688504.Spec := by
  intro n
  simp only [A108391]

end A108391

/-!
# A108392: Fifth "domino" sequence.

The programs for A108392, there is no canonical definition to state claims against.
-/

/-! ## A108392.P8697889886261455091

`A004525(A108379(n)+A108376(n))`
-/

namespace A108392.P8697889886261455091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A108379 n + A108376 n).toNat

end

end A108392.P8697889886261455091

/-! ## A108392.P9040824224251329680

`xor(A025457(A007947(n+1)), A108376(n))`
-/

namespace A108392.P9040824224251329680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A025457 (A007947 (n + 1)).toNat) (A108376 n)

end

end A108392.P9040824224251329680

/-! ## A108392.P10013112184395168080

`A108379(n)-val(A108409(n+1), A108377(n+2))`
-/

namespace A108392.P10013112184395168080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108379 n - (SequenceMachineLib.valuation (A108409 (n + 1)).toNat (A108377 (n + 2)).toNat : ℤ)

end

end A108392.P10013112184395168080

/-! ## A108392.P16963830448964106358

`A108379(n)-val(A108409(n+1), A108378(n+2))`
-/

namespace A108392.P16963830448964106358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108379 n - (SequenceMachineLib.valuation (A108409 (n + 1)).toNat (A108378 (n + 2)).toNat : ℤ)

end

end A108392.P16963830448964106358

/-! ## A108392.P10703645440616854651

`A108379(n)-A016389(A275422(n))`
-/

namespace A108392.P10703645440616854651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108379 n - A016389 (A275422 n).toNat

end

end A108392.P10703645440616854651

/-!
# A108394: Least k for which f(k) = (1 + f(0)^n + f(1)^n + ... + f(k-1)^n)/k, f(0) = 1, is nonintegral.

The programs for A108394, there is no canonical definition to state claims against.
-/

/-! ## A108394.P3079708858319043158

`A097398(∑[1+n])`
-/

namespace A108394.P3079708858319043158
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097398 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108394.P3079708858319043158

/-!
# A108395: Number of pluperfect Latin squares of order n.

The programs for A108395, there is no canonical definition to state claims against.
-/

/-! ## A108395.P5562621080741073807

`∏[record[A340364(n!)]]`
-/

namespace A108395.P5562621080741073807
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340364 (Nat.factorial n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A108395.P5562621080741073807

/-!
# A108396: Triangle read by rows: T(n,k) = n*(1+n^k)/2, 0<=k<=n.

The programs for A108396, the canonical program `A108396.P6068225799510155756` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108396 has offset 0).

The definition of A108396 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108396.P6068225799510155756

`row(n)*(1+row(n)^col(n))/2`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108396

/-- `row(n)*(1+row(n)^col(n))/2` -/
def P6068225799510155756.Spec : Prop :=
  ∀ n, P6068225799510155756.a n = (A108396 n : ℚ)

end A108396

/-!
# A108397: Sums of rows of the triangle in A108396.

The programs for A108397, there is no canonical definition to state claims against.
-/

/-! ## A108397.P7428065387361677482

`(A031973(n)+1+n)*n/2`
-/

namespace A108397.P7428065387361677482
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A031973 n + 1 + (n : ℤ) : ℚ) * ((n : ℚ) / 2)

end

end A108397.P7428065387361677482

/-! ## A108397.P9709366875815041219

`n*(A031972(n)+2+n)/2`
-/

namespace A108397.P9709366875815041219
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((A031972 n + 2 + (n : ℤ) : ℚ) / 2)

end

end A108397.P9709366875815041219

/-!
# A108398: a(n) = n*(1 + n^n)/2.

The programs for A108398, the canonical program `A108398.P692404949944391170` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108398 has offset 0).

The definition of A108398 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108398.P692404949944391170

`n*(1+n^n)/2`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108398

/-- `n*(1+n^n)/2` -/
def P692404949944391170.Spec : Prop :=
  ∀ n, P692404949944391170.a n = (A108398 n : ℚ)

end A108398

/-! ## A108398.P16480306487250980677

`A108396(C(n+1, 2)+n)`
-/

namespace A108398.P16480306487250980677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108396 (Nat.choose (n + 1) 2 + n)

end

end A108398.P16480306487250980677

namespace A108398

/-- `A108396(C(n+1, 2)+n)` -/
def P16480306487250980677.Spec : Prop :=
  ∀ n, P16480306487250980677.a n = A108398 n

end A108398

/-! ## A108398.P17283294406851890012

`floor(lcm(1+n^n, n)/2)`
-/

namespace A108398.P17283294406851890012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lcm (1 + n ^ n) n : ℚ) / 2⌋

end

end A108398.P17283294406851890012

namespace A108398

/-- `floor(lcm(1+n^n, n)/2)` -/
def P17283294406851890012.Spec : Prop :=
  ∀ n, P17283294406851890012.a n = A108398 n

end A108398

/-! ## A108398.P16556032242113465017

`floor((and(-1, n^(n+1))+n)/2)`
-/

namespace A108398.P16556032242113465017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.land (-1) (n ^ (n + 1) : ℤ) + (n : ℤ) : ℚ) / 2⌋

end

end A108398.P16556032242113465017

namespace A108398

/-- `floor((and(-1, n^(n+1))+n)/2)` -/
def P16556032242113465017.Spec : Prop :=
  ∀ n, P16556032242113465017.a n = A108398 n

end A108398

/-! ## A108398.P4608418163394413839

`A108396(∑[n]+n)`
-/

namespace A108398.P4608418163394413839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108396 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A108398.P4608418163394413839

namespace A108398

/-- `A108396(∑[n]+n)` -/
def P4608418163394413839.Spec : Prop :=
  ∀ n, P4608418163394413839.a n = A108398 n

end A108398

/-! ## A108398.P8537398096910071876

`A345360(n)/2+n`
-/

namespace A108398.P8537398096910071876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345360 n : ℚ) / 2 + (n : ℚ)

end

end A108398.P8537398096910071876

namespace A108398

/-- `A345360(n)/2+n` -/
def P8537398096910071876.Spec : Prop :=
  ∀ n, P8537398096910071876.a n = (A108398 n : ℚ)

end A108398

/-! ## A108398.P14851756469321662552

`n/2*A014566(n)`
-/

namespace A108398.P14851756469321662552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A014566 n : ℚ)

end

end A108398.P14851756469321662552

namespace A108398

/-- `n/2*A014566(n)` -/
def P14851756469321662552.Spec : Prop :=
  ∀ n, P14851756469321662552.a n = (A108398 n : ℚ)

end A108398

/-! ## A108398.P2813170948126131006

`(A000312(n)+1)*n/2`
-/

namespace A108398.P2813170948126131006
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000312 n + 1 : ℚ) * ((n : ℚ) / 2)

end

end A108398.P2813170948126131006

namespace A108398

/-- `(A000312(n)+1)*n/2` -/
def P2813170948126131006.Spec : Prop :=
  ∀ n, P2813170948126131006.a n = (A108398 n : ℚ)

end A108398

/-! ## A108398.P8268660274061627749

`∑[(Δ[A065440(n)]+1)/2]`
-/

namespace A108398.P8268660274061627749
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065440 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n + 1 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108398.P8268660274061627749

namespace A108398

/-- `∑[(Δ[A065440(n)]+1)/2]` -/
def P8268660274061627749.Spec : Prop :=
  ∀ n, P8268660274061627749.a n = (A108398 n : ℚ)

end A108398

