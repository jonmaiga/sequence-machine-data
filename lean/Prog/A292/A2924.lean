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
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A292400: p-INVERT of (1,2,2,2,2,2,2,...) (A040000), where p(S) = (1 - S)^2.

The programs for A292400, the canonical program `A292400.P8799163975020748265` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292400 has offset 0).

The definition of A292400 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292400.P12321342974424146289

`ogf((2-x-4x^2-x^3)/(1-4x+2x^2+4x^3+x^4))`
-/

namespace A292400.P12321342974424146289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1, -4, -1] [1, -4, 2, 4, 1] n

end

end A292400.P12321342974424146289

namespace A292400

/-- `ogf((2-x-4x^2-x^3)/(1-4x+2x^2+4x^3+x^4))` -/
def P12321342974424146289.Spec : Prop :=
  ∀ n, P12321342974424146289.a n = A292400 n

/-- Found by the tactic `generating_function`. -/
theorem P12321342974424146289.correct : P12321342974424146289.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A292400, Nat.add_sub_cancel, A292400.P12321342974424146289.a, A292400.P8799163975020748265.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A292400

/-! ## A292400.P14294910389540087600

`A000129(n+2)+2*A006645(n+1)`
-/

namespace A292400.P14294910389540087600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 2) + 2 * A006645 (n + 1)

end

end A292400.P14294910389540087600

namespace A292400

/-- `A000129(n+2)+2*A006645(n+1)` -/
def P14294910389540087600.Spec : Prop :=
  ∀ n, P14294910389540087600.a n = A292400 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14294910389540087600.correct : P14294910389540087600.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292400] [A292400.P14294910389540087600.a, A292400.P8799163975020748265.a] [A000129, A000129.P3563729298025900801.a, A006645, A006645.P12085636568037957934.a]

end A292400

/-! ## A292400.P8799163975020748265

`4*a(n-1)-2*a(n-2)-4*a(n-3)-a(n-4)` with `a(0)=2, a(1)=7, a(2)=20, a(3)=57`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292400

/-- `4*a(n-1)-2*a(n-2)-4*a(n-3)-a(n-4)` -/
def P8799163975020748265.Spec : Prop :=
  ∀ n, P8799163975020748265.a n = A292400 n

theorem P8799163975020748265.correct : P8799163975020748265.Spec := by
  intro n
  simp only [A292400]

end A292400

/-! ## A292400.P9489145854370444293

`A119915(n+1)+A078057(n)`
-/

namespace A292400.P9489145854370444293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119915 (n + 1) + A078057 n

end

end A292400.P9489145854370444293

namespace A292400

/-- `A119915(n+1)+A078057(n)` -/
def P9489145854370444293.Spec : Prop :=
  ∀ n, P9489145854370444293.a n = A292400 n

end A292400

/-! ## A292400.P8179286475648770165

`A000129(n)+2*A054447(n)`
-/

namespace A292400.P8179286475648770165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n + 2 * A054447 n

end

end A292400.P8179286475648770165

namespace A292400

/-- `A000129(n)+2*A054447(n)` -/
def P8179286475648770165.Spec : Prop :=
  ∀ n, P8179286475648770165.a n = A292400 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8179286475648770165.correct : P8179286475648770165.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292400] [A292400.P8179286475648770165.a, A292400.P8799163975020748265.a] [A000129, A000129.P3563729298025900801.a, A054447, A054447.P3864546750210140072.a]

end A292400

/-! ## A292400.P5798254045493889788

`A119915(n+1)+A001333(n+1)`
-/

namespace A292400.P5798254045493889788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119915 (n + 1) + A001333 (n + 1)

end

end A292400.P5798254045493889788

namespace A292400

/-- `A119915(n+1)+A001333(n+1)` -/
def P5798254045493889788.Spec : Prop :=
  ∀ n, P5798254045493889788.a n = A292400 n

end A292400

/-! ## A292400.P14532059434885391582

`A119915(n+1)+A082766(2*(n+1))`
-/

namespace A292400.P14532059434885391582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119915 (n + 1) + A082766 (2 * (n + 1))

end

end A292400.P14532059434885391582

namespace A292400

/-- `A119915(n+1)+A082766(2*(n+1))` -/
def P14532059434885391582.Spec : Prop :=
  ∀ n, P14532059434885391582.a n = A292400 n

end A292400

/-! ## A292400.P18376181932224702753

`A152113(2*(n+1))+A119915(n+1)`
-/

namespace A292400.P18376181932224702753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152113 (2 * (n + 1)) + A119915 (n + 1)

end

end A292400.P18376181932224702753

namespace A292400

/-- `A152113(2*(n+1))+A119915(n+1)` -/
def P18376181932224702753.Spec : Prop :=
  ∀ n, P18376181932224702753.a n = A292400 n

end A292400

/-! ## A292400.P1168486027473980012

`∑{#}[n+1, A001333(#)*A001333(n-#+1)]`
-/

namespace A292400.P1168486027473980012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A001333 k * A001333 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A292400.P1168486027473980012

namespace A292400

/-- `∑{#}[n+1, A001333(#)*A001333(n-#+1)]` -/
def P1168486027473980012.Spec : Prop :=
  ∀ n, P1168486027473980012.a n = A292400 n

end A292400

/-! ## A292400.P9546756168620412987

`A006645(n+1)+A292327(n)+A000129(n)`
-/

namespace A292400.P9546756168620412987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006645 (n + 1) + (A292327 n + A000129 n)

end

end A292400.P9546756168620412987

namespace A292400

/-- `A006645(n+1)+A292327(n)+A000129(n)` -/
def P9546756168620412987.Spec : Prop :=
  ∀ n, P9546756168620412987.a n = A292400 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9546756168620412987.correct : P9546756168620412987.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292400] [A292400.P9546756168620412987.a, A292400.P8799163975020748265.a] [A000129, A000129.P3563729298025900801.a, A006645, A006645.P12085636568037957934.a, A292327, A292327.P5968189415831423181.a]

end A292400

/-! ## A292400.P3071818264000804971

`A000129(n+1)+A119915(n+1)+A000129(n)`
-/

namespace A292400.P3071818264000804971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) + (A119915 (n + 1) + A000129 n)

end

end A292400.P3071818264000804971

namespace A292400

/-- `A000129(n+1)+A119915(n+1)+A000129(n)` -/
def P3071818264000804971.Spec : Prop :=
  ∀ n, P3071818264000804971.a n = A292400 n

end A292400

/-! ## A292400.P9625488610986365305

`Δ[ogf((1-x)/(1-4x+2x^2+4x^3+x^4))]`
-/

namespace A292400.P9625488610986365305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -4, 2, 4, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A292400.P9625488610986365305

namespace A292400

/-- `Δ[ogf((1-x)/(1-4x+2x^2+4x^3+x^4))]` -/
def P9625488610986365305.Spec : Prop :=
  ∀ n, P9625488610986365305.a n = A292400 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9625488610986365305.correct : P9625488610986365305.Spec := by
  sequence_tactic Tactics.keepers_merged [A292400] [A292400.P9625488610986365305.f1, A292400.P9625488610986365305.a, A292400.P8799163975020748265.a] []

end A292400

/-! ## A292400.P3324673646726045726

`Δ[A026937(n)]`
-/

namespace A292400.P3324673646726045726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026937 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A292400.P3324673646726045726

namespace A292400

/-- `Δ[A026937(n)]` -/
def P3324673646726045726.Spec : Prop :=
  ∀ n, P3324673646726045726.a n = A292400 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3324673646726045726.correct : P3324673646726045726.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292400] [A292400.P3324673646726045726.f1, A292400.P3324673646726045726.a, A292400.P8799163975020748265.a] [A026937, A026937.P16958316754417448956.a]

end A292400

/-! ## A292400.P2770331908171797476

`Δ[Δ[A006645(n+1)]]`
-/

namespace A292400.P2770331908171797476
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006645 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A292400.P2770331908171797476

namespace A292400

/-- `Δ[Δ[A006645(n+1)]]` -/
def P2770331908171797476.Spec : Prop :=
  ∀ n, P2770331908171797476.a n = A292400 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2770331908171797476.correct : P2770331908171797476.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292400] [A292400.P2770331908171797476.f2, A292400.P2770331908171797476.f1, A292400.P2770331908171797476.a, A292400.P8799163975020748265.a] [A006645, A006645.P12085636568037957934.a]

end A292400

/-! ## A292400.P4647153978674008358

`Δ[(n+2)/2*∑[A001333(n)]]`
-/

namespace A292400.P4647153978674008358
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / 2 * ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A292400.P4647153978674008358

namespace A292400

/-- `Δ[(n+2)/2*∑[A001333(n)]]` -/
def P4647153978674008358.Spec : Prop :=
  ∀ n, P4647153978674008358.a n = (A292400 n : ℚ)

end A292400

/-! ## A292400.P7462840287585003888

`Δ[(n+2)/2*A000129(n+1)]`
-/

namespace A292400.P7462840287585003888
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / 2 * (A000129 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A292400.P7462840287585003888

namespace A292400

/-- `Δ[(n+2)/2*A000129(n+1)]` -/
def P7462840287585003888.Spec : Prop :=
  ∀ n, P7462840287585003888.a n = (A292400 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7462840287585003888.correct : P7462840287585003888.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292400] [A292400.P7462840287585003888.f1, A292400.P7462840287585003888.a, A292400.P8799163975020748265.a] [A000129, A000129.P3563729298025900801.a]

end A292400

/-! ## A292400.P1159073050132591337

`A026937(n+1)-A026937(n)`
-/

namespace A292400.P1159073050132591337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026937 (n + 1) - A026937 n

end

end A292400.P1159073050132591337

namespace A292400

/-- `A026937(n+1)-A026937(n)` -/
def P1159073050132591337.Spec : Prop :=
  ∀ n, P1159073050132591337.a n = A292400 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1159073050132591337.correct : P1159073050132591337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292400] [A292400.P1159073050132591337.a, A292400.P8799163975020748265.a] [A026937, A026937.P16958316754417448956.a]

end A292400

/-! ## A292400.P12816542449524766199

`A002203(n+1)+A054459(n)-A088210(n)`
-/

namespace A292400.P12816542449524766199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 (n + 1) + (A054459 n - A088210 n)

end

end A292400.P12816542449524766199

namespace A292400

/-- `A002203(n+1)+A054459(n)-A088210(n)` -/
def P12816542449524766199.Spec : Prop :=
  ∀ n, P12816542449524766199.a n = A292400 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12816542449524766199.correct : P12816542449524766199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292400] [A292400.P12816542449524766199.a, A292400.P8799163975020748265.a] [A002203, A002203.P17775519618444720850.a, A054459, A054459.P14953385742709259650.a, A088210, A088210.P18408197993255256953.a, A000129, A000129.P3563729298025900801.a, A006645, A006645.P12085636568037957934.a]

end A292400

/-! ## A292400.P13998186407979472732

`A001333(n+1)+A364553(n+1)-A364553(n)`
-/

namespace A292400.P13998186407979472732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 1) + (A364553 (n + 1) - A364553 n)

end

end A292400.P13998186407979472732

namespace A292400

/-- `A001333(n+1)+A364553(n+1)-A364553(n)` -/
def P13998186407979472732.Spec : Prop :=
  ∀ n, P13998186407979472732.a n = A292400 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13998186407979472732.correct : P13998186407979472732.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292400] [A292400.P13998186407979472732.a, A292400.P8799163975020748265.a] [A001333, A001333.P7655660048620087713.a, A364553, A364553.P11336014436204490130.a]

end A292400

/-! ## A292400.P18193363509721130510

`A210636(A000217(n+1))+A119915(n+1)`
-/

namespace A292400.P18193363509721130510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210636 (A000217 (n + 1)).toNat + A119915 (n + 1)

end

end A292400.P18193363509721130510

namespace A292400

/-- `A210636(A000217(n+1))+A119915(n+1)` -/
def P18193363509721130510.Spec : Prop :=
  ∀ n, P18193363509721130510.a n = A292400 n

end A292400

/-!
# A292401: p-INVERT of (1,0,2,0,2,0,2,0,2,0,...), where p(S) = (1 - S)^2.

The programs for A292401, the canonical program `A292401.P6172847511973519015` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292401 has offset 0).

The definition of A292401 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292401.P5681952327790370708

`ogf((2-x-2x^3-2x^4-x^5)/(1-2x-x^2+3x^4+2x^5+x^6))`
-/

namespace A292401.P5681952327790370708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1, 0, -2, -2, -1] [1, -2, -1, 0, 3, 2, 1] n

end

end A292401.P5681952327790370708

namespace A292401

/-- `ogf((2-x-2x^3-2x^4-x^5)/(1-2x-x^2+3x^4+2x^5+x^6))` -/
def P5681952327790370708.Spec : Prop :=
  ∀ n, P5681952327790370708.a n = A292401 n

end A292401

/-! ## A292401.P6172847511973519015

`A001590(n+2)+2*A073778(n+4)-2*A073778(n+3)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292401

/-- `A001590(n+2)+2*A073778(n+4)-2*A073778(n+3)` -/
def P6172847511973519015.Spec : Prop :=
  ∀ n, P6172847511973519015.a n = A292401 n

theorem P6172847511973519015.correct : P6172847511973519015.Spec := by
  intro n
  simp only [A292401]

end A292401

/-! ## A292401.P2307991313745954416

`∑{#}[n+1, A000213(#)*A000213(n-#+1)]`
-/

namespace A292401.P2307991313745954416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000213 k * A000213 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A292401.P2307991313745954416

namespace A292401

/-- `∑{#}[n+1, A000213(#)*A000213(n-#+1)]` -/
def P2307991313745954416.Spec : Prop :=
  ∀ n, P2307991313745954416.a n = A292401 n

end A292401

/-! ## A292401.P3102714978926388974

`A286636(A347761(n))+n`
-/

namespace A292401.P3102714978926388974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286636 (A347761 n).toNat + (n : ℤ)

end

end A292401.P3102714978926388974

namespace A292401

/-- `A286636(A347761(n))+n` -/
def P3102714978926388974.Spec : Prop :=
  ∀ n, P3102714978926388974.a n = A292401 n

end A292401

/-!
# A292402: p-INVERT of (1,0,0,1,0,0,0,0,0,0,...), where p(S) = 1 - S^2.

The programs for A292402, the canonical program `A292402.P15744072548866392012` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292402 has offset 0).

The definition of A292402 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292402.P15744072548866392012

`a(n-2)+2*a(n-5)+a(n-8)` with `a(0)=0, a(1)=1, a(2)=0, a(3)=1, a(4)=2, a(5)=1, a(6)=4, a(7)=2`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292402

/-- `a(n-2)+2*a(n-5)+a(n-8)` -/
def P15744072548866392012.Spec : Prop :=
  ∀ n, (P15744072548866392012.a n : ℤ) = A292402 n

theorem P15744072548866392012.correct : P15744072548866392012.Spec := by
  intro n
  simp only [A292402]

end A292402

/-! ## A292402.P8484908494509419426

`ogf((x+2x^4+x^7)/(1-x^2-2x^5-x^8))`
-/

namespace A292402.P8484908494509419426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 0, 2, 0, 0, 1] [1, 0, -1, 0, 0, -2, 0, 0, -1] n

end

end A292402.P8484908494509419426

namespace A292402

/-- `ogf((x+2x^4+x^7)/(1-x^2-2x^5-x^8))` -/
def P8484908494509419426.Spec : Prop :=
  ∀ n, P8484908494509419426.a n = A292402 n

/-- Found by the tactic `generating_function`. -/
theorem P8484908494509419426.correct : P8484908494509419426.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A292402, Nat.add_sub_cancel, A292402.P8484908494509419426.a, A292402.P15744072548866392012.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A292402

/-!
# A292403: p-INVERT of (1,0,0,0,0,1,0,0,0,0,0,0,...), where p(S) = 1 - S^2.

The programs for A292403, the canonical program `A292403.P5615125861146778086` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292403 has offset 0).

The definition of A292403 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292403.P5615125861146778086

`ogf((x+2x^6+x^11)/(1-x^2-2x^7-x^12))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292403

/-- `ogf((x+2x^6+x^11)/(1-x^2-2x^7-x^12))` -/
def P5615125861146778086.Spec : Prop :=
  ∀ n, P5615125861146778086.a n = A292403 n

theorem P5615125861146778086.correct : P5615125861146778086.Spec := by
  intro n
  simp only [A292403]

end A292403

/-! ## A292403.P7675167634818109605

`A001687(n)*A191254(A005010(n))`
-/

namespace A292403.P7675167634818109605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001687 n * A191254 (A005010 n).toNat

end

end A292403.P7675167634818109605

namespace A292403

/-- `A001687(n)*A191254(A005010(n))` -/
def P7675167634818109605.Spec : Prop :=
  ∀ n, P7675167634818109605.a n = A292403 n

end A292403

/-! ## A292403.P46292382327152154

`A000034(A280412(n))*A001687(n)`
-/

namespace A292403.P46292382327152154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A280412 n).toNat * A001687 n

end

end A292403.P46292382327152154

namespace A292403

/-- `A000034(A280412(n))*A001687(n)` -/
def P46292382327152154.Spec : Prop :=
  ∀ n, P46292382327152154.a n = A292403 n

end A292403

/-! ## A292403.P8001419624871448380

`A000034(A282366(n))*A001687(n)`
-/

namespace A292403.P8001419624871448380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A282366 n).toNat * A001687 n

end

end A292403.P8001419624871448380

namespace A292403

/-- `A000034(A282366(n))*A001687(n)` -/
def P8001419624871448380.Spec : Prop :=
  ∀ n, P8001419624871448380.a n = A292403 n

end A292403

/-!
# A292404: p-INVERT of (1,0,0,1,0,0,0,0,0,0,...), where p(S) = 1 - S^4.

The programs for A292404, there is no canonical definition to state claims against.
-/

/-! ## A292404.P14235471387123395657

`and(A004525(A212054(n)), A222260(n))`
-/

namespace A292404.P14235471387123395657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004525 (A212054 n).toNat) (A222260 n)

end

end A292404.P14235471387123395657

/-!
# A292405: Number of 3-regular maps with 2n vertices on the torus, up to orientation-preserving and orientation-reversing isomorphisms.

The programs for A292405, there is no canonical definition to state claims against.
-/

/-! ## A292405.P14399555132862205632

`A022413(n)*A065033(A148115(2*n))`
-/

namespace A292405.P14399555132862205632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022413 n * A065033 (A148115 (2 * n)).toNat

end

end A292405.P14399555132862205632

/-!
# A292406: Expansion of Product_{k>=1} ((1 + k^k*x^k)/(1 - k^k*x^k)).

The programs for A292406, there is no canonical definition to state claims against.
-/

/-! ## A292406.P12443196937690138313

`A321389(n)+A138471(A322451(n))`
-/

namespace A292406.P12443196937690138313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321389 n + A138471 (A322451 n).toNat

end

end A292406.P12443196937690138313

/-! ## A292406.P7565663312519065461

`A321389(A062942(n+1))`
-/

namespace A292406.P7565663312519065461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321389 (A062942 (n + 1)).toNat

end

end A292406.P7565663312519065461

/-!
# A292407: Expansion of Product_{k>=1} ((1 - k^k*x^k)/(1 + k^k*x^k)).

The programs for A292407, there is no canonical definition to state claims against.
-/

/-! ## A292407.P17212615684229812665

`A311852(∑[floor(10^n/5)])-and(-2, 10^n)`
-/

namespace A292407.P17212615684229812665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(10 ^ n : ℚ) / 5⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311852 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - Int.land (-2) (10 ^ n : ℤ)

end

end A292407.P17212615684229812665

/-!
# A292410: Difference between (2n+1)^2 and highest power of 2 less than or equal to (2n+1)^2.

The programs for A292410, the canonical program `A292410.P3803211021438617920` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292410 has offset 0).

The definition of A292410 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292410.P11362755597073439544

`(2*n+1)²-2^A000523((2*n+1)²)`
-/

namespace A292410.P11362755597073439544
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) ^ 2 : ℚ) - (2 : ℚ) ^ (A000523 ((2 * n + 1) ^ 2) : ℤ)

end

end A292410.P11362755597073439544

namespace A292410

/-- `(2*n+1)²-2^A000523((2*n+1)²)` -/
def P11362755597073439544.Spec : Prop :=
  ∀ n, P11362755597073439544.a n = (A292410 n : ℚ)

end A292410

/-! ## A292410.P3803211021438617920

`A053645(A016754(n))`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292410

/-- `A053645(A016754(n))` -/
def P3803211021438617920.Spec : Prop :=
  ∀ n, P3803211021438617920.a n = A292410 n

theorem P3803211021438617920.correct : P3803211021438617920.Spec := by
  intro n
  simp only [A292410]

end A292410

/-! ## A292410.P4162623259911229448

`A006257(∑[4*n])`
-/

namespace A292410.P4162623259911229448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A292410.P4162623259911229448

namespace A292410

/-- `A006257(∑[4*n])` -/
def P4162623259911229448.Spec : Prop :=
  ∀ n, P4162623259911229448.a n = A292410 n

end A292410

/-! ## A292410.P3817199899502506793

`A006257(A001844(n))-A040000(n)`
-/

namespace A292410.P3817199899502506793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 (A001844 n).toNat - A040000 n

end

end A292410.P3817199899502506793

namespace A292410

/-- `A006257(A001844(n))-A040000(n)` -/
def P3817199899502506793.Spec : Prop :=
  ∀ n, P3817199899502506793.a n = A292410 n

end A292410

/-! ## A292410.P8931437922183085205

`A006257(A001844(n))-A040001(2*n)`
-/

namespace A292410.P8931437922183085205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 (A001844 n).toNat - A040001 (2 * n)

end

end A292410.P8931437922183085205

namespace A292410

/-- `A006257(A001844(n))-A040001(2*n)` -/
def P8931437922183085205.Spec : Prop :=
  ∀ n, P8931437922183085205.a n = A292410 n

end A292410

/-! ## A292410.P16285588609207128663

`A006257(A001844(n))-A020639(A000118(n))`
-/

namespace A292410.P16285588609207128663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 (A001844 n).toNat - A020639 (A000118 n).toNat

end

end A292410.P16285588609207128663

namespace A292410

/-- `A006257(A001844(n))-A020639(A000118(n))` -/
def P16285588609207128663.Spec : Prop :=
  ∀ n, P16285588609207128663.a n = A292410 n

end A292410

/-! ## A292410.P16536001813410100641

`floor(A006257((2*n+1)²)/2)`
-/

namespace A292410.P16536001813410100641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006257 ((2 * n + 1) ^ 2) : ℚ) / 2⌋

end

end A292410.P16536001813410100641

namespace A292410

/-- `floor(A006257((2*n+1)²)/2)` -/
def P16536001813410100641.Spec : Prop :=
  ∀ n, P16536001813410100641.a n = A292410 n

end A292410

/-! ## A292410.P15630040764621242484

`ceil(A006257(n*4*(n+1))/2)`
-/

namespace A292410.P15630040764621242484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A006257 (n * (4 * (n + 1))) : ℚ) / 2⌉

end

end A292410.P15630040764621242484

namespace A292410

/-- `ceil(A006257(n*4*(n+1))/2)` -/
def P15630040764621242484.Spec : Prop :=
  ∀ n, P15630040764621242484.a n = A292410 n

end A292410

/-! ## A292410.P3973207027281516963

`A004273(A006257(n²+n))`
-/

namespace A292410.P3973207027281516963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A006257 (n ^ 2 + n)).toNat

end

end A292410.P3973207027281516963

namespace A292410

/-- `A004273(A006257(n²+n))` -/
def P3973207027281516963.Spec : Prop :=
  ∀ n, P3973207027281516963.a n = A292410 n

end A292410

/-! ## A292410.P3325916879296680332

`A053645(Δ[n²]²)`
-/

namespace A292410.P3325916879296680332
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053645 (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2).toNat

end

end A292410.P3325916879296680332

namespace A292410

/-- `A053645(Δ[n²]²)` -/
def P3325916879296680332.Spec : Prop :=
  ∀ n, P3325916879296680332.a n = A292410 n

/-- Found by the tactic `unfold_references`. -/
theorem P3325916879296680332.correct : P3325916879296680332.Spec := by
  intro n
  simp only [A292410, Nat.add_sub_cancel, A292410.P3325916879296680332.f1, A292410.P3325916879296680332.a, A292410.P3803211021438617920.a, A016754, A016754.P2987865549988322084.a, A053645, A053645.P13234994043849603743.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A292410

/-!
# A292411: a(n) = ((prime(n) - 1)/2)^2 modulo prime(n).

The programs for A292411, there is no canonical definition to state claims against.
-/

/-! ## A292411.P8259621197224627554

`floor(p?[2*n+1]/2)²%p?[2*n+1]`
-/

namespace A292411.P8259621197224627554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 2⌋ ^ 2) (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ)

end

end A292411.P8259621197224627554

/-! ## A292411.P7111348151794878095

`ceil(p?[2*n+1]/2)²%p?[2*n+1]`
-/

namespace A292411.P7111348151794878095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (⌈(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 2⌉ ^ 2) (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ)

end

end A292411.P7111348151794878095

/-! ## A292411.P2750767602565331455

`round(p?[2*n+1]/2)²%p?[2*n+1]`
-/

namespace A292411.P2750767602565331455
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 2) ^ 2) (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ)

end

end A292411.P2750767602565331455

/-! ## A292411.P13006116099729121227

`((p?[2*n+1]+1)/2)²%p?[2*n+1]`
-/

namespace A292411.P13006116099729121227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 1 : ℚ) / 2) ^ 2)) (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ)

end

end A292411.P13006116099729121227

/-! ## A292411.P16857347865257271066

`A226782(p?[2*n+1])`
-/

namespace A292411.P16857347865257271066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226782 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A292411.P16857347865257271066

/-! ## A292411.P7142994257070824357

`A294389(p?[2*n+1])`
-/

namespace A292411.P7142994257070824357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294389 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A292411.P7142994257070824357

/-! ## A292411.P13316436929649084839

`A373750(p?[2*n+1])`
-/

namespace A292411.P13316436929649084839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373750 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A292411.P13316436929649084839

/-! ## A292411.P10744878155671459488

`A001859(p?[2*n+1])%p?[2*n+1]`
-/

namespace A292411.P10744878155671459488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001859 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))) (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ)

end

end A292411.P10744878155671459488

/-! ## A292411.P3075523519630701559

`A005997(p?[2*n+1])%p?[2*n+1]`
-/

namespace A292411.P3075523519630701559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005997 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))) (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ)

end

end A292411.P3075523519630701559

/-! ## A292411.P15505439479287398284

`A008794(p?[2*n+1])%p?[2*n+1]`
-/

namespace A292411.P15505439479287398284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008794 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))) (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ)

end

end A292411.P15505439479287398284

/-!
# A292412: Numbers of the form Fibonacci(2*k-1) or Lucas(2*k-1); i.e., union of sequences A001519 and A002878.

The programs for A292412, the canonical program `A292412.P8150376219784713576` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292412 has offset 1).

The definition of A292412 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292412.P8310131412511387351

`ogf((1+x-x^2+x^3)/(1-3x^2+x^4))`
-/

namespace A292412.P8310131412511387351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, 1] [1, 0, -3, 0, 1] n

end

end A292412.P8310131412511387351

namespace A292412

/-- `ogf((1+x-x^2+x^3)/(1-3x^2+x^4))` -/
def P8310131412511387351.Spec : Prop :=
  ∀ n, P8310131412511387351.a n = A292412 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8310131412511387351.correct : P8310131412511387351.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A292412, Nat.add_sub_cancel, A292412.P8310131412511387351.a, A292412.P8150376219784713576.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A292412

/-! ## A292412.P8150376219784713576

`3*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292412

/-- `3*a(n-2)-a(n-4)` -/
def P8150376219784713576.Spec : Prop :=
  ∀ n, P8150376219784713576.a n = A292412 (n + 1)

theorem P8150376219784713576.correct : P8150376219784713576.Spec := by
  intro n
  simp only [A292412, Nat.add_sub_cancel]

end A292412

/-! ## A292412.P3849299767587581659

`2-A112469(n)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A292412.P3849299767587581659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 - A112469 n + (a (n - 1) + a (n - 2))

end

end A292412.P3849299767587581659

namespace A292412

/-- `2-A112469(n)+a(n-1)+a(n-2)` -/
def P3849299767587581659.Spec : Prop :=
  ∀ n, P3849299767587581659.a n = A292412 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3849299767587581659.correct : P3849299767587581659.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292412] [A292412.P3849299767587581659.a, A292412.P8150376219784713576.a] [A112469, A112469.P390399600049466155.a]

end A292412

/-! ## A292412.P9639079894167161666

`2-∑[A119282(n)+1]+a(n-1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A292412.P9639079894167161666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119282 n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j + (a (n - 1) + a (n - 2))

end

end A292412.P9639079894167161666

namespace A292412

/-- `2-∑[A119282(n)+1]+a(n-1)+a(n-2)` -/
def P9639079894167161666.Spec : Prop :=
  ∀ n, P9639079894167161666.a n = A292412 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9639079894167161666.correct : P9639079894167161666.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292412] [A292412.P9639079894167161666.f1, A292412.P9639079894167161666.a, A292412.P8150376219784713576.a] [A119282, A119282.P657726413145377931.a]

end A292412

/-! ## A292412.P9492269681975637782

`A115339(A053438(n))`
-/

namespace A292412.P9492269681975637782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115339 (A053438 n).toNat

end

end A292412.P9492269681975637782

namespace A292412

/-- `A115339(A053438(n))` -/
def P9492269681975637782.Spec : Prop :=
  ∀ n, P9492269681975637782.a n = A292412 (n + 1)

end A292412

/-! ## A292412.P1891265009463805134

`A302126(A042964(n+1))`
-/

namespace A292412.P1891265009463805134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302126 (A042964 (n + 1)).toNat

end

end A292412.P1891265009463805134

namespace A292412

/-- `A302126(A042964(n+1))` -/
def P1891265009463805134.Spec : Prop :=
  ∀ n, P1891265009463805134.a n = A292412 (n + 1)

end A292412

/-! ## A292412.P3080229353323413260

`A212804(n)+A094966(n)`
-/

namespace A292412.P3080229353323413260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + A094966 n

end

end A292412.P3080229353323413260

namespace A292412

/-- `A212804(n)+A094966(n)` -/
def P3080229353323413260.Spec : Prop :=
  ∀ n, P3080229353323413260.a n = A292412 (n + 1)

end A292412

/-! ## A292412.P15479269504593732987

`A094966(n)+Δ[A000045(n)]`
-/

namespace A292412.P15479269504593732987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094966 n + (f1 (n + 1) - f1 n)

end

end A292412.P15479269504593732987

namespace A292412

/-- `A094966(n)+Δ[A000045(n)]` -/
def P15479269504593732987.Spec : Prop :=
  ∀ n, P15479269504593732987.a n = A292412 (n + 1)

end A292412

/-! ## A292412.P9754839690706027161

`A094966(n)+Δ[A001611(n)]`
-/

namespace A292412.P9754839690706027161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094966 n + (f1 (n + 1) - f1 n)

end

end A292412.P9754839690706027161

namespace A292412

/-- `A094966(n)+Δ[A001611(n)]` -/
def P9754839690706027161.Spec : Prop :=
  ∀ n, P9754839690706027161.a n = A292412 (n + 1)

end A292412

/-! ## A292412.P6584145712936668302

`A133586(n+1)-A000045(n)`
-/

namespace A292412.P6584145712936668302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133586 (n + 1) - A000045 n

end

end A292412.P6584145712936668302

namespace A292412

/-- `A133586(n+1)-A000045(n)` -/
def P6584145712936668302.Spec : Prop :=
  ∀ n, P6584145712936668302.a n = A292412 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6584145712936668302.correct : P6584145712936668302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292412] [A292412.P6584145712936668302.a, A292412.P8150376219784713576.a] [A000045, A000045.P11838749114346432762.a, A133586, A133586.P4276307540648654568.a]

end A292412

/-! ## A292412.P8732399635513570171

`A152163(n+2)+A133586(n+1)`
-/

namespace A292412.P8732399635513570171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 (n + 2) + A133586 (n + 1)

end

end A292412.P8732399635513570171

namespace A292412

/-- `A152163(n+2)+A133586(n+1)` -/
def P8732399635513570171.Spec : Prop :=
  ∀ n, P8732399635513570171.a n = A292412 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8732399635513570171.correct : P8732399635513570171.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292412] [A292412.P8732399635513570171.a, A292412.P8150376219784713576.a] [A133586, A133586.P4276307540648654568.a, A152163, A152163.P15912959983015136417.a]

end A292412

/-! ## A292412.P12184814054912105004

`A000045(n+1)+A000045((n-1)*and(1, n))`
-/

namespace A292412.P12184814054912105004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + A000045 (((n : ℤ) - 1) * (Nat.land 1 n : ℤ)).toNat

end

end A292412.P12184814054912105004

namespace A292412

/-- `A000045(n+1)+A000045((n-1)*and(1, n))` -/
def P12184814054912105004.Spec : Prop :=
  ∀ n, P12184814054912105004.a n = A292412 (n + 1)

end A292412

/-! ## A292412.P5669780103310918434

`A000032(n)+A000045(n)-A094967(n)`
-/

namespace A292412.P5669780103310918434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n + (A000045 n - A094967 n)

end

end A292412.P5669780103310918434

namespace A292412

/-- `A000032(n)+A000045(n)-A094967(n)` -/
def P5669780103310918434.Spec : Prop :=
  ∀ n, P5669780103310918434.a n = A292412 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5669780103310918434.correct : P5669780103310918434.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292412] [A292412.P5669780103310918434.a, A292412.P8150376219784713576.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A094967, A094967.P3814088623983688805.a]

end A292412

/-! ## A292412.P11916744775318177991

`A000045(n)+Δ[A000045(n)]*A000034(n)`
-/

namespace A292412.P11916744775318177991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (f1 (n + 1) - f1 n) * A000034 n

end

end A292412.P11916744775318177991

namespace A292412

/-- `A000045(n)+Δ[A000045(n)]*A000034(n)` -/
def P11916744775318177991.Spec : Prop :=
  ∀ n, P11916744775318177991.a n = A292412 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11916744775318177991.correct : P11916744775318177991.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292412] [A292412.P11916744775318177991.f1, A292412.P11916744775318177991.a, A292412.P8150376219784713576.a] [A000034, A000034.P10773112074177680709.a, A000045, A000045.P11838749114346432762.a]

end A292412

/-! ## A292412.P12060099670195332417

`A094966(n)+A000045(n+1)-A000045(n)`
-/

namespace A292412.P12060099670195332417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094966 n + A000045 (n + 1) - A000045 n

end

end A292412.P12060099670195332417

namespace A292412

/-- `A094966(n)+A000045(n+1)-A000045(n)` -/
def P12060099670195332417.Spec : Prop :=
  ∀ n, P12060099670195332417.a n = A292412 (n + 1)

end A292412

/-! ## A292412.P14383103834969232405

`A108362(n+1)+A108362(n)-A000045(n)`
-/

namespace A292412.P14383103834969232405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108362 (n + 1) + A108362 n - A000045 n

end

end A292412.P14383103834969232405

namespace A292412

/-- `A108362(n+1)+A108362(n)-A000045(n)` -/
def P14383103834969232405.Spec : Prop :=
  ∀ n, P14383103834969232405.a n = A292412 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14383103834969232405.correct : P14383103834969232405.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292412] [A292412.P14383103834969232405.a, A292412.P8150376219784713576.a] [A000045, A000045.P11838749114346432762.a, A108362, A108362.P1052182436485309533.a]

end A292412

/-! ## A292412.P16360784543007950141

`A108362(n+1)+A108362(n)-A212804(n+1)`
-/

namespace A292412.P16360784543007950141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108362 (n + 1) + A108362 n - A212804 (n + 1)

end

end A292412.P16360784543007950141

namespace A292412

/-- `A108362(n+1)+A108362(n)-A212804(n+1)` -/
def P16360784543007950141.Spec : Prop :=
  ∀ n, P16360784543007950141.a n = A292412 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16360784543007950141.correct : P16360784543007950141.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292412] [A292412.P16360784543007950141.a, A292412.P8150376219784713576.a] [A108362, A108362.P1052182436485309533.a, A212804, A212804.P11720252403142705008.a]

end A292412

/-! ## A292412.P2820021159420183116

`A109794(n+1)-2*A000045(n)`
-/

namespace A292412.P2820021159420183116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109794 (n + 1) - 2 * A000045 n

end

end A292412.P2820021159420183116

namespace A292412

/-- `A109794(n+1)-2*A000045(n)` -/
def P2820021159420183116.Spec : Prop :=
  ∀ n, P2820021159420183116.a n = A292412 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2820021159420183116.correct : P2820021159420183116.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292412] [A292412.P2820021159420183116.a, A292412.P8150376219784713576.a] [A000045, A000045.P11838749114346432762.a, A109794, A109794.P17973997916341309881.a]

end A292412

/-! ## A292412.P17654098883501435559

`A000032(n+2)-A178766(n+2)`
-/

namespace A292412.P17654098883501435559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 2) - A178766 (n + 2)

end

end A292412.P17654098883501435559

namespace A292412

/-- `A000032(n+2)-A178766(n+2)` -/
def P17654098883501435559.Spec : Prop :=
  ∀ n, P17654098883501435559.a n = A292412 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17654098883501435559.correct : P17654098883501435559.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292412] [A292412.P17654098883501435559.a, A292412.P8150376219784713576.a] [A000032, A000032.P8352177345629330861.a, A178766, A178766.P12235846047891267113.a]

end A292412

/-!
# A292413: a(n) is the smallest k such that sigma(sigma(k)) = sigma(sigma(k) - k) + n*k, or 0 if no such k exists.

The programs for A292413, there is no canonical definition to state claims against.
-/

/-! ## A292413.P8991377023015758948

`A270794(A131180(n))-A131197(2*n+1)`
-/

namespace A292413.P8991377023015758948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270794 (A131180 n).toNat - A131197 (2 * n + 1)

end

end A292413.P8991377023015758948

/-!
# A292414: a(n) = [x^n] Product_{k>=1} (1 + 2^n*x^k).

The programs for A292414, there is no canonical definition to state claims against.
-/

/-! ## A292414.P12439281778633520700

`A286957(C(1+2^n+n, 2)+n)`
-/

namespace A292414.P12439281778633520700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286957 (Nat.choose (1 + (2 ^ n + n)) 2 + n)

end

end A292414.P12439281778633520700

/-! ## A292414.P16107497668595050341

`and(6^n, A057944(round(2/3*5^n)))`
-/

namespace A292414.P16107497668595050341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (6 ^ n : ℤ) (A057944 (SequenceMachineLib.roundAway ((2 : ℚ) / 3 * (5 ^ n : ℚ))).toNat)

end

end A292414.P16107497668595050341

/-!
# A292415: a(n) = [x^n] Product_{k>=1} (1 / (1 - 2^n*x^k)).

The programs for A292415, there is no canonical definition to state claims against.
-/

/-! ## A292415.P6797389155626226192

`A246935(eq[A025581(n), A059268(n)])`
-/

namespace A292415.P6797389155626226192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246935 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A292415.P6797389155626226192

/-!
# A292417: a(n) = [x^n] Product_{k>=1} 1/(1 - n^2*x^k).

The programs for A292417, there is no canonical definition to state claims against.
-/

/-! ## A292417.P8552259395843990469

`A246935(floor(Δ[n^5/10])+n)`
-/

namespace A292417.P8552259395843990469
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 5 : ℚ) / 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246935 (⌊f1 (n + 1) - f1 n⌋ + (n : ℤ)).toNat

end

end A292417.P8552259395843990469

/-!
# A292419: a(n) = [x^n] Product_{k>=1} (1 + n*x^k) / (1 - n*x^k).

The programs for A292419, there is no canonical definition to state claims against.
-/

/-! ## A292419.P9498125820404400235

`A346454(n)/n^n`
-/

namespace A292419.P9498125820404400235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A346454 n : ℚ) / (n ^ n : ℚ)

end

end A292419.P9498125820404400235

/-! ## A292419.P16008963343743285383

`A000009(n)/A292305(n)*A346454(n)`
-/

namespace A292419.P16008963343743285383
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000009 n : ℚ) / (A292305 n : ℚ) * (A346454 n : ℚ)

end

end A292419.P16008963343743285383

/-! ## A292419.P16092702490380836135

`A291698(n)/A344094(n)*A346454(n)`
-/

namespace A292419.P16092702490380836135
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A291698 n : ℚ) / (A344094 n : ℚ) * (A346454 n : ℚ)

end

end A292419.P16092702490380836135

/-!
# A292421: Square array T(n,k) = number of tiles crossed by the line segment (0,0) -- (n,k) in a running bond pattern tiling with square tiles, read by antidiagonals.

The programs for A292421, there is no canonical definition to state claims against.
-/

/-! ## A292421.P7017035828024026132

`A342859(n)+A000034(A326701(3*n+5))`
-/

namespace A292421.P7017035828024026132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342859 n + A000034 (A326701 (3 * n + 5)).toNat

end

end A292421.P7017035828024026132

/-! ## A292421.P9446091198180630905

`A138033(A259934(A054076(n+1)))`
-/

namespace A292421.P9446091198180630905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138033 (A259934 (A054076 (n + 1)).toNat).toNat

end

end A292421.P9446091198180630905

/-! ## A292421.P13338674578394916141

`A132173(p?[A235041(A341944(n+1))])`
-/

namespace A292421.P13338674578394916141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235041 (A341944 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132173 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A292421.P13338674578394916141

/-! ## A292421.P17805941177398122980

`A090822(A000079(n))+A032358(n+2)`
-/

namespace A292421.P17805941177398122980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090822 (A000079 n).toNat + A032358 (n + 2)

end

end A292421.P17805941177398122980

/-! ## A292421.P17040746248782884301

`A276134(C(A374639(n+1), 3))`
-/

namespace A292421.P17040746248782884301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276134 (Nat.choose (A374639 (n + 1)).toNat 3)

end

end A292421.P17040746248782884301

/-!
# A292422: Numbers of the form x = 2^k*p*q, p,q odd primes, such that sigma(x)/phi(x) = 4.

The programs for A292422, there is no canonical definition to state claims against.
-/

/-! ## A292422.P13342427077385120069

`filter[A068390(n+1), A340370(#)]`
-/

namespace A292422.P13342427077385120069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068390 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340370 (f1 j).toNat = 1) n)

end

end A292422.P13342427077385120069

/-! ## A292422.P8264448385447955955

`filter[A068390(n+1), A353674(#)]`
-/

namespace A292422.P8264448385447955955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068390 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353674 (f1 j).toNat = 1) n)

end

end A292422.P8264448385447955955

/-!
# A292423: a(n) = 82*a(n-1) + a(n-2), where a(0) = 0, a(1) = 1.

The programs for A292423, the canonical program `A292423.P982223656591851223` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292423 has offset 0).

The definition of A292423 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `82*a(n-1)+a(n-2)` (program `A292423.P982223656591851223`, by `A292423.P982223656591851223.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A292423.P11171624059501216993

`ogf(x/(1-82x-x^2))`
-/

namespace A292423.P11171624059501216993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -82, -1] n

end

end A292423.P11171624059501216993

namespace A292423

/-- `ogf(x/(1-82x-x^2))` -/
def P11171624059501216993.Spec : Prop :=
  ∀ n, P11171624059501216993.a n = A292423 n

/-- Found by the tactic `generating_function`. -/
theorem P11171624059501216993.correct : P11171624059501216993.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A292423, Nat.add_sub_cancel, A292423.P11171624059501216993.a, A292423.P982223656591851223.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A292423

/-! ## A292423.P982223656591851223

`82*a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292423

/-- `82*a(n-1)+a(n-2)` -/
def P982223656591851223.Spec : Prop :=
  ∀ n, (P982223656591851223.a n : ℤ) = A292423 n

theorem P982223656591851223.correct : P982223656591851223.Spec := by
  intro n
  simp only [A292423]

end A292423

/-! ## A292423.P1833906063683507763

`A000129(5*n)/29`
-/

namespace A292423.P1833906063683507763
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000129 (5 * n) : ℚ) / 29

end

end A292423.P1833906063683507763

namespace A292423

/-- `A000129(5*n)/29` -/
def P1833906063683507763.Spec : Prop :=
  ∀ n, P1833906063683507763.a n = (A292423 n : ℚ)

end A292423

/-! ## A292423.P1499371527011381849

`83*a(n-1)-(a(n-1)-a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A292423.P1499371527011381849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  83 * a (n - 1) - (a (n - 1) - a (n - 2))

end

end A292423.P1499371527011381849

namespace A292423

/-- `83*a(n-1)-(a(n-1)-a(n-2))` -/
def P1499371527011381849.Spec : Prop :=
  ∀ n, P1499371527011381849.a n = A292423 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1499371527011381849.correct : P1499371527011381849.Spec := by
  sequence_tactic Tactics.keepers_merged [A292423] [A292423.P1499371527011381849.a, A292423.P982223656591851223.a] []

end A292423

/-! ## A292423.P1029255925923880203

`A002965(10*n)/29`
-/

namespace A292423.P1029255925923880203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002965 (10 * n) : ℚ) / 29

end

end A292423.P1029255925923880203

namespace A292423

/-- `A002965(10*n)/29` -/
def P1029255925923880203.Spec : Prop :=
  ∀ n, P1029255925923880203.a n = (A292423 n : ℚ)

end A292423

/-!
# A292424: a(n) = [x^n] Product_{k=1..n} 1/((1 - x)^k * (1 - x^k)).

The programs for A292424, there is no canonical definition to state claims against.
-/

/-! ## A292424.P11583590897913600236

`A253829(∑[(∑[n+1]+1)*n])`
-/

namespace A292424.P11583590897913600236
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j + 1) * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253829 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A292424.P11583590897913600236

/-! ## A292424.P15280233409866508389

`A292508(A000217(A000217(n+1))+n)`
-/

namespace A292424.P15280233409866508389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292508 (A000217 (A000217 (n + 1)).toNat + (n : ℤ)).toNat

end

end A292424.P15280233409866508389

/-! ## A292424.P4216526043841600216

`A256193(A337130(n+1)+A027480(n))`
-/

namespace A292424.P4216526043841600216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256193 (A337130 (n + 1) + A027480 n).toNat

end

end A292424.P4216526043841600216

/-!
# A292425: The smallest positive number of the form 3^n-2^a-2^b.

The programs for A292425, there is no canonical definition to state claims against.
-/

/-! ## A292425.P5969482250148621038

`A053645(A056577(n+1))`
-/

namespace A292425.P5969482250148621038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053645 (A056577 (n + 1)).toNat

end

end A292425.P5969482250148621038

/-! ## A292425.P2083010617805111539

`A266539(A056577(n+1)+1)`
-/

namespace A292425.P2083010617805111539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266539 (A056577 (n + 1) + 1).toNat

end

end A292425.P2083010617805111539

/-!
# A292426: Largest number k < primorial(n) such that omega(k) = n-1.

The programs for A292426, there is no canonical definition to state claims against.
-/

/-! ## A292426.P13547163200332587506

`A116998(∑[A393006(n)])`
-/

namespace A292426.P13547163200332587506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393006 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116998 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A292426.P13547163200332587506

/-!
# A292430: Record numbers of unordered triples {a, b, c} of distinct positive integers from 1 to n such that a*b = c*n.

The programs for A292430, there is no canonical definition to state claims against.
-/

/-! ## A292430.P3181448836656990239

`A278648(A292431(n+1))`
-/

namespace A292430.P3181448836656990239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278648 (A292431 (n + 1)).toNat

end

end A292430.P3181448836656990239

/-! ## A292430.P17888879550302691751

`record[A278648(n)]`
-/

namespace A292430.P17888879550302691751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278648 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292430.P17888879550302691751

/-! ## A292430.P17192707532307699792

`record[A180772(n+1)-A057918(n+1)]`
-/

namespace A292430.P17192707532307699792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180772 (n + 1) - A057918 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292430.P17192707532307699792

/-! ## A292430.P17718986974395494478

`record[A268631(n+1)-A180772(n+1)]`
-/

namespace A292430.P17718986974395494478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268631 (n + 1) - A180772 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292430.P17718986974395494478

/-! ## A292430.P15967845724208605697

`record[A180772(n+1)+1-A000188(n+1)]`
-/

namespace A292430.P15967845724208605697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180772 (n + 1) + (1 - A000188 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292430.P15967845724208605697

/-! ## A292430.P11949098441023948401

`record[A180772(n+1)+A024000(A000188(n+1))]`
-/

namespace A292430.P11949098441023948401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180772 (n + 1) + A024000 (A000188 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292430.P11949098441023948401

/-!
# A292431: Numbers n with record numbers of unordered triples {a, b, c} of distinct positive integers from 1 to n such that a*b = c*n.

The programs for A292431, there is no canonical definition to state claims against.
-/

/-! ## A292431.P13299490576818008436

`eq[n%2, A128033((lcm(5, n)-n)/4)]`
-/

namespace A292431.P13299490576818008436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128033 (SequenceMachineLib.roundAway (((Nat.lcm 5 n : ℤ) - (n : ℤ) : ℚ) / 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A292431.P13299490576818008436

/-! ## A292431.P9338780559477300430

`lt[n, A373676(A364360(n))]`
-/

namespace A292431.P9338780559477300430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373676 (A364360 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A292431.P9338780559477300430

/-! ## A292431.P10105209188367333005

`eq[A000035(n), A255680((2*n)²)]`
-/

namespace A292431.P10105209188367333005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255680 ((2 * n) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A292431.P10105209188367333005

/-! ## A292431.P3932871733536334840

`A024995(n+2)%A099335(n+1)`
-/

namespace A292431.P3932871733536334840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A024995 (n + 2)) (A099335 (n + 1))

end

end A292431.P3932871733536334840

/-! ## A292431.P6762828578365674591

`∪[3*n, 5*n]*A037234(A020639(3*n+5))`
-/

namespace A292431.P6762828578365674591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = x) n : ℤ) * A037234 (A020639 (3 * n + 5)).toNat

end

end A292431.P6762828578365674591

/-!
# A292432: Number of normal multisets that cannot be expressed as the multiset-union of a set of sets.

The programs for A292432, there is no canonical definition to state claims against.
-/

/-! ## A292432.P6223607544393893074

`2^n-A382214(n+1)`
-/

namespace A292432.P6223607544393893074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A382214 (n + 1)

end

end A292432.P6223607544393893074

/-! ## A292432.P12000737164346917405

`A135664(A116847(n+1))`
-/

namespace A292432.P12000737164346917405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135664 (A116847 (n + 1)).toNat

end

end A292432.P12000737164346917405

/-! ## A292432.P9386065976932004588

`A191291(A100067(n+1))`
-/

namespace A292432.P9386065976932004588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191291 (A100067 (n + 1)).toNat

end

end A292432.P9386065976932004588

/-! ## A292432.P13424503926646686747

`A259361(A026288(n+2))`
-/

namespace A292432.P13424503926646686747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A026288 (n + 2)).toNat

end

end A292432.P13424503926646686747

/-! ## A292432.P10466293238531437950

`A109401(A018152(n))`
-/

namespace A292432.P10466293238531437950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109401 (A018152 n).toNat

end

end A292432.P10466293238531437950

/-!
# A292433: a(0) = 0, a(1) = 1; a(n) = prime(a(n-1))*a(n-1) + a(n-2).

The programs for A292433, there is no canonical definition to state claims against.
-/

/-! ## A292433.P13588866112873260146

`A000040(a(n-1))*a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A292433.P13588866112873260146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A000040 (a (n - 1)).toNat * a (n - 1) + a (n - 2)

end

end A292433.P13588866112873260146

/-! ## A292433.P4355187280253067313

`a(n-2)+lcm(a(n-1), A000040(floor(a(n-1))))` with `a(0)=0, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A292433.P4355187280253067313
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + Int.lcm (a (n - 1) : ℤ) (A000040 (a (n - 1)))

end

end A292433.P4355187280253067313

/-!
# A292436: Array T read by antidiagonals: T(m,n) is the number of lattice walks of minimal length from (0,0) to (m,n) using steps in directions from {(1,0), (0,1), (2,1), (1,2)}.

The programs for A292436, there is no canonical definition to state claims against.
-/

/-! ## A292436.P7315177267799986483

`A334590(A161126(n+1)+1)`
-/

namespace A292436.P7315177267799986483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334590 (A161126 (n + 1) + 1).toNat

end

end A292436.P7315177267799986483

/-! ## A292436.P15328989741017071563

`gcd(A038702(A226832(n+1)), A250468(n+1))`
-/

namespace A292436.P15328989741017071563
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A038702 (A226832 (n + 1)).toNat) (A250468 (n + 1))

end

end A292436.P15328989741017071563

/-! ## A292436.P13861391524376519268

`A194070(A059922(n))`
-/

namespace A292436.P13861391524376519268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194070 (A059922 n).toNat

end

end A292436.P13861391524376519268

/-! ## A292436.P9605750906706944884

`A286520(4*A102716(n))`
-/

namespace A292436.P9605750906706944884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286520 (4 * A102716 n).toNat

end

end A292436.P9605750906706944884

/-! ## A292436.P18014040052322800485

`A000961(A047072(n)^A077042(n))`
-/

namespace A292436.P18014040052322800485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (SequenceMachineLib.roundAway ((A047072 n : ℚ) ^ (A077042 n : ℤ))).toNat

end

end A292436.P18014040052322800485

/-!
# A292437: a(n) is the number of lattice walks from (0,0) to (3*n,3*n) that use steps in directions {(3,0), (2,1), (1,2), (0,3)} and stay weakly below the line y=x.

The programs for A292437, there is no canonical definition to state claims against.
-/

/-! ## A292437.P18292394592809814225

`A095394((n+2)^n)`
-/

namespace A292437.P18292394592809814225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095394 ((n + 2) ^ n)

end

end A292437.P18292394592809814225

/-!
# A292438: Characteristic function of non-isolated nonprimes.

The programs for A292438, the canonical program `A292438.P17229733694417147214` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292438 has offset 0).

The definition of A292438 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292438.P13474862141942456502

`char[A164276(1+n)]`
-/

namespace A292438.P13474862141942456502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164276 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A292438.P13474862141942456502

namespace A292438

/-- `char[A164276(1+n)]` -/
def P13474862141942456502.Spec : Prop :=
  ∀ n, (P13474862141942456502.a n : ℤ) = A292438 n

end A292438

/-! ## A292438.P17150711768795382537

`char[comp[A174219(n+1)]]`
-/

namespace A292438.P17150711768795382537
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174219 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A292438.P17150711768795382537

namespace A292438

/-- `char[comp[A174219(n+1)]]` -/
def P17150711768795382537.Spec : Prop :=
  ∀ n, (P17150711768795382537.a n : ℤ) = A292438 n

end A292438

/-! ## A292438.P14103588635556078913

`A323162(1+n-a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A292438.P14103588635556078913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A323162 ((1 + n : ℤ) - a (n - 1)).toNat

end

end A292438.P14103588635556078913

namespace A292438

/-- `A323162(1+n-a(n-1))` -/
def P14103588635556078913.Spec : Prop :=
  ∀ n, P14103588635556078913.a n = A292438 n

end A292438

/-! ## A292438.P17229733694417147214

`C(a(n-1), C(n, A000010(A007918(n))))` with `a(0)=1`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A292438

/-- `C(a(n-1), C(n, A000010(A007918(n))))` -/
def P17229733694417147214.Spec : Prop :=
  ∀ n, (P17229733694417147214.a n : ℤ) = A292438 n

theorem P17229733694417147214.correct : P17229733694417147214.Spec := by
  intro n
  simp only [A292438]

end A292438

/-! ## A292438.P13139477664941099352

`A005171(gcd(n+1, a(n-1)))-A010051(n)` with `a(0)=1`
-/

namespace A292438.P13139477664941099352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A005171 (Int.gcd (n + 1 : ℤ) (a (n - 1))) - A010051 n

end

end A292438.P13139477664941099352

namespace A292438

/-- `A005171(gcd(n+1, a(n-1)))-A010051(n)` -/
def P13139477664941099352.Spec : Prop :=
  ∀ n, P13139477664941099352.a n = A292438 n

end A292438

/-! ## A292438.P9587440645296892996

`A019544(C(a(n-1), C(n+1, A007918(n)))+1)` with `a(0)=1`
-/

namespace A292438.P9587440645296892996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019544 (Nat.choose (a (n - 1)).toNat (Nat.choose (n + 1) (A007918 n).toNat) + 1)

end

end A292438.P9587440645296892996

namespace A292438

/-- `A019544(C(a(n-1), C(n+1, A007918(n)))+1)` -/
def P9587440645296892996.Spec : Prop :=
  ∀ n, P9587440645296892996.a n = A292438 n

end A292438

/-! ## A292438.P5356745060054658501

`A261444(C(A261444(a(n-1)), A007920(n)))` with `a(0)=1`
-/

namespace A292438.P5356745060054658501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A261444 (Nat.choose (A261444 (a (n - 1)).toNat).toNat (A007920 n).toNat)

end

end A292438.P5356745060054658501

namespace A292438

/-- `A261444(C(A261444(a(n-1)), A007920(n)))` -/
def P5356745060054658501.Spec : Prop :=
  ∀ n, P5356745060054658501.a n = A292438 n

end A292438

/-! ## A292438.P3750718671306941284

`A267537(A103509(n+1)+A005171(n+1))*A267537(n)`
-/

namespace A292438.P3750718671306941284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267537 (A103509 (n + 1) + A005171 (n + 1)).toNat * A267537 n

end

end A292438.P3750718671306941284

namespace A292438

/-- `A267537(A103509(n+1)+A005171(n+1))*A267537(n)` -/
def P3750718671306941284.Spec : Prop :=
  ∀ n, P3750718671306941284.a n = A292438 n

end A292438

/-! ## A292438.P12424355824892781602

`C(A007918(A007918(n)-2), A007918(n+1))`
-/

namespace A292438.P12424355824892781602
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A007918 (A007918 n - 2).toNat).toNat (A007918 (n + 1)).toNat

end

end A292438.P12424355824892781602

namespace A292438

/-- `C(A007918(A007918(n)-2), A007918(n+1))` -/
def P12424355824892781602.Spec : Prop :=
  ∀ n, (P12424355824892781602.a n : ℤ) = A292438 n

end A292438

/-! ## A292438.P6155196248161962914

`A057427(A325142(n)²-A325142(n))`
-/

namespace A292438.P6155196248161962914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A325142 n ^ 2 - A325142 n).toNat

end

end A292438.P6155196248161962914

namespace A292438

/-- `A057427(A325142(n)²-A325142(n))` -/
def P6155196248161962914.Spec : Prop :=
  ∀ n, P6155196248161962914.a n = A292438 n

end A292438

/-! ## A292438.P5722591718568607602

`char[A141468(n+1)]-floor(∑{p}[(n+1)*(n-1), #/(2*n)])`
-/

namespace A292438.P5722591718568607602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((n : ℤ) - 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - ⌊∑ p ∈ Nat.primeFactors (f2 n).natAbs, (p : ℚ) / (2 * n : ℚ)⌋

end

end A292438.P5722591718568607602

namespace A292438

/-- `char[A141468(n+1)]-floor(∑{p}[(n+1)*(n-1), #/(2*n)])` -/
def P5722591718568607602.Spec : Prop :=
  ∀ n, P5722591718568607602.a n = A292438 n

end A292438

/-! ## A292438.P7013067535400761986

`1-a(A329273(n))` with `a(0)=1, a(1)=1`
-/

namespace A292438.P7013067535400761986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  1 - a (A329273 n).toNat

end

end A292438.P7013067535400761986

namespace A292438

/-- `1-a(A329273(n))` -/
def P7013067535400761986.Spec : Prop :=
  ∀ n, P7013067535400761986.a n = A292438 n

end A292438

/-!
# A292440: Expansion of (1 - x + sqrt(1 - 2*x - 3*x^2))/2 in powers of x.

The programs for A292440, the canonical program `A292440.P2854485539403430927` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292440 has offset 0).

The definition of A292440 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 219 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292440.P10398201678148608659

`A168051(char[1]+n)`
-/

namespace A292440.P10398201678148608659
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168051 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A292440.P10398201678148608659

namespace A292440

/-- `A168051(char[1]+n)` -/
def P10398201678148608659.Spec : Prop :=
  ∀ n, P10398201678148608659.a n = A292440 n

end A292440

/-! ## A292440.P2558031779675042971

`A168051(n)-char[1]`
-/

namespace A292440.P2558031779675042971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168051 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A292440.P2558031779675042971

namespace A292440

/-- `A168051(n)-char[1]` -/
def P2558031779675042971.Spec : Prop :=
  ∀ n, P2558031779675042971.a n = A292440 n

end A292440

/-! ## A292440.P16510487621413964486

`floor(acot(n)-A086246(n))`
-/

namespace A292440.P16510487621413964486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ) - (A086246 n : ℝ)⌋

end

end A292440.P16510487621413964486

namespace A292440

/-- `floor(acot(n)-A086246(n))` -/
def P16510487621413964486.Spec : Prop :=
  ∀ n, P16510487621413964486.a n = A292440 n

end A292440

/-! ## A292440.P7038268159242036483

`(abs(1-n)-n)*A001006(floor(n-atan(n)))`
-/

namespace A292440.P7038268159242036483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (|1 - (n : ℤ)| - (n : ℤ)) * A001006 ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat

end

end A292440.P7038268159242036483

namespace A292440

/-- `(abs(1-n)-n)*A001006(floor(n-atan(n)))` -/
def P7038268159242036483.Spec : Prop :=
  ∀ n, P7038268159242036483.a n = A292440 n

end A292440

/-! ## A292440.P9198990171322876119

`A000007(n)-A086246(n)`
-/

namespace A292440.P9198990171322876119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n - A086246 n

end

end A292440.P9198990171322876119

namespace A292440

/-- `A000007(n)-A086246(n)` -/
def P9198990171322876119.Spec : Prop :=
  ∀ n, P9198990171322876119.a n = A292440 n

end A292440

/-! ## A292440.P2854485539403430927

`xor(A159075(n), A168051(n))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A292440

/-- `xor(A159075(n), A168051(n))` -/
def P2854485539403430927.Spec : Prop :=
  ∀ n, P2854485539403430927.a n = A292440 n

theorem P2854485539403430927.correct : P2854485539403430927.Spec := by
  intro n
  simp only [A292440]

end A292440

/-! ## A292440.P16029068377259633683

`1-(A086246(n)+A057427(n))`
-/

namespace A292440.P16029068377259633683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A086246 n + A057427 n)

end

end A292440.P16029068377259633683

namespace A292440

/-- `1-(A086246(n)+A057427(n))` -/
def P16029068377259633683.Spec : Prop :=
  ∀ n, P16029068377259633683.a n = A292440 n

end A292440

/-! ## A292440.P686708289855637317

`A019590(n+2)-A086246(n)`
-/

namespace A292440.P686708289855637317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019590 (n + 2) - A086246 n

end

end A292440.P686708289855637317

namespace A292440

/-- `A019590(n+2)-A086246(n)` -/
def P686708289855637317.Spec : Prop :=
  ∀ n, P686708289855637317.a n = A292440 n

end A292440

/-! ## A292440.P9960500286892940919

`A000038(n)/2-A086246(n)`
-/

namespace A292440.P9960500286892940919
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000038 n : ℚ) / 2 - (A086246 n : ℚ)

end

end A292440.P9960500286892940919

namespace A292440

/-- `A000038(n)/2-A086246(n)` -/
def P9960500286892940919.Spec : Prop :=
  ∀ n, P9960500286892940919.a n = (A292440 n : ℚ)

end A292440

/-! ## A292440.P9274946505311585774

`A154955(n+2)²-A086246(n)`
-/

namespace A292440.P9274946505311585774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154955 (n + 2) ^ 2 - A086246 n

end

end A292440.P9274946505311585774

namespace A292440

/-- `A154955(n+2)²-A086246(n)` -/
def P9274946505311585774.Spec : Prop :=
  ∀ n, P9274946505311585774.a n = A292440 n

end A292440

/-! ## A292440.P14745571461862475859

`or(Δ[A062584(n)]%2, A168051(n))`
-/

namespace A292440.P14745571461862475859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062584 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.tmod (f1 (n + 1) - f1 n) 2) (A168051 n)

end

end A292440.P14745571461862475859

namespace A292440

/-- `or(Δ[A062584(n)]%2, A168051(n))` -/
def P14745571461862475859.Spec : Prop :=
  ∀ n, P14745571461862475859.a n = A292440 n

end A292440

/-! ## A292440.P11133472202998122500

`A154955(2*n+1)-A086246(n)`
-/

namespace A292440.P11133472202998122500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154955 (2 * n + 1) - A086246 n

end

end A292440.P11133472202998122500

namespace A292440

/-- `A154955(2*n+1)-A086246(n)` -/
def P11133472202998122500.Spec : Prop :=
  ∀ n, P11133472202998122500.a n = A292440 n

end A292440

/-! ## A292440.P3751589954532321822

`1-(A086246(n)+char[A026214(n+1)])`
-/

namespace A292440.P3751589954532321822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026214 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A086246 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ))

end

end A292440.P3751589954532321822

namespace A292440

/-- `1-(A086246(n)+char[A026214(n+1)])` -/
def P3751589954532321822.Spec : Prop :=
  ∀ n, P3751589954532321822.a n = A292440 n

end A292440

/-! ## A292440.P8181470076476838797

`A000038(n)-A086246(A000038(n)+n)`
-/

namespace A292440.P8181470076476838797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n - A086246 (A000038 n + (n : ℤ)).toNat

end

end A292440.P8181470076476838797

namespace A292440

/-- `A000038(n)-A086246(A000038(n)+n)` -/
def P8181470076476838797.Spec : Prop :=
  ∀ n, P8181470076476838797.a n = A292440 n

end A292440

/-! ## A292440.P10818706294115950938

`char[A187080(A000045(n))]-A086246(n)-char[1]`
-/

namespace A292440.P10818706294115950938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187080 (A000045 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - A086246 n - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A292440.P10818706294115950938

namespace A292440

/-- `char[A187080(A000045(n))]-A086246(n)-char[1]` -/
def P10818706294115950938.Spec : Prop :=
  ∀ n, P10818706294115950938.a n = A292440 n

end A292440

/-! ## A292440.P5464927416916594411

`round(A167022(n)/2)`
-/

namespace A292440.P5464927416916594411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A167022 n : ℚ) / 2)

end

end A292440.P5464927416916594411

namespace A292440

/-- `round(A167022(n)/2)` -/
def P5464927416916594411.Spec : Prop :=
  ∀ n, P5464927416916594411.a n = A292440 n

end A292440

/-! ## A292440.P5991416640255109312

`A168049(n)-A007971(n)`
-/

namespace A292440.P5991416640255109312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168049 n - A007971 n

end

end A292440.P5991416640255109312

namespace A292440

/-- `A168049(n)-A007971(n)` -/
def P5991416640255109312.Spec : Prop :=
  ∀ n, P5991416640255109312.a n = A292440 n

end A292440

/-! ## A292440.P11105723086867614231

`A167022(n)+A126068(n)/2`
-/

namespace A292440.P11105723086867614231
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167022 n : ℚ) + (A126068 n : ℚ) / 2

end

end A292440.P11105723086867614231

namespace A292440

/-- `A167022(n)+A126068(n)/2` -/
def P11105723086867614231.Spec : Prop :=
  ∀ n, P11105723086867614231.a n = (A292440 n : ℚ)

end A292440

/-! ## A292440.P1855596559013260123

`A168049(n)-(A126068(n)+char[1])`
-/

namespace A292440.P1855596559013260123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168049 n - (A126068 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A292440.P1855596559013260123

namespace A292440

/-- `A168049(n)-(A126068(n)+char[1])` -/
def P1855596559013260123.Spec : Prop :=
  ∀ n, P1855596559013260123.a n = A292440 n

end A292440

/-! ## A292440.P931875474004646935

`A154955(n+1)-A126068(n)/2`
-/

namespace A292440.P931875474004646935
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A154955 (n + 1) : ℚ) - (A126068 n : ℚ) / 2

end

end A292440.P931875474004646935

namespace A292440

/-- `A154955(n+1)-A126068(n)/2` -/
def P931875474004646935.Spec : Prop :=
  ∀ n, P931875474004646935.a n = (A292440 n : ℚ)

end A292440

/-!
# A292441: Largest m such that m^2 divides A000984(n).

The programs for A292441, the canonical program `A292441.P17800705899153561225` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292441 has offset 0).

The definition of A292441 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3009 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292441.P1314196396740767995

`A056056(abs(2*n-1)+1)`
-/

namespace A292441.P1314196396740767995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056056 (|(2 * n : ℤ) - 1| + 1).toNat

end

end A292441.P1314196396740767995

namespace A292441

/-- `A056056(abs(2*n-1)+1)` -/
def P1314196396740767995.Spec : Prop :=
  ∀ n, P1314196396740767995.a n = A292441 n

end A292441

/-! ## A292441.P13075820443896914052

`sqrt(A056057(abs(1-2*n)+1))`
-/

namespace A292441.P13075820443896914052
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A056057 (|1 - (2 * n : ℤ)| + 1).toNat : ℝ)

end

end A292441.P13075820443896914052

namespace A292441

/-- `sqrt(A056057(abs(1-2*n)+1))` -/
def P13075820443896914052.Spec : Prop :=
  ∀ n, P13075820443896914052.a n = (A292441 n : ℝ)

end A292441

/-! ## A292441.P17800705899153561225

`A056043(2*gcd(n, C(2, n)))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A292441

/-- `A056043(2*gcd(n, C(2, n)))` -/
def P17800705899153561225.Spec : Prop :=
  ∀ n, P17800705899153561225.a n = A292441 n

theorem P17800705899153561225.correct : P17800705899153561225.Spec := by
  intro n
  simp only [A292441]

end A292441

/-! ## A292441.P7311490557237539224

`sqrt(A292442(n))`
-/

namespace A292441.P7311490557237539224
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A292442 n : ℝ)

end

end A292441.P7311490557237539224

namespace A292441

/-- `sqrt(A292442(n))` -/
def P7311490557237539224.Spec : Prop :=
  ∀ n, P7311490557237539224.a n = (A292441 n : ℝ)

end A292441

/-! ## A292441.P2557713978000959634

`A000188(A361077(n))`
-/

namespace A292441.P2557713978000959634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (A361077 n).toNat

end

end A292441.P2557713978000959634

namespace A292441

/-- `A000188(A361077(n))` -/
def P2557713978000959634.Spec : Prop :=
  ∀ n, P2557713978000959634.a n = A292441 n

end A292441

/-!
# A292442: a(n) = A292441(n)^2.

The programs for A292442, the canonical program `A292442.P14025010807940350477` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292442 has offset 0).

The definition of A292442 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A292441, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A292442.P14025010807940350477

`A292441(n)²`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A292442

/-- `A292441(n)²` -/
def P14025010807940350477.Spec : Prop :=
  ∀ n, P14025010807940350477.a n = A292442 n

theorem P14025010807940350477.correct : P14025010807940350477.Spec := by
  intro n
  simp only [A292442]

end A292442

/-! ## A292442.P5700279511264676765

`A056057(gcd(n, C(2, n))+n)`
-/

namespace A292442.P5700279511264676765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056057 (Nat.gcd n (Nat.choose 2 n) + n)

end

end A292442.P5700279511264676765

namespace A292442

/-- `A056057(gcd(n, C(2, n))+n)` -/
def P5700279511264676765.Spec : Prop :=
  ∀ n, P5700279511264676765.a n = A292442 n

end A292442

/-! ## A292442.P7590076451584377669

`A056043(A004277(n))²`
-/

namespace A292442.P7590076451584377669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056043 (A004277 n).toNat ^ 2

end

end A292442.P7590076451584377669

namespace A292442

/-- `A056043(A004277(n))²` -/
def P7590076451584377669.Spec : Prop :=
  ∀ n, P7590076451584377669.a n = A292442 n

end A292442

/-! ## A292442.P2300694572197263641

`A056043(A004275(n+1))²`
-/

namespace A292442.P2300694572197263641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056043 (A004275 (n + 1)).toNat ^ 2

end

end A292442.P2300694572197263641

namespace A292442

/-- `A056043(A004275(n+1))²` -/
def P2300694572197263641.Spec : Prop :=
  ∀ n, P2300694572197263641.a n = A292442 n

end A292442

/-! ## A292442.P13071128431550119395

`A056043(A092535(n+1))²`
-/

namespace A292442.P13071128431550119395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056043 (A092535 (n + 1)).toNat ^ 2

end

end A292442.P13071128431550119395

namespace A292442

/-- `A056043(A092535(n+1))²` -/
def P13071128431550119395.Spec : Prop :=
  ∀ n, P13071128431550119395.a n = A292442 n

end A292442

/-! ## A292442.P16621722265621781305

`A056043(A316571(n+1))²`
-/

namespace A292442.P16621722265621781305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056043 (A316571 (n + 1)).toNat ^ 2

end

end A292442.P16621722265621781305

namespace A292442

/-- `A056043(A316571(n+1))²` -/
def P16621722265621781305.Spec : Prop :=
  ∀ n, P16621722265621781305.a n = A292442 n

end A292442

/-! ## A292442.P48573580478042698

`A056043(A004278(n+2))²`
-/

namespace A292442.P48573580478042698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056043 (A004278 (n + 2)).toNat ^ 2

end

end A292442.P48573580478042698

namespace A292442

/-- `A056043(A004278(n+2))²` -/
def P48573580478042698.Spec : Prop :=
  ∀ n, P48573580478042698.a n = A292442 n

end A292442

/-! ## A292442.P10597532311644664314

`A056043(A058992(n+2))²`
-/

namespace A292442.P10597532311644664314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056043 (A058992 (n + 2)).toNat ^ 2

end

end A292442.P10597532311644664314

namespace A292442

/-- `A056043(A058992(n+2))²` -/
def P10597532311644664314.Spec : Prop :=
  ∀ n, P10597532311644664314.a n = A292442 n

end A292442

/-! ## A292442.P3563341838425797041

`A056043(A300576(n+2))²`
-/

namespace A292442.P3563341838425797041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056043 (A300576 (n + 2)).toNat ^ 2

end

end A292442.P3563341838425797041

namespace A292442

/-- `A056043(A300576(n+2))²` -/
def P3563341838425797041.Spec : Prop :=
  ∀ n, P3563341838425797041.a n = A292442 n

end A292442

/-! ## A292442.P5145261130009147806

`A056056(A028310(2*n))²`
-/

namespace A292442.P5145261130009147806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056056 (A028310 (2 * n)).toNat ^ 2

end

end A292442.P5145261130009147806

namespace A292442

/-- `A056056(A028310(2*n))²` -/
def P5145261130009147806.Spec : Prop :=
  ∀ n, P5145261130009147806.a n = A292442 n

end A292442

/-! ## A292442.P15803126465473082725

`A056056(A028310(n)+n)²`
-/

namespace A292442.P15803126465473082725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056056 (A028310 n + (n : ℤ)).toNat ^ 2

end

end A292442.P15803126465473082725

namespace A292442

/-- `A056056(A028310(n)+n)²` -/
def P15803126465473082725.Spec : Prop :=
  ∀ n, P15803126465473082725.a n = A292442 n

end A292442

/-! ## A292442.P6020444371388382773

`A000984(n)/A069113(n)`
-/

namespace A292442.P6020444371388382773
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000984 n : ℚ) / (A069113 n : ℚ)

end

end A292442.P6020444371388382773

namespace A292442

/-- `A000984(n)/A069113(n)` -/
def P6020444371388382773.Spec : Prop :=
  ∀ n, P6020444371388382773.a n = (A292442 n : ℚ)

end A292442

/-!
# A292443: a(n) = (5/32)*A000045(6*n)^2.

The programs for A292443, the canonical program `A292443.P16824726598112249444` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292443 has offset 0).

The definition of A292443 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292443.P16766324334114530977

`ogf((10x+10x^2)/(1-323x+323x^2-x^3))`
-/

namespace A292443.P16766324334114530977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, 10] [1, -323, 323, -1] n

end

end A292443.P16766324334114530977

namespace A292443

/-- `ogf((10x+10x^2)/(1-323x+323x^2-x^3))` -/
def P16766324334114530977.Spec : Prop :=
  ∀ n, P16766324334114530977.a n = A292443 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16766324334114530977.correct : P16766324334114530977.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A292443, Nat.add_sub_cancel, A292443.P16766324334114530977.a, A292443.P16824726598112249444.a, A298101, A298101.P1361839646486490700.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 10, 10] [1, -323, 323, -1] [1] [1, -323, 323, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, 1] [1, -323, 323, -1] [1] [1, -323, 323, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A292443

/-! ## A292443.P16824726598112249444

`10*A298101(n)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292443

/-- `10*A298101(n)` -/
def P16824726598112249444.Spec : Prop :=
  ∀ n, P16824726598112249444.a n = A292443 n

theorem P16824726598112249444.correct : P16824726598112249444.Spec := by
  intro n
  simp only [A292443]

end A292443

/-! ## A292443.P8714212139796483846

`5/32*A000045(6*n)²`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A292443.P8714212139796483846
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) / 32 * (A000045 (6 * n) ^ 2 : ℚ)

end

end A292443.P8714212139796483846

namespace A292443

/-- `5/32*A000045(6*n)²` -/
def P8714212139796483846.Spec : Prop :=
  ∀ n, P8714212139796483846.a n = (A292443 n : ℚ)

end A292443

/-! ## A292443.P12884257441553345549

`5*A000045(6*n)²/32`
-/

namespace A292443.P12884257441553345549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * A000045 (6 * n) ^ 2 : ℚ) / 32

end

end A292443.P12884257441553345549

namespace A292443

/-- `5*A000045(6*n)²/32` -/
def P12884257441553345549.Spec : Prop :=
  ∀ n, P12884257441553345549.a n = (A292443 n : ℚ)

end A292443

/-! ## A292443.P6039458138131517182

`10*A049660(n)²`
-/

namespace A292443.P6039458138131517182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A049660 n ^ 2

end

end A292443.P6039458138131517182

namespace A292443

/-- `10*A049660(n)²` -/
def P6039458138131517182.Spec : Prop :=
  ∀ n, P6039458138131517182.a n = A292443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6039458138131517182.correct : P6039458138131517182.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292443] [A292443.P6039458138131517182.a, A292443.P16824726598112249444.a] [A049660, A049660.P3237877005541122845.a, A298101, A298101.P1361839646486490700.a]

end A292443

/-!
# A292444: Number of non-isomorphic finite multisets that cannot be expressed as the multiset-union of a set of sets.

The programs for A292444, there is no canonical definition to state claims against.
-/

/-! ## A292444.P3038785199795645012

`A003056(A098788(n))%A235455(n+2)`
-/

namespace A292444.P3038785199795645012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003056 (A098788 n).toNat) (A235455 (n + 2))

end

end A292444.P3038785199795645012

/-!
# A292445: Expansion of a q-series used by Ramanujan in his Lost Notebook.

The programs for A292445, there is no canonical definition to state claims against.
-/

/-! ## A292445.P6650168728497209080

`A005843(A256209(n))-A279715(n)`
-/

namespace A292445.P6650168728497209080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A256209 n).toNat - A279715 n

end

end A292445.P6650168728497209080

/-! ## A292445.P14065111505952576057

`A005843(A256052(n)/8)-A279715(n)`
-/

namespace A292445.P14065111505952576057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (SequenceMachineLib.roundAway ((A256052 n : ℚ) / 8)).toNat - A279715 n

end

end A292445.P14065111505952576057

/-! ## A292445.P12976949788236889196

`A005843(A153140(2*n+1)/2)-A279715(n)`
-/

namespace A292445.P12976949788236889196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (SequenceMachineLib.roundAway ((A153140 (2 * n + 1) : ℚ) / 2)).toNat - A279715 n

end

end A292445.P12976949788236889196

/-!
# A292446: Numbers k such that sigma((k + 1) / 2) is a prime q.

The programs for A292446, there is no canonical definition to state claims against.
-/

/-! ## A292446.P16508439401805256974

`2*A023194(n+1)-1`
-/

namespace A292446.P16508439401805256974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023194 (n + 1) - 1

end

end A292446.P16508439401805256974

/-! ## A292446.P13440097048618919751

`2*A270413(1+n)-3`
-/

namespace A292446.P13440097048618919751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A270413 (1 + n) - 3

end

end A292446.P13440097048618919751

/-! ## A292446.P506569611838983430

`A023194(1+n)+A023194(n+1)-1`
-/

namespace A292446.P506569611838983430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023194 (1 + n) + (A023194 (n + 1) - 1)

end

end A292446.P506569611838983430

/-! ## A292446.P12527596425199126940

`A270413(n+1)-2+A071167(n+1)+A062700(n+1)`
-/

namespace A292446.P12527596425199126940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270413 (n + 1) - 2 + (A071167 (n + 1) + A062700 (n + 1))

end

end A292446.P12527596425199126940

/-! ## A292446.P7892212020871779879

`A195334(n+1)-1`
-/

namespace A292446.P7892212020871779879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195334 (n + 1) - 1

end

end A292446.P7892212020871779879

/-!
# A292447: Primes p such that sigma((p + 1) / 2) is a prime q.

The programs for A292447, there is no canonical definition to state claims against.
-/

/-! ## A292447.P10126019903366047095

`2*A249902(n+1)-1`
-/

namespace A292447.P10126019903366047095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A249902 (n + 1) - 1

end

end A292447.P10126019903366047095

/-! ## A292447.P5670661186755667442

`∩[A256917(n+1), A292446(n+1)]`
-/

namespace A292447.P5670661186755667442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292446 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292447.P5670661186755667442

/-! ## A292447.P7766285897660216764

`∩[A178490(n+1), A292446(n+1)]`
-/

namespace A292447.P7766285897660216764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178490 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292446 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292447.P7766285897660216764

/-! ## A292447.P9457209755523216450

`∩[A292446(n+1), A374482(n+1)]`
-/

namespace A292447.P9457209755523216450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292446 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374482 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292447.P9457209755523216450

/-! ## A292447.P7981712388260873838

`∩[A086983(n+1), A292446(n+1)]`
-/

namespace A292447.P7981712388260873838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086983 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292446 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292447.P7981712388260873838

/-!
# A292448: Primes q of the form sigma((p + 1) / 2) where p is a prime.

The programs for A292448, there is no canonical definition to state claims against.
-/

/-! ## A292448.P16984107554792854407

`A067792(A249902(n+1))`
-/

namespace A292448.P16984107554792854407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067792 (A249902 (n + 1)).toNat

end

end A292448.P16984107554792854407

/-! ## A292448.P11913937493476805761

`A349162(gcd(2, a(n-1))*A249902(n+1))` with `a(0)=3`
-/

namespace A292448.P11913937493476805761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A349162 ((Int.gcd 2 (a (n - 1)) : ℤ) * A249902 (n + 1)).toNat

end

end A292448.P11913937493476805761

/-! ## A292448.P11893472903449549802

`A245092(A292447(n+1))`
-/

namespace A292448.P11893472903449549802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (A292447 (n + 1)).toNat

end

end A292448.P11893472903449549802

/-!
# A292449: Numbers where 9 outnumbers any other digit.

The programs for A292449, there is no canonical definition to state claims against.
-/

/-! ## A292449.P15577639728244096939

`A075617(A292739(n+1))`
-/

namespace A292449.P15577639728244096939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075617 (A292739 (n + 1)).toNat

end

end A292449.P15577639728244096939

/-! ## A292449.P17508965401918283206

`record[A292739(A199538(n+1))]`
-/

namespace A292449.P17508965401918283206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292739 (A199538 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292449.P17508965401918283206

/-! ## A292449.P17377463658116592260

`record[A292739(A358106(n+2))]`
-/

namespace A292449.P17377463658116592260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292739 (A358106 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A292449.P17377463658116592260

/-! ## A292449.P16466089427213662647

`A233583(A292739(n+1)+1)`
-/

namespace A292449.P16466089427213662647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A292739 (n + 1) + 1).toNat

end

end A292449.P16466089427213662647

/-! ## A292449.P1235494678927932036

`A008615(6*A292739(n+1))`
-/

namespace A292449.P1235494678927932036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (6 * A292739 (n + 1)).toNat

end

end A292449.P1235494678927932036

/-!
# A292451: Numbers where 1 outnumbers any other digit.

The programs for A292451, there is no canonical definition to state claims against.
-/

/-! ## A292451.P1612161086994916225

`∩[A044959(n+1), A366207(n+1)]`
-/

namespace A292451.P1612161086994916225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292451.P1612161086994916225

/-! ## A292451.P822922483251500172

`∩[A078453(n+1), A366207(n+1)]`
-/

namespace A292451.P822922483251500172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292451.P822922483251500172

/-! ## A292451.P14942473429085966250

`∩[A276115(n+1), A366207(n+1)]`
-/

namespace A292451.P14942473429085966250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276115 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292451.P14942473429085966250

/-! ## A292451.P16676742614214994469

`∩[A353181(n+1), A366207(n+1)]`
-/

namespace A292451.P16676742614214994469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353181 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292451.P16676742614214994469

/-!
# A292452: Numbers where 2 outnumbers any other digit.

The programs for A292452, there is no canonical definition to state claims against.
-/

/-! ## A292452.P3905264257259312116

`∩[A044959(n+1), A366208(n+1)]`
-/

namespace A292452.P3905264257259312116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292452.P3905264257259312116

/-! ## A292452.P15470341836907315970

`∩[A276115(n+1), A366208(n+1)]`
-/

namespace A292452.P15470341836907315970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276115 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292452.P15470341836907315970

/-! ## A292452.P12263541128241058446

`∩[A353181(n+1), A366208(n+1)]`
-/

namespace A292452.P12263541128241058446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353181 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292452.P12263541128241058446

/-!
# A292453: Numbers where 3 outnumbers any other digit.

The programs for A292453, there is no canonical definition to state claims against.
-/

/-! ## A292453.P2003816753423565073

`∩[A007090(n), A366209(n+1)]`
-/

namespace A292453.P2003816753423565073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366209 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292453.P2003816753423565073

/-! ## A292453.P1929086473744313810

`∩[A276326(n), A366209(n+1)]`
-/

namespace A292453.P1929086473744313810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276326 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366209 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292453.P1929086473744313810

/-! ## A292453.P7483848660904820635

`∩[A044959(n+1), A366209(n+1)]`
-/

namespace A292453.P7483848660904820635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366209 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292453.P7483848660904820635

/-!
# A292454: Numbers where 4 outnumbers any other digit.

The programs for A292454, there is no canonical definition to state claims against.
-/

/-! ## A292454.P439895732334370981

`∩[A007091(n), A366210(n+1)]`
-/

namespace A292454.P439895732334370981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007091 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366210 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292454.P439895732334370981

/-! ## A292454.P4690716606554111860

`∩[A044959(n+1), A366210(n+1)]`
-/

namespace A292454.P4690716606554111860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366210 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292454.P4690716606554111860

/-! ## A292454.P9359618836052429524

`∩[A276115(n+1), A366210(n+1)]`
-/

namespace A292454.P9359618836052429524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276115 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366210 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292454.P9359618836052429524

/-!
# A292455: Numbers where 5 outnumbers any other digit.

The programs for A292455, there is no canonical definition to state claims against.
-/

/-! ## A292455.P17681112338731010571

`∩[A007092(n), A366211(n+1)]`
-/

namespace A292455.P17681112338731010571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007092 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366211 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292455.P17681112338731010571

/-! ## A292455.P12795037737380467025

`∩[A044959(n+1), A366211(n+1)]`
-/

namespace A292455.P12795037737380467025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366211 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292455.P12795037737380467025

/-! ## A292455.P7438160395320680715

`∩[A061821(n+1), A366211(n+1)]`
-/

namespace A292455.P7438160395320680715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061821 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366211 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292455.P7438160395320680715

/-! ## A292455.P9507557689273486609

`∩[A084050(n+1), A366211(n+1)]`
-/

namespace A292455.P9507557689273486609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366211 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292455.P9507557689273486609

/-!
# A292456: Numbers where 6 outnumbers any other digit.

The programs for A292456, there is no canonical definition to state claims against.
-/

/-! ## A292456.P17679446720417581091

`∩[A044959(n+1), A366212(n+1)]`
-/

namespace A292456.P17679446720417581091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366212 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292456.P17679446720417581091

/-! ## A292456.P6828813775711189709

`∩[A084050(n+1), A366212(n+1)]`
-/

namespace A292456.P6828813775711189709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366212 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292456.P6828813775711189709

/-! ## A292456.P13574877145669230420

`∩[A276115(n+1), A366212(n+1)]`
-/

namespace A292456.P13574877145669230420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276115 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366212 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292456.P13574877145669230420

/-! ## A292456.P1212968212229152343

`∩[A283609(n+1), A366212(n+1)]`
-/

namespace A292456.P1212968212229152343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283609 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366212 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292456.P1212968212229152343

/-!
# A292457: Numbers where 7 outnumbers any other digit.

The programs for A292457, there is no canonical definition to state claims against.
-/

/-! ## A292457.P6485022434080616488

`∩[A044959(n+1), A366213(n+1)]`
-/

namespace A292457.P6485022434080616488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366213 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292457.P6485022434080616488

/-! ## A292457.P3882081706268659663

`∩[A084050(n+1), A366213(n+1)]`
-/

namespace A292457.P3882081706268659663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366213 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292457.P3882081706268659663

/-! ## A292457.P228789634656732677

`∩[A276115(n+1), A366213(n+1)]`
-/

namespace A292457.P228789634656732677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276115 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366213 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292457.P228789634656732677

/-! ## A292457.P12995455009058271466

`∩[A283610(n+1), A366213(n+1)]`
-/

namespace A292457.P12995455009058271466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366213 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292457.P12995455009058271466

/-!
# A292458: Numbers where 8 outnumbers any other digit.

The programs for A292458, there is no canonical definition to state claims against.
-/

/-! ## A292458.P15816705457098912511

`∩[A044959(n+1), A366214(n+1)]`
-/

namespace A292458.P15816705457098912511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366214 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292458.P15816705457098912511

/-! ## A292458.P4971371664166893340

`∩[A084050(n+1), A366214(n+1)]`
-/

namespace A292458.P4971371664166893340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366214 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292458.P4971371664166893340

/-! ## A292458.P15373076939311180142

`∩[A276115(n+1), A366214(n+1)]`
-/

namespace A292458.P15373076939311180142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276115 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366214 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292458.P15373076939311180142

/-! ## A292458.P6705486647849148299

`∩[A353181(n+1), A366214(n+1)]`
-/

namespace A292458.P6705486647849148299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353181 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366214 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A292458.P6705486647849148299

/-!
# A292459: a(n) is the smallest number whose factorial has at least n! divisors.

The programs for A292459, there is no canonical definition to state claims against.
-/

/-! ## A292459.P6055533007728034897

`A324705(A069916(n))-A069916(n)`
-/

namespace A292459.P6055533007728034897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324705 (A069916 n).toNat - A069916 n

end

end A292459.P6055533007728034897

/-! ## A292459.P6270448129152803447

`A280814(A105343(n))%A000124(n)`
-/

namespace A292459.P6270448129152803447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A280814 (A105343 n).toNat) (A000124 n)

end

end A292459.P6270448129152803447

/-! ## A292459.P881670099237972652

`A121900(A052905(n²)-A052905(n))`
-/

namespace A292459.P881670099237972652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121900 (A052905 (n ^ 2) - A052905 n).toNat

end

end A292459.P881670099237972652

/-! ## A292459.P977456095539234232

`A281333(n)-A347069(A049810(3*n+4))`
-/

namespace A292459.P977456095539234232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281333 n - A347069 (A049810 (3 * n + 4)).toNat

end

end A292459.P977456095539234232

/-! ## A292459.P17600267099647932424

`A360924(A360955(2*n+3)-A360954(n+3))`
-/

namespace A292459.P17600267099647932424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360924 (A360955 (2 * n + 3) - A360954 (n + 3)).toNat

end

end A292459.P17600267099647932424

/-!
# A292460: Expansion of (1 - x - x^2 - sqrt((1 - x - x^2)^2 - 4*x^3))/(2*x^3) in powers of x.

The programs for A292460, the canonical program `A292460.P18157025187125229937` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292460 has offset 0).

The definition of A292460 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292460.P18157025187125229937

`A004148(n+1)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A292460

/-- `A004148(n+1)` -/
def P18157025187125229937.Spec : Prop :=
  ∀ n, P18157025187125229937.a n = A292460 n

theorem P18157025187125229937.correct : P18157025187125229937.Spec := by
  intro n
  simp only [A292460]

end A292460

/-! ## A292460.P11261784944638824908

`A203019(3+n)`
-/

namespace A292460.P11261784944638824908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203019 (3 + n)

end

end A292460.P11261784944638824908

namespace A292460

/-- `A203019(3+n)` -/
def P11261784944638824908.Spec : Prop :=
  ∀ n, P11261784944638824908.a n = A292460 n

end A292460

/-! ## A292460.P10387537252204445168

`abs(A292461(3+n))`
-/

namespace A292460.P10387537252204445168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A292461 (3 + n)|

end

end A292460.P10387537252204445168

namespace A292460

/-- `abs(A292461(3+n))` -/
def P10387537252204445168.Spec : Prop :=
  ∀ n, P10387537252204445168.a n = A292460 n

end A292460

/-! ## A292460.P14159655798915013763

`∑[∑[A097779(n+1)]]+1`
-/

namespace A292460.P14159655798915013763
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097779 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A292460.P14159655798915013763

namespace A292460

/-- `∑[∑[A097779(n+1)]]+1` -/
def P14159655798915013763.Spec : Prop :=
  ∀ n, P14159655798915013763.a n = A292460 n

end A292460

/-! ## A292460.P11347596470957318207

`A188460(n-2)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A292460.P11347596470957318207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A188460 (n - 2) + a (n - 1)

end

end A292460.P11347596470957318207

namespace A292460

/-- `A188460(n-2)+a(n-1)` -/
def P11347596470957318207.Spec : Prop :=
  ∀ n, P11347596470957318207.a n = A292460 n

end A292460

/-! ## A292460.P14838877287303676926

`ratio[A004148(n)]*A004148(n)`
-/

namespace A292460.P14838877287303676926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004148 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A004148 n : ℚ)

end

end A292460.P14838877287303676926

namespace A292460

/-- `ratio[A004148(n)]*A004148(n)` -/
def P14838877287303676926.Spec : Prop :=
  ∀ n, P14838877287303676926.a n = (A292460 n : ℚ)

end A292460

/-! ## A292460.P9975070599452690562

`A089735(n)-A097779(n+2)`
-/

namespace A292460.P9975070599452690562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089735 n - A097779 (n + 2)

end

end A292460.P9975070599452690562

namespace A292460

/-- `A089735(n)-A097779(n+2)` -/
def P9975070599452690562.Spec : Prop :=
  ∀ n, P9975070599452690562.a n = A292460 n

end A292460

/-! ## A292460.P18077393965832439108

`A350114(n+1)+A350114(n+2)`
-/

namespace A292460.P18077393965832439108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350114 (n + 1) + A350114 (n + 2)

end

end A292460.P18077393965832439108

namespace A292460

/-- `A350114(n+1)+A350114(n+2)` -/
def P18077393965832439108.Spec : Prop :=
  ∀ n, P18077393965832439108.a n = A292460 n

end A292460

/-! ## A292460.P16962122827223407236

`A093128(n)-A166297(n+1)`
-/

namespace A292460.P16962122827223407236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093128 n - A166297 (n + 1)

end

end A292460.P16962122827223407236

namespace A292460

/-- `A093128(n)-A166297(n+1)` -/
def P16962122827223407236.Spec : Prop :=
  ∀ n, P16962122827223407236.a n = A292460 n

end A292460

/-! ## A292460.P14943357582097646463

`A051291(n+1)-A110320(n+1)`
-/

namespace A292460.P14943357582097646463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051291 (n + 1) - A110320 (n + 1)

end

end A292460.P14943357582097646463

namespace A292460

/-- `A051291(n+1)-A110320(n+1)` -/
def P14943357582097646463.Spec : Prop :=
  ∀ n, P14943357582097646463.a n = A292460 n

end A292460

/-! ## A292460.P18153274919164829617

`∑{#}[n+1, C(n+1, #)*A359140(#)]`
-/

namespace A292460.P18153274919164829617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A359140 k

end

end A292460.P18153274919164829617

namespace A292460

/-- `∑{#}[n+1, C(n+1, #)*A359140(#)]` -/
def P18153274919164829617.Spec : Prop :=
  ∀ n, P18153274919164829617.a n = A292460 n

end A292460

/-! ## A292460.P11274715267193974020

`A097860(∑[A008619(n)])`
-/

namespace A292460.P11274715267193974020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097860 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A292460.P11274715267193974020

namespace A292460

/-- `A097860(∑[A008619(n)])` -/
def P11274715267193974020.Spec : Prop :=
  ∀ n, P11274715267193974020.a n = A292460 n

end A292460

/-! ## A292460.P17005126162012263241

`A273713(∑[n]+2)`
-/

namespace A292460.P17005126162012263241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273713 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A292460.P17005126162012263241

namespace A292460

/-- `A273713(∑[n]+2)` -/
def P17005126162012263241.Spec : Prop :=
  ∀ n, P17005126162012263241.a n = A292460 n

end A292460

/-! ## A292460.P14784773916996788492

`A097724(∑[n+1])`
-/

namespace A292460.P14784773916996788492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097724 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A292460.P14784773916996788492

namespace A292460

/-- `A097724(∑[n+1])` -/
def P14784773916996788492.Spec : Prop :=
  ∀ n, P14784773916996788492.a n = A292460 n

end A292460

/-! ## A292460.P5559847252563850315

`A064645(A134869(n+2))`
-/

namespace A292460.P5559847252563850315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064645 (A134869 (n + 2)).toNat

end

end A292460.P5559847252563850315

namespace A292460

/-- `A064645(A134869(n+2))` -/
def P5559847252563850315.Spec : Prop :=
  ∀ n, P5559847252563850315.a n = A292460 n

end A292460

/-! ## A292460.P11524384862074916735

`A182896(A001840(n))`
-/

namespace A292460.P11524384862074916735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182896 (A001840 n).toNat

end

end A292460.P11524384862074916735

namespace A292460

/-- `A182896(A001840(n))` -/
def P11524384862074916735.Spec : Prop :=
  ∀ n, P11524384862074916735.a n = A292460 n

end A292460

/-! ## A292460.P10297999140861915790

`A258709(∑[n+1]+1)`
-/

namespace A292460.P10297999140861915790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258709 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A292460.P10297999140861915790

namespace A292460

/-- `A258709(∑[n+1]+1)` -/
def P10297999140861915790.Spec : Prop :=
  ∀ n, P10297999140861915790.a n = A292460 n

end A292460

/-!
# A292461: Expansion of (1 - x - x^2 + sqrt((1 - x - x^2)^2 - 4*x^3))/2 in powers of x.

The programs for A292461, the canonical program `A292461.P154939436501191110` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292461 has offset 0).

The definition of A292461 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 250 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A292461.P154939436501191110

`A154955(1+n)-A203019(n)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A292461

/-- `A154955(1+n)-A203019(n)` -/
def P154939436501191110.Spec : Prop :=
  ∀ n, P154939436501191110.a n = A292461 n

theorem P154939436501191110.correct : P154939436501191110.Spec := by
  intro n
  simp only [A292461]

end A292461

/-! ## A292461.P2203775456036537227

`A015149(A019432(n))-A203019(n)`
-/

namespace A292461.P2203775456036537227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015149 (A019432 n).toNat - A203019 n

end

end A292461.P2203775456036537227

namespace A292461

/-- `A015149(A019432(n))-A203019(n)` -/
def P2203775456036537227.Spec : Prop :=
  ∀ n, P2203775456036537227.a n = A292461 n

end A292461

/-! ## A292461.P16892498971482385194

`A000007(n)-A203019(A254667(n))`
-/

namespace A292461.P16892498971482385194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n - A203019 (A254667 n).toNat

end

end A292461.P16892498971482385194

namespace A292461

/-- `A000007(n)-A203019(A254667(n))` -/
def P16892498971482385194.Spec : Prop :=
  ∀ n, P16892498971482385194.a n = A292461 n

end A292461

/-! ## A292461.P9936121469937648658

`A121373(A059845(n))-A203019(n)`
-/

namespace A292461.P9936121469937648658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121373 (A059845 n).toNat - A203019 n

end

end A292461.P9936121469937648658

namespace A292461

/-- `A121373(A059845(n))-A203019(n)` -/
def P9936121469937648658.Spec : Prop :=
  ∀ n, P9936121469937648658.a n = A292461 n

end A292461

/-! ## A292461.P1503554915266284047

`A154269(A276086(n))-A203019(n)`
-/

namespace A292461.P1503554915266284047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154269 (A276086 n).toNat - A203019 n

end

end A292461.P1503554915266284047

namespace A292461

/-- `A154269(A276086(n))-A203019(n)` -/
def P1503554915266284047.Spec : Prop :=
  ∀ n, P1503554915266284047.a n = A292461 n

end A292461

/-!
# A292462: Number of partitions of n with n sorts of part 1.

The programs for A292462, there is no canonical definition to state claims against.
-/

/-! ## A292462.P3855520356909314051

`∑{#}[n, A002865(#)*n^(n-#)]`
-/

namespace A292462.P3855520356909314051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A002865 k : ℚ) * (n : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A292462.P3855520356909314051

/-! ## A292462.P5718387441299398010

`A292741(∑[4*n])`
-/

namespace A292462.P5718387441299398010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292741 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A292462.P5718387441299398010

/-!
# A292463: Number of partitions of n with n kinds of 1.

The programs for A292463, there is no canonical definition to state claims against.
-/

/-! ## A292463.P11220918071116879346

`A292508(∑[4*n])`
-/

namespace A292463.P11220918071116879346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292508 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A292463.P11220918071116879346

/-! ## A292463.P2285432612929592880

`A051889(A175976(n))`
-/

namespace A292463.P2285432612929592880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051889 (A175976 n).toNat

end

end A292463.P2285432612929592880

/-!
# A292464: a(n) = A292136(n)^2 + A292137(n)^2.

The programs for A292464, there is no canonical definition to state claims against.
-/

/-! ## A292464.P6373221123382011026

`A292136(n)²+A292137(n)²`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A292464.P6373221123382011026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292136 n ^ 2 + A292137 n ^ 2

end

end A292464.P6373221123382011026

/-! ## A292464.P15329268821584738388

`(A278401(n)²+A278402(n)²)/2`
-/

namespace A292464.P15329268821584738388
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A278401 n ^ 2 + A278402 n ^ 2 : ℚ) / 2

end

end A292464.P15329268821584738388

/-! ## A292464.P14033909351343193378

`A292136(n)²+A292138(n)²`
-/

namespace A292464.P14033909351343193378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292136 n ^ 2 + A292138 n ^ 2

end

end A292464.P14033909351343193378

/-!
# A292465: a(n) = n*F(n)*F(n+1), where F = A000045.

The programs for A292465, the canonical program `A292465.P16935977285169941183` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292465 has offset 0).

The definition of A292465 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*A000045(n)*A000045(n+1)` (program `A292465.P16935977285169941183`, by `A292465.P16935977285169941183.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A292465.P16935977285169941183

`n*A000045(n)*A000045(n+1)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A292465

/-- `n*A000045(n)*A000045(n+1)` -/
def P16935977285169941183.Spec : Prop :=
  ∀ n, P16935977285169941183.a n = A292465 n

theorem P16935977285169941183.correct : P16935977285169941183.Spec := by
  intro n
  simp only [A292465]

end A292465

/-! ## A292465.P17999948015032541124

`ogf((x-2x^2+3x^3-6x^4+6x^5-2x^6)/(1-6x+9x^2+6x^3-20x^4+6x^5+9x^6-6x^7+x^8))`
-/

namespace A292465.P17999948015032541124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2, 3, -6, 6, -2] [1, -6, 9, 6, -20, 6, 9, -6, 1] n

end

end A292465.P17999948015032541124

namespace A292465

/-- `ogf((x-2x^2+3x^3-6x^4+6x^5-2x^6)/(1-6x+9x^2+6x^3-20x^4+6x^5+9x^6-6x^7+x^8))` -/
def P17999948015032541124.Spec : Prop :=
  ∀ n, P17999948015032541124.a n = A292465 n

end A292465

/-! ## A292465.P11960045771092532552

`n*∑[round(ϕ^n/sqrt(5))²]`
-/

namespace A292465.P11960045771092532552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ n / Real.sqrt (5 : ℝ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A292465.P11960045771092532552

namespace A292465

/-- `n*∑[round(ϕ^n/sqrt(5))²]` -/
def P11960045771092532552.Spec : Prop :=
  ∀ n, P11960045771092532552.a n = A292465 n

end A292465

/-! ## A292465.P11071053453636894416

`n*∑[A175395(n)]/2`
-/

namespace A292465.P11071053453636894416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175395 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) : ℚ) / 2

end

end A292465.P11071053453636894416

namespace A292465

/-- `n*∑[A175395(n)]/2` -/
def P11071053453636894416.Spec : Prop :=
  ∀ n, P11071053453636894416.a n = (A292465 n : ℚ)

end A292465

/-! ## A292465.P17933073815918112864

`∑{#}[n, A000045(#)²*n]`
-/

namespace A292465.P17933073815918112864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000045 k ^ 2 * (n : ℤ)

end

end A292465.P17933073815918112864

namespace A292465

/-- `∑{#}[n, A000045(#)²*n]` -/
def P17933073815918112864.Spec : Prop :=
  ∀ n, P17933073815918112864.a n = A292465 n

end A292465

/-! ## A292465.P13454348478024511362

`n*A079472(n+1)/2`
-/

namespace A292465.P13454348478024511362
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A079472 (n + 1) : ℚ) / 2

end

end A292465.P13454348478024511362

namespace A292465

/-- `n*A079472(n+1)/2` -/
def P13454348478024511362.Spec : Prop :=
  ∀ n, P13454348478024511362.a n = (A292465 n : ℚ)

end A292465

/-! ## A292465.P15412581075875883541

`abs(n*∑[A333378(2*n)])`
-/

namespace A292465.P15412581075875883541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333378 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)|

end

end A292465.P15412581075875883541

namespace A292465

/-- `abs(n*∑[A333378(2*n)])` -/
def P15412581075875883541.Spec : Prop :=
  ∀ n, P15412581075875883541.a n = A292465 n

end A292465

/-! ## A292465.P831599748891158299

`n*A114215(2*n+1)/2`
-/

namespace A292465.P831599748891158299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A114215 (2 * n + 1) : ℚ) / 2

end

end A292465.P831599748891158299

namespace A292465

/-- `n*A114215(2*n+1)/2` -/
def P831599748891158299.Spec : Prop :=
  ∀ n, P831599748891158299.a n = (A292465 n : ℚ)

end A292465

/-! ## A292465.P4226917308943281277

`lcm(A023607(n), A045925(n))`
-/

namespace A292465.P4226917308943281277
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A023607 n) (A045925 n)

end

end A292465.P4226917308943281277

namespace A292465

/-- `lcm(A023607(n), A045925(n))` -/
def P4226917308943281277.Spec : Prop :=
  ∀ n, (P4226917308943281277.a n : ℤ) = A292465 n

end A292465

/-! ## A292465.P2041400064256884945

`A238420(n+1)-A390581(n)`
-/

namespace A292465.P2041400064256884945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238420 (n + 1) - A390581 n

end

end A292465.P2041400064256884945

namespace A292465

/-- `A238420(n+1)-A390581(n)` -/
def P2041400064256884945.Spec : Prop :=
  ∀ n, P2041400064256884945.a n = A292465 n

end A292465

/-! ## A292465.P8709089104981733401

`A001654(n)*A005843(n)/2`
-/

namespace A292465.P8709089104981733401
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001654 n * A005843 n : ℚ) / 2

end

end A292465.P8709089104981733401

namespace A292465

/-- `A001654(n)*A005843(n)/2` -/
def P8709089104981733401.Spec : Prop :=
  ∀ n, P8709089104981733401.a n = (A292465 n : ℚ)

end A292465

/-! ## A292465.P15660954589219700235

`A064831(n)+A282464(n)-A001654(n)`
-/

namespace A292465.P15660954589219700235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064831 n + (A282464 n - A001654 n)

end

end A292465.P15660954589219700235

namespace A292465

/-- `A064831(n)+A282464(n)-A001654(n)` -/
def P15660954589219700235.Spec : Prop :=
  ∀ n, P15660954589219700235.a n = A292465 n

end A292465

/-! ## A292465.P12114401302907587739

`A027941(n)+A282464(n)-A064831(n)`
-/

namespace A292465.P12114401302907587739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027941 n + (A282464 n - A064831 n)

end

end A292465.P12114401302907587739

namespace A292465

/-- `A027941(n)+A282464(n)-A064831(n)` -/
def P12114401302907587739.Spec : Prop :=
  ∀ n, P12114401302907587739.a n = A292465 n

end A292465

/-! ## A292465.P10966959359136411258

`A045925(n)+A000071(n+1)*A045925(n)`
-/

namespace A292465.P10966959359136411258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045925 n + A000071 (n + 1) * A045925 n

end

end A292465.P10966959359136411258

namespace A292465

/-- `A045925(n)+A000071(n+1)*A045925(n)` -/
def P10966959359136411258.Spec : Prop :=
  ∀ n, P10966959359136411258.a n = A292465 n

/-- Found by the tactic `unfold_references`. -/
theorem P10966959359136411258.correct : P10966959359136411258.Spec := by
  intro n
  simp only [A292465, Nat.add_sub_cancel, A292465.P10966959359136411258.a, A292465.P16935977285169941183.a, A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A045925, A045925.P2609971174242523106.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A292465

/-! ## A292465.P15246325207452511710

`n*A120718(n)/3`
-/

namespace A292465.P15246325207452511710
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A120718 n : ℚ) / 3

end

end A292465.P15246325207452511710

namespace A292465

/-- `n*A120718(n)/3` -/
def P15246325207452511710.Spec : Prop :=
  ∀ n, P15246325207452511710.a n = (A292465 n : ℚ)

end A292465

/-! ## A292465.P11266264982849093793

`n²*A001654(n)/A028310(n)`
-/

namespace A292465.P11266264982849093793
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * A001654 n : ℚ) / (A028310 n : ℚ)

end

end A292465.P11266264982849093793

namespace A292465

/-- `n²*A001654(n)/A028310(n)` -/
def P11266264982849093793.Spec : Prop :=
  ∀ n, P11266264982849093793.a n = (A292465 n : ℚ)

end A292465

/-! ## A292465.P7455215850988096359

`A007502(n+1)*A045925(n)-A045925(n)²`
-/

namespace A292465.P7455215850988096359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007502 (n + 1) * A045925 n - A045925 n ^ 2

end

end A292465.P7455215850988096359

namespace A292465

/-- `A007502(n+1)*A045925(n)-A045925(n)²` -/
def P7455215850988096359.Spec : Prop :=
  ∀ n, P7455215850988096359.a n = A292465 n

/-- Found by the tactic `unfold_references`. -/
theorem P7455215850988096359.correct : P7455215850988096359.Spec := by
  intro n
  simp only [A292465, Nat.add_sub_cancel, A292465.P7455215850988096359.a, A292465.P16935977285169941183.a, A000045, A000045.P11838749114346432762.a, A007502, A007502.P10849111920373228728.a, A045925, A045925.P2609971174242523106.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A292465

/-! ## A292465.P11709601683300154042

`A023607(n)²-A023607(n)*A178521(n)`
-/

namespace A292465.P11709601683300154042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023607 n ^ 2 - A023607 n * A178521 n

end

end A292465.P11709601683300154042

namespace A292465

/-- `A023607(n)²-A023607(n)*A178521(n)` -/
def P11709601683300154042.Spec : Prop :=
  ∀ n, P11709601683300154042.a n = A292465 n

end A292465

/-! ## A292465.P2654659618305164808

`A023607(n)*A354044(n)-A023607(n)²`
-/

namespace A292465.P2654659618305164808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023607 n * A354044 n - A023607 n ^ 2

end

end A292465.P2654659618305164808

namespace A292465

/-- `A023607(n)*A354044(n)-A023607(n)²` -/
def P2654659618305164808.Spec : Prop :=
  ∀ n, P2654659618305164808.a n = A292465 n

/-- Found by the tactic `unfold_references`. -/
theorem P2654659618305164808.correct : P2654659618305164808.Spec := by
  intro n
  simp only [A292465, Nat.add_sub_cancel, A292465.P2654659618305164808.a, A292465.P16935977285169941183.a, A000045, A000045.P11838749114346432762.a, A023607, A023607.P1034350130520621684.a, A354044, A354044.P4446602008659164790.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A292465

/-! ## A292465.P12600178586320824323

`A045925(n)*A259546(n+1)/A000578(n+1)`
-/

namespace A292465.P12600178586320824323
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045925 n * A259546 (n + 1) : ℚ) / (A000578 (n + 1) : ℚ)

end

end A292465.P12600178586320824323

namespace A292465

/-- `A045925(n)*A259546(n+1)/A000578(n+1)` -/
def P12600178586320824323.Spec : Prop :=
  ∀ n, P12600178586320824323.a n = (A292465 n : ℚ)

end A292465

/-!
# A292468: Number of 4-regular maps with n vertices on the torus, up to orientation-preserving and orientation-reversing isomorphisms.

The programs for A292468, there is no canonical definition to state claims against.
-/

/-! ## A292468.P2764565096925399145

`A008619(∑[A208594(n+1)])`
-/

namespace A292468.P2764565096925399145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208594 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A292468.P2764565096925399145

/-!
# A292469: Let P be the sequence of distinct lattice points defined by the following rules: P(1) = (0,0), P(2) = (1,0), and for any n > 2, P(n) is the closest lattice point to P(n-1) such that the Z-coordinate of the cross product of the vectors (P(n-1), P(n)) and (P(n-1), P(j)) is strictly negative for j=1..n-2, and in case of a tie, P(n) maximizes the dot product of the vectors (P(n-2), P(n-1)) and (P(n-1), P(n)); a(n) = X-coordinate of P(n).

The programs for A292469, there is no canonical definition to state claims against.
-/

/-! ## A292469.P4612926641072666945

`A333487(A002265(n)!)+A293772(n+1)`
-/

namespace A292469.P4612926641072666945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333487 (Nat.factorial (A002265 n).toNat) + A293772 (n + 1)

end

end A292469.P4612926641072666945

/-! ## A292469.P872394980475880063

`A293772(n+1)+A260445(A051239(A014245(n+1)))`
-/

namespace A292469.P872394980475880063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293772 (n + 1) + A260445 (A051239 (A014245 (n + 1)).toNat).toNat

end

end A292469.P872394980475880063

/-! ## A292469.P13672997036583587648

`A293539(n+1)+A185284(2*n+5)`
-/

namespace A292469.P13672997036583587648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293539 (n + 1) + A185284 (2 * n + 5)

end

end A292469.P13672997036583587648

/-! ## A292469.P8978564546948749803

`A293680(n+1)+A080224(A004731(n))`
-/

namespace A292469.P8978564546948749803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293680 (n + 1) + A080224 (A004731 n).toNat

end

end A292469.P8978564546948749803

/-! ## A292469.P565837475854611553

`A293772(n+1)+A080224(A004731(n))`
-/

namespace A292469.P565837475854611553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293772 (n + 1) + A080224 (A004731 n).toNat

end

end A292469.P565837475854611553

/-!
# A292470: Let P be the sequence of distinct lattice points defined by the following rules: P(1) = (0,0), P(2) = (1,0), and for any n > 2, P(n) is the closest lattice point to P(n-1) such that P(n) is a vertex of the convex hull of the set of points {P(1), ..., P(n)}, and in case of a tie, P(n) maximizes the dot product of the vectors (P(n-2), P(n-1)) and (P(n-1), P(n)); a(n) = Y-coordinate of P(n).

The programs for A292470, there is no canonical definition to state claims against.
-/

/-! ## A292470.P9264556241868305137

`A293681(n+1)%A010943(n)`
-/

namespace A292470.P9264556241868305137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A293681 (n + 1)) (A010943 n)

end

end A292470.P9264556241868305137

/-! ## A292470.P3705512205266556163

`A293773(n+1)%A010943(n)`
-/

namespace A292470.P3705512205266556163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A293773 (n + 1)) (A010943 n)

end

end A292470.P3705512205266556163

/-! ## A292470.P701802399320754286

`A293681(∑[∑[A097479(n)]])`
-/

namespace A292470.P701802399320754286
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097479 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293681 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A292470.P701802399320754286

/-! ## A292470.P1099546169422155048

`A293540(A187829(n+1))`
-/

namespace A292470.P1099546169422155048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293540 (A187829 (n + 1)).toNat

end

end A292470.P1099546169422155048

/-!
# A292471: Primes that do not divide any 10-digit pandigital number (i.e. any value in A050278).

The programs for A292471, there is no canonical definition to state claims against.
-/

/-! ## A292471.P12931464964505072850

`A001748(A292703(n+1))/3`
-/

namespace A292471.P12931464964505072850
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (A292703 (n + 1)).toNat : ℚ) / 3

end

end A292471.P12931464964505072850

/-!
# A292473: Square array read by antidiagonals downwards: A(n,k) = k-th prime p such that A001222(2^p-1) = n.

The programs for A292473, there is no canonical definition to state claims against.
-/

/-! ## A292473.P4829150768581756497

`p?[A007733(p?[A246521(n+1)])]`
-/

namespace A292473.P4829150768581756497
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246521 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A292473.P4829150768581756497

/-! ## A292473.P4437221863728723883

`A045337(n+1)%A374869(A374895(n))`
-/

namespace A292473.P4437221863728723883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A045337 (n + 1)) (A374869 (A374895 n).toNat)

end

end A292473.P4437221863728723883

/-!
# A292474: Number of solutions to +-1 +- 5 +- 12 +- ... +- n*(3*n-1)/2 = 0.

The programs for A292474, there is no canonical definition to state claims against.
-/

/-! ## A292474.P14678788551865268990

`A014566(a(A085393(n)))*A292475(n)` with `a(0)=1`
-/

namespace A292474.P14678788551865268990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A014566 (a (A085393 n).toNat).toNat * A292475 n

end

end A292474.P14678788551865268990

/-!
# A292475: Number of solutions to 1 +- 5 +- 12 +- ... +- n*(3*n-1)/2 = 0.

The programs for A292475, there is no canonical definition to state claims against.
-/

/-! ## A292475.P8315070137433008944

`A292474(n+1)/2`
-/

namespace A292475.P8315070137433008944
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292474 (n + 1) : ℚ) / 2

end

end A292475.P8315070137433008944

/-! ## A292475.P8572476685936309297

`Δ[∑[A292474(n)]/2]`
-/

namespace A292475.P8572476685936309297
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292474 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A292475.P8572476685936309297

/-! ## A292475.P1048209110718208343

`A014682(A292474(n+1))`
-/

namespace A292475.P1048209110718208343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A292474 (n + 1)).toNat

end

end A292475.P1048209110718208343

/-! ## A292475.P3639791684138199252

`A001281(A292474(n+1))`
-/

namespace A292475.P3639791684138199252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A292474 (n + 1)).toNat

end

end A292475.P3639791684138199252

/-! ## A292475.P12280592267105002135

`A057979(A292474(n+1)+1)`
-/

namespace A292475.P12280592267105002135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (A292474 (n + 1) + 1).toNat

end

end A292475.P12280592267105002135

/-!
# A292476: Number of solutions to +-1 +- 3 +- 5 +- 7 +- ... +- (4*n-1) = 0.

The programs for A292476, there is no canonical definition to state claims against.
-/

/-! ## A292476.P5031226994925730416

`A367087(2*n)`
-/

namespace A292476.P5031226994925730416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367087 (2 * n)

end

end A292476.P5031226994925730416

/-!
# A292477: Square array A(n,k), n >= 0, k >= 2, read by antidiagonals: A(n,k) = [x^(k*n)] Product_{j>=0} 1/(1 - x^(k^j)).

The programs for A292477, there is no canonical definition to state claims against.
-/

/-! ## A292477.P6651671135724913514

`A089688(A099375(n)+1+n)`
-/

namespace A292477.P6651671135724913514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089688 (A099375 n + 1 + (n : ℤ)).toNat

end

end A292477.P6651671135724913514

/-! ## A292477.P11246924980677698112

`A130822(A171843(n+1))`
-/

namespace A292477.P11246924980677698112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130822 (A171843 (n + 1)).toNat

end

end A292477.P11246924980677698112

/-! ## A292477.P17540492186011718281

`A088519(A055450(n))`
-/

namespace A292477.P17540492186011718281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088519 (A055450 n).toNat

end

end A292477.P17540492186011718281

/-! ## A292477.P5554445999252192143

`A274011(A307393(n))`
-/

namespace A292477.P5554445999252192143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274011 (A307393 n).toNat

end

end A292477.P5554445999252192143

/-! ## A292477.P10661715580234570896

`A347643(A307665(n))`
-/

namespace A292477.P10661715580234570896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347643 (A307665 n).toNat

end

end A292477.P10661715580234570896

/-!
# A292478: p-INVERT of A010892, where p(S) = 1 - S - S^3.

The programs for A292478, the canonical program `A292478.P3139164558212990787` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292478 has offset 0).

The definition of A292478 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292478.P3139164558212990787

`ogf((1-2x+4x^2-2x^3+x^4)/(1-4x+8x^2-11x^3+8x^4-4x^5+x^6))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292478

/-- `ogf((1-2x+4x^2-2x^3+x^4)/(1-4x+8x^2-11x^3+8x^4-4x^5+x^6))` -/
def P3139164558212990787.Spec : Prop :=
  ∀ n, P3139164558212990787.a n = A292478 n

theorem P3139164558212990787.correct : P3139164558212990787.Spec := by
  intro n
  simp only [A292478]

end A292478

/-! ## A292478.P1779375162518696918

`A118759(A052101(n))+A000217(n)`
-/

namespace A292478.P1779375162518696918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 (A052101 n).toNat + A000217 n

end

end A292478.P1779375162518696918

namespace A292478

/-- `A118759(A052101(n))+A000217(n)` -/
def P1779375162518696918.Spec : Prop :=
  ∀ n, P1779375162518696918.a n = A292478 n

end A292478

/-! ## A292478.P16431870034326835737

`A002024(A055099(n))-A189718(n)`
-/

namespace A292478.P16431870034326835737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A055099 n).toNat - A189718 n

end

end A292478.P16431870034326835737

namespace A292478

/-- `A002024(A055099(n))-A189718(n)` -/
def P16431870034326835737.Spec : Prop :=
  ∀ n, P16431870034326835737.a n = A292478 n

end A292478

/-! ## A292478.P6202485865144777730

`or(A112609(n), A325031(A015128(n)))`
-/

namespace A292478.P6202485865144777730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A112609 n) (A325031 (A015128 n).toNat)

end

end A292478.P6202485865144777730

namespace A292478

/-- `or(A112609(n), A325031(A015128(n)))` -/
def P6202485865144777730.Spec : Prop :=
  ∀ n, P6202485865144777730.a n = A292478 n

end A292478

/-!
# A292479: p-INVERT of the positive squares, where p(S) = 1 - S^2.

The programs for A292479, the canonical program `A292479.P2903637936775036589` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292479 has offset 0).

The definition of A292479 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292479.P2903637936775036589

`ogf((x+2x^2+x^3)/(1-6x+14x^2-22x^3+14x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292479

/-- `ogf((x+2x^2+x^3)/(1-6x+14x^2-22x^3+14x^4-6x^5+x^6))` -/
def P2903637936775036589.Spec : Prop :=
  ∀ n, P2903637936775036589.a n = A292479 n

theorem P2903637936775036589.correct : P2903637936775036589.Spec := by
  intro n
  simp only [A292479]

end A292479

/-! ## A292479.P7138129513417445979

`∑[A033453(n)²]%A033453(n)`
-/

namespace A292479.P7138129513417445979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033453 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A033453 n)

end

end A292479.P7138129513417445979

namespace A292479

/-- `∑[A033453(n)²]%A033453(n)` -/
def P7138129513417445979.Spec : Prop :=
  ∀ n, P7138129513417445979.a n = A292479 n

end A292479

/-!
# A292480: p-INVERT of the odd positive integers, where p(S) = 1 - S^2.

The programs for A292480, the canonical program `A292480.P9661769759584606597` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292480 has offset 0).

The definition of A292480 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292480.P10219105823242609899

`ogf((x+2x^2+x^3)/(1-4x+5x^2-6x^3))`
-/

namespace A292480.P10219105823242609899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 1] [1, -4, 5, -6] n

end

end A292480.P10219105823242609899

namespace A292480

/-- `ogf((x+2x^2+x^3)/(1-4x+5x^2-6x^3))` -/
def P10219105823242609899.Spec : Prop :=
  ∀ n, P10219105823242609899.a n = A292480 n

/-- Found by the tactic `generating_function`. -/
theorem P10219105823242609899.correct : P10219105823242609899.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A292480, Nat.add_sub_cancel, A292480.P10219105823242609899.a, A292480.P9661769759584606597.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A292480

/-! ## A292480.P9661769759584606597

`4*a(n-1)-5*a(n-2)+6*a(n-3)` with `a(0)=0, a(1)=1, a(2)=6, a(3)=20`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292480

/-- `4*a(n-1)-5*a(n-2)+6*a(n-3)` -/
def P9661769759584606597.Spec : Prop :=
  ∀ n, P9661769759584606597.a n = A292480 n

theorem P9661769759584606597.correct : P9661769759584606597.Spec := by
  intro n
  simp only [A292480]

end A292480

/-! ## A292480.P10273063772843947491

`A114061(A329667(n))`
-/

namespace A292480.P10273063772843947491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114061 (A329667 n).toNat

end

end A292480.P10273063772843947491

namespace A292480

/-- `A114061(A329667(n))` -/
def P10273063772843947491.Spec : Prop :=
  ∀ n, P10273063772843947491.a n = A292480 n

end A292480

/-!
# A292481: p-INVERT of the odd positive integers, where p(S) = 1 - S^3.

The programs for A292481, the canonical program `A292481.P12997190495926539434` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292481 has offset 0).

The definition of A292481 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292481.P12997190495926539434

`ogf((x^2+3x^3+3x^4+x^5)/(1-6x+15x^2-21x^3+12x^4-9x^5))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292481

/-- `ogf((x^2+3x^3+3x^4+x^5)/(1-6x+15x^2-21x^3+12x^4-9x^5))` -/
def P12997190495926539434.Spec : Prop :=
  ∀ n, P12997190495926539434.a n = A292481 n

theorem P12997190495926539434.correct : P12997190495926539434.Spec := by
  intro n
  simp only [A292481]

end A292481

/-! ## A292481.P3374819568932184167

`A180670(n)-A257992(A180676(n))`
-/

namespace A292481.P3374819568932184167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180670 n - A257992 (A180676 n).toNat

end

end A292481.P3374819568932184167

namespace A292481

/-- `A180670(n)-A257992(A180676(n))` -/
def P3374819568932184167.Spec : Prop :=
  ∀ n, P3374819568932184167.a n = A292481 n

end A292481

/-! ## A292481.P5727854727632804658

`A180670(n)-A122203(A242523(n+2))`
-/

namespace A292481.P5727854727632804658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180670 n - A122203 (A242523 (n + 2)).toNat

end

end A292481.P5727854727632804658

namespace A292481

/-- `A180670(n)-A122203(A242523(n+2))` -/
def P5727854727632804658.Spec : Prop :=
  ∀ n, P5727854727632804658.a n = A292481 n

end A292481

/-!
# A292482: p-INVERT of the odd positive integers, where p(S) = (1 - S)^2.

The programs for A292482, the canonical program `A292482.P4908837358392580704` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292482 has offset 0).

The definition of A292482 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292482.P10124311088721222510

`ogf((2-3x-4x^2+x^3)/(1-6x+9x^2))`
-/

namespace A292482.P10124311088721222510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -3, -4, 1] [1, -6, 9] n

end

end A292482.P10124311088721222510

namespace A292482

/-- `ogf((2-3x-4x^2+x^3)/(1-6x+9x^2))` -/
def P10124311088721222510.Spec : Prop :=
  ∀ n, P10124311088721222510.a n = A292482 n

/-- Found by the tactic `generating_function`. -/
theorem P10124311088721222510.correct : P10124311088721222510.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A292482, Nat.add_sub_cancel, A292482.P10124311088721222510.a, A292482.P4908837358392580704.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A292482

/-! ## A292482.P4908837358392580704

`6*a(n-1)-9*a(n-2)` with `a(0)=2, a(1)=9, a(2)=32, a(3)=112`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292482

/-- `6*a(n-1)-9*a(n-2)` -/
def P4908837358392580704.Spec : Prop :=
  ∀ n, P4908837358392580704.a n = A292482 n

theorem P4908837358392580704.correct : P4908837358392580704.Spec := by
  intro n
  simp only [A292482]

end A292482

/-! ## A292482.P16219387108353925088

`round((n+4)*16*3^(n-3))`
-/

namespace A292482.P16219387108353925088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 4 : ℚ) * (16 * (3 : ℚ) ^ ((n : ℤ) - 3 : ℤ)))

end

end A292482.P16219387108353925088

namespace A292482

/-- `round((n+4)*16*3^(n-3))` -/
def P16219387108353925088.Spec : Prop :=
  ∀ n, P16219387108353925088.a n = A292482 n

end A292482

/-! ## A292482.P4213670107035242224

`∑{#}[n+1, A052156(#)*A052156(n-#+1)]`
-/

namespace A292482.P4213670107035242224
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A052156 k * A052156 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A292482.P4213670107035242224

namespace A292482

/-- `∑{#}[n+1, A052156(#)*A052156(n-#+1)]` -/
def P4213670107035242224.Spec : Prop :=
  ∀ n, P4213670107035242224.a n = A292482 n

end A292482

/-! ## A292482.P11640307105581211

`A008776(n)+A229587(n+1)/2`
-/

namespace A292482.P11640307105581211
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008776 n : ℚ) + (A229587 (n + 1) : ℚ) / 2

end

end A292482.P11640307105581211

namespace A292482

/-- `A008776(n)+A229587(n+1)/2` -/
def P11640307105581211.Spec : Prop :=
  ∀ n, P11640307105581211.a n = (A292482 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11640307105581211.correct : P11640307105581211.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292482] [A292482.P11640307105581211.a, A292482.P4908837358392580704.a] [A008776, A008776.P11088121667404015999.a, A229587, A229587.P6883557368480973696.a]

end A292482

/-! ## A292482.P7186945472645395434

`Δ[A034472(n)]+A229587(n+1)/2`
-/

namespace A292482.P7186945472645395434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034472 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) + (A229587 (n + 1) : ℚ) / 2

end

end A292482.P7186945472645395434

namespace A292482

/-- `Δ[A034472(n)]+A229587(n+1)/2` -/
def P7186945472645395434.Spec : Prop :=
  ∀ n, P7186945472645395434.a n = (A292482 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7186945472645395434.correct : P7186945472645395434.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292482] [A292482.P7186945472645395434.f1, A292482.P7186945472645395434.a, A292482.P4908837358392580704.a] [A034472, A034472.P6935477064191477456.a, A229587, A229587.P6883557368480973696.a]

end A292482

/-! ## A292482.P9245977297866925126

`A008776(n)+A268905(n+1)/12`
-/

namespace A292482.P9245977297866925126
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008776 n : ℚ) + (A268905 (n + 1) : ℚ) / 12

end

end A292482.P9245977297866925126

namespace A292482

/-- `A008776(n)+A268905(n+1)/12` -/
def P9245977297866925126.Spec : Prop :=
  ∀ n, P9245977297866925126.a n = (A292482 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9245977297866925126.correct : P9245977297866925126.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A292482] [A292482.P9245977297866925126.a, A292482.P4908837358392580704.a] [A008776, A008776.P11088121667404015999.a, A268905, A268905.P12227018069875594241.a]

end A292482

/-! ## A292482.P10616233231063282115

`Δ[Δ[A147720(∑[n+1]+2)]]`
-/

namespace A292482.P10616233231063282115
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147720 (∑ j ∈ Finset.range (n + 1), f3 j + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A292482.P10616233231063282115

namespace A292482

/-- `Δ[Δ[A147720(∑[n+1]+2)]]` -/
def P10616233231063282115.Spec : Prop :=
  ∀ n, P10616233231063282115.a n = A292482 n

end A292482

/-!
# A292483: p-INVERT of the odd positive integers, where p(S) = (1 - S)^3.

The programs for A292483, the canonical program `A292483.P7065241424802207096` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292483 has offset 0).

The definition of A292483 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292483.P7065241424802207096

`ogf((3-12x+7x^2+15x^3-6x^4+x^5)/(1-9x+27x^2-27x^3))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292483

/-- `ogf((3-12x+7x^2+15x^3-6x^4+x^5)/(1-9x+27x^2-27x^3))` -/
def P7065241424802207096.Spec : Prop :=
  ∀ n, P7065241424802207096.a n = A292483 n

theorem P7065241424802207096.correct : P7065241424802207096.Spec := by
  intro n
  simp only [A292483]

end A292483

/-!
# A292484: p-INVERT of the odd positive integers, where p(S) = 1 + S - S^2.

The programs for A292484, the canonical program `A292484.P3414937810203303973` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292484 has offset 0).

The definition of A292484 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292484.P3138329769534107217

`ogf((-1+2x+3x^2)/(1-3x+4x^2-7x^3+x^4))`
-/

namespace A292484.P3138329769534107217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 2, 3] [1, -3, 4, -7, 1] n

end

end A292484.P3138329769534107217

namespace A292484

/-- `ogf((-1+2x+3x^2)/(1-3x+4x^2-7x^3+x^4))` -/
def P3138329769534107217.Spec : Prop :=
  ∀ n, P3138329769534107217.a n = A292484 n

/-- Found by the tactic `generating_function`. -/
theorem P3138329769534107217.correct : P3138329769534107217.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A292484, Nat.add_sub_cancel, A292484.P3138329769534107217.a, A292484.P3414937810203303973.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A292484

/-! ## A292484.P3414937810203303973

`3*a(n-1)-4*a(n-2)+7*a(n-3)-a(n-4)` with `a(0)=-1, a(1)=-1, a(2)=4, a(3)=9`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292484

/-- `3*a(n-1)-4*a(n-2)+7*a(n-3)-a(n-4)` -/
def P3414937810203303973.Spec : Prop :=
  ∀ n, P3414937810203303973.a n = A292484 n

theorem P3414937810203303973.correct : P3414937810203303973.Spec := by
  intro n
  simp only [A292484]

end A292484

/-!
# A292485: p-INVERT of the odd positive integers, where p(S) = 1 - S - 2 S^2.

The programs for A292485, the canonical program `A292485.P2641135027105441342` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292485 has offset 0).

The definition of A292485 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292485.P647861193847036764

`ogf((1+x+3x^2+3x^3)/(1-5x+5x^2-7x^3-2x^4))`
-/

namespace A292485.P647861193847036764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 3, 3] [1, -5, 5, -7, -2] n

end

end A292485.P647861193847036764

namespace A292485

/-- `ogf((1+x+3x^2+3x^3)/(1-5x+5x^2-7x^3-2x^4))` -/
def P647861193847036764.Spec : Prop :=
  ∀ n, P647861193847036764.a n = A292485 n

/-- Found by the tactic `generating_function`. -/
theorem P647861193847036764.correct : P647861193847036764.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A292485, Nat.add_sub_cancel, A292485.P647861193847036764.a, A292485.P2641135027105441342.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A292485

/-! ## A292485.P2641135027105441342

`5*a(n-1)-5*a(n-2)+7*a(n-3)+2*a(n-4)` with `a(0)=1, a(1)=6, a(2)=28, a(3)=120`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292485

/-- `5*a(n-1)-5*a(n-2)+7*a(n-3)+2*a(n-4)` -/
def P2641135027105441342.Spec : Prop :=
  ∀ n, P2641135027105441342.a n = A292485 n

theorem P2641135027105441342.correct : P2641135027105441342.Spec := by
  intro n
  simp only [A292485]

end A292485

/-!
# A292486: p-INVERT of the odd positive integers, where p(S) = 1 - S - 3 S^2.

The programs for A292486, the canonical program `A292486.P13119666060761405248` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292486 has offset 0).

The definition of A292486 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292486.P8044055937390182230

`ogf((1+2x+5x^2+4x^3)/(1-5x+4x^2-9x^3-3x^4))`
-/

namespace A292486.P8044055937390182230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 5, 4] [1, -5, 4, -9, -3] n

end

end A292486.P8044055937390182230

namespace A292486

/-- `ogf((1+2x+5x^2+4x^3)/(1-5x+4x^2-9x^3-3x^4))` -/
def P8044055937390182230.Spec : Prop :=
  ∀ n, P8044055937390182230.a n = A292486 n

/-- Found by the tactic `generating_function`. -/
theorem P8044055937390182230.correct : P8044055937390182230.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A292486, Nat.add_sub_cancel, A292486.P8044055937390182230.a, A292486.P13119666060761405248.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A292486

/-! ## A292486.P13119666060761405248

`5*a(n-1)-4*a(n-2)+9*a(n-3)+3*a(n-4)` with `a(0)=1, a(1)=7, a(2)=36, a(3)=165`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292486

/-- `5*a(n-1)-4*a(n-2)+9*a(n-3)+3*a(n-4)` -/
def P13119666060761405248.Spec : Prop :=
  ∀ n, P13119666060761405248.a n = A292486 n

theorem P13119666060761405248.correct : P13119666060761405248.Spec := by
  intro n
  simp only [A292486]

end A292486

/-!
# A292487: p-INVERT of the odd positive integers, where p(S) = 1 - S - 4 S^2.

The programs for A292487, the canonical program `A292487.P6372046581206641056` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292487 has offset 0).

The definition of A292487 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292487.P2658486460323748735

`ogf((1+3x+7x^2+5x^3)/(1-5x+3x^2-11x^3-4x^4))`
-/

namespace A292487.P2658486460323748735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 7, 5] [1, -5, 3, -11, -4] n

end

end A292487.P2658486460323748735

namespace A292487

/-- `ogf((1+3x+7x^2+5x^3)/(1-5x+3x^2-11x^3-4x^4))` -/
def P2658486460323748735.Spec : Prop :=
  ∀ n, P2658486460323748735.a n = A292487 n

/-- Found by the tactic `generating_function`. -/
theorem P2658486460323748735.correct : P2658486460323748735.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A292487, Nat.add_sub_cancel, A292487.P2658486460323748735.a, A292487.P6372046581206641056.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A292487

/-! ## A292487.P6372046581206641056

`5*a(n-1)-3*a(n-2)+11*a(n-3)+4*a(n-4)` with `a(0)=1, a(1)=8, a(2)=44, a(3)=212`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292487

/-- `5*a(n-1)-3*a(n-2)+11*a(n-3)+4*a(n-4)` -/
def P6372046581206641056.Spec : Prop :=
  ∀ n, P6372046581206641056.a n = A292487 n

theorem P6372046581206641056.correct : P6372046581206641056.Spec := by
  intro n
  simp only [A292487]

end A292487

/-! ## A292487.P14065677871101219568

`∑{#}[n, C(n, #)*A049349(#+1)]`
-/

namespace A292487.P14065677871101219568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A049349 (k + 1)

end

end A292487.P14065677871101219568

namespace A292487

/-- `∑{#}[n, C(n, #)*A049349(#+1)]` -/
def P14065677871101219568.Spec : Prop :=
  ∀ n, P14065677871101219568.a n = A292487 n

end A292487

/-!
# A292488: p-INVERT of the odd positive integers, where p(S) = 1 - S - 5 S^2.

The programs for A292488, the canonical program `A292488.P4720127971573409499` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292488 has offset 0).

The definition of A292488 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292488.P13558607112683332355

`ogf((1+4x+9x^2+6x^3)/(1-5x+2x^2-13x^3-5x^4))`
-/

namespace A292488.P13558607112683332355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 9, 6] [1, -5, 2, -13, -5] n

end

end A292488.P13558607112683332355

namespace A292488

/-- `ogf((1+4x+9x^2+6x^3)/(1-5x+2x^2-13x^3-5x^4))` -/
def P13558607112683332355.Spec : Prop :=
  ∀ n, P13558607112683332355.a n = A292488 n

/-- Found by the tactic `generating_function`. -/
theorem P13558607112683332355.correct : P13558607112683332355.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A292488, Nat.add_sub_cancel, A292488.P13558607112683332355.a, A292488.P4720127971573409499.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A292488

/-! ## A292488.P4720127971573409499

`5*a(n-1)-2*a(n-2)+13*a(n-3)+5*a(n-4)` with `a(0)=1, a(1)=9, a(2)=52, a(3)=261`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292488

/-- `5*a(n-1)-2*a(n-2)+13*a(n-3)+5*a(n-4)` -/
def P4720127971573409499.Spec : Prop :=
  ∀ n, P4720127971573409499.a n = A292488 n

theorem P4720127971573409499.correct : P4720127971573409499.Spec := by
  intro n
  simp only [A292488]

end A292488

/-!
# A292489: p-INVERT of the odd positive integers, where p(S) = 1 - S - 6 S^2.

The programs for A292489, the canonical program `A292489.P15340138796997382126` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292489 has offset 0).

The definition of A292489 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292489.P15340138796997382126

`ogf((1+5x+11x^2+7x^3)/(1-5x+x^2-15x^3-6x^4))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292489

/-- `ogf((1+5x+11x^2+7x^3)/(1-5x+x^2-15x^3-6x^4))` -/
def P15340138796997382126.Spec : Prop :=
  ∀ n, P15340138796997382126.a n = A292489 n

theorem P15340138796997382126.correct : P15340138796997382126.Spec := by
  intro n
  simp only [A292489]

end A292489

/-!
# A292490: p-INVERT of the odd positive integers, where p(S) = 1 - S - 7 S^2.

The programs for A292490, the canonical program `A292490.P1922172420584406041` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292490 has offset 0).

The definition of A292490 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292490.P13634248417789446901

`ogf((1+6x+13x^2+8x^3)/(1-5x-17x^3-7x^4))`
-/

namespace A292490.P13634248417789446901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 13, 8] [1, -5, 0, -17, -7] n

end

end A292490.P13634248417789446901

namespace A292490

/-- `ogf((1+6x+13x^2+8x^3)/(1-5x-17x^3-7x^4))` -/
def P13634248417789446901.Spec : Prop :=
  ∀ n, P13634248417789446901.a n = A292490 n

/-- Found by the tactic `generating_function`. -/
theorem P13634248417789446901.correct : P13634248417789446901.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A292490, Nat.add_sub_cancel, A292490.P13634248417789446901.a, A292490.P1922172420584406041.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A292490

/-! ## A292490.P1922172420584406041

`5*a(n-1)+17*a(n-3)+7*a(n-4)` with `a(0)=1, a(1)=11, a(2)=68, a(3)=365`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292490

/-- `5*a(n-1)+17*a(n-3)+7*a(n-4)` -/
def P1922172420584406041.Spec : Prop :=
  ∀ n, (P1922172420584406041.a n : ℤ) = A292490 n

theorem P1922172420584406041.correct : P1922172420584406041.Spec := by
  intro n
  simp only [A292490]

end A292490

/-!
# A292491: p-INVERT of the odd positive integers, where p(S) = 1 + S - 2 S^2.

The programs for A292491, the canonical program `A292491.P3219195992307490914` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292491 has offset 0).

The definition of A292491 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292491.P1791861318703161288

`ogf((-1+3x+5x^2+x^3)/(1-3x+3x^2-9x^3))`
-/

namespace A292491.P1791861318703161288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 3, 5, 1] [1, -3, 3, -9] n

end

end A292491.P1791861318703161288

namespace A292491

/-- `ogf((-1+3x+5x^2+x^3)/(1-3x+3x^2-9x^3))` -/
def P1791861318703161288.Spec : Prop :=
  ∀ n, P1791861318703161288.a n = A292491 n

/-- Found by the tactic `generating_function`. -/
theorem P1791861318703161288.correct : P1791861318703161288.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A292491, Nat.add_sub_cancel, A292491.P1791861318703161288.a, A292491.P3219195992307490914.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A292491

/-! ## A292491.P3219195992307490914

`3*a(n-1)-3*a(n-2)+9*a(n-3)` with `a(0)=-1, a(1)=0, a(2)=8, a(3)=16`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292491

/-- `3*a(n-1)-3*a(n-2)+9*a(n-3)` -/
def P3219195992307490914.Spec : Prop :=
  ∀ n, P3219195992307490914.a n = A292491 n

theorem P3219195992307490914.correct : P3219195992307490914.Spec := by
  intro n
  simp only [A292491]

end A292491

/-!
# A292492: p-INVERT of the odd positive integers, where p(S) = 1 - S + S^2 - S^3.

The programs for A292492, the canonical program `A292492.P5531219747968483425` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292492 has offset 0).

The definition of A292492 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292492.P5531219747968483425

`ogf((1-4x+3x^2+7x^3+x^5)/(1-7x+19x^2-23x^3+8x^4-6x^5))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292492

/-- `ogf((1-4x+3x^2+7x^3+x^5)/(1-7x+19x^2-23x^3+8x^4-6x^5))` -/
def P5531219747968483425.Spec : Prop :=
  ∀ n, P5531219747968483425.a n = A292492 n

theorem P5531219747968483425.correct : P5531219747968483425.Spec := by
  intro n
  simp only [A292492]

end A292492

/-! ## A292492.P11312843297094051755

`A258025(A327699(n+1)+A214526(n+1))`
-/

namespace A292492.P11312843297094051755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258025 (A327699 (n + 1) + A214526 (n + 1)).toNat

end

end A292492.P11312843297094051755

namespace A292492

/-- `A258025(A327699(n+1)+A214526(n+1))` -/
def P11312843297094051755.Spec : Prop :=
  ∀ n, P11312843297094051755.a n = A292492 n

end A292492

/-!
# A292493: p-INVERT of the odd positive integers, where p(S) = 1 + S - 3 S^2.

The programs for A292493, the canonical program `A292493.P7331103760890561861` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292493 has offset 0).

The definition of A292493 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292493.P11305043821490230456

`ogf((-1+4x+7x^2+2x^3)/(1-3x+2x^2-11x^3-x^4))`
-/

namespace A292493.P11305043821490230456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 4, 7, 2] [1, -3, 2, -11, -1] n

end

end A292493.P11305043821490230456

namespace A292493

/-- `ogf((-1+4x+7x^2+2x^3)/(1-3x+2x^2-11x^3-x^4))` -/
def P11305043821490230456.Spec : Prop :=
  ∀ n, P11305043821490230456.a n = A292493 n

/-- Found by the tactic `generating_function`. -/
theorem P11305043821490230456.correct : P11305043821490230456.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A292493, Nat.add_sub_cancel, A292493.P11305043821490230456.a, A292493.P7331103760890561861.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A292493

/-! ## A292493.P7331103760890561861

`3*a(n-1)-2*a(n-2)+11*a(n-3)+a(n-4)` with `a(0)=-1, a(1)=1, a(2)=12, a(3)=25`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292493

/-- `3*a(n-1)-2*a(n-2)+11*a(n-3)+a(n-4)` -/
def P7331103760890561861.Spec : Prop :=
  ∀ n, P7331103760890561861.a n = A292493 n

theorem P7331103760890561861.correct : P7331103760890561861.Spec := by
  intro n
  simp only [A292493]

end A292493

/-!
# A292494: p-INVERT of the odd positive integers, where p(S) = 1 - S - S^2 - S^3.

The programs for A292494, the canonical program `A292494.P8813295894546045070` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A292494 has offset 0).

The definition of A292494 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A292494.P8813295894546045070

`ogf((1-2x+3x^2+3x^3+3x^5)/(1-7x+17x^2-23x^3+12x^4-6x^5-2x^6))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A292494

/-- `ogf((1-2x+3x^2+3x^3+3x^5)/(1-7x+17x^2-23x^3+12x^4-6x^5-2x^6))` -/
def P8813295894546045070.Spec : Prop :=
  ∀ n, P8813295894546045070.a n = A292494 n

theorem P8813295894546045070.correct : P8813295894546045070.Spec := by
  intro n
  simp only [A292494]

end A292494

/-! ## A292494.P2829271228012243465

`A008619(A094536(2*(n+1)))-A001006(n)`
-/

namespace A292494.P2829271228012243465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A094536 (2 * (n + 1))).toNat - A001006 n

end

end A292494.P2829271228012243465

namespace A292494

/-- `A008619(A094536(2*(n+1)))-A001006(n)` -/
def P2829271228012243465.Spec : Prop :=
  ∀ n, P2829271228012243465.a n = A292494 n

end A292494

/-!
# A292496: Number of solutions to +- 1^2 +- 3^2 +- 5^2 +- 7^2 +- ... +- (4*n-1)^2 = 0.

The programs for A292496, there is no canonical definition to state claims against.
-/

/-! ## A292496.P13908283220648293217

`(ceil(abs(sin(n)))+1)*A292497(n)`
-/

namespace A292496.P13908283220648293217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌈|Real.sin (n : ℝ)|⌉ + 1) * A292497 n

end

end A292496.P13908283220648293217

/-! ## A292496.P8137998652588366526

`A040000(n)*A292497(n)`
-/

namespace A292496.P8137998652588366526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A292497 n

end

end A292496.P8137998652588366526

/-! ## A292496.P14176280169038314598

`A292497(n)*A329683(n)`
-/

namespace A292496.P14176280169038314598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292497 n * A329683 n

end

end A292496.P14176280169038314598

/-! ## A292496.P12145194790151211167

`A036453(n+1)*A292497(n)`
-/

namespace A292496.P12145194790151211167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A292497 n

end

end A292496.P12145194790151211167

/-! ## A292496.P5840154924186811925

`A104435(n+1)*A292497(n)`
-/

namespace A292496.P5840154924186811925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104435 (n + 1) * A292497 n

end

end A292496.P5840154924186811925

/-! ## A292496.P12612006855050911141

`gcd(2, A000013(n))*A292497(n)`
-/

namespace A292496.P12612006855050911141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A000013 n) : ℤ) * A292497 n

end

end A292496.P12612006855050911141

/-! ## A292496.P16453183142186869699

`A036452(2*n+1)*A292497(n)`
-/

namespace A292496.P16453183142186869699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036452 (2 * n + 1) * A292497 n

end

end A292496.P16453183142186869699

/-! ## A292496.P2577823941804598270

`A176591(2*n+1)*A292497(n)`
-/

namespace A292496.P2577823941804598270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176591 (2 * n + 1) * A292497 n

end

end A292496.P2577823941804598270

/-! ## A292496.P9911575459945540631

`A020639(A037225(n))*A292497(n)`
-/

namespace A292496.P9911575459945540631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A037225 n).toNat * A292497 n

end

end A292496.P9911575459945540631

/-! ## A292496.P6260746217646605855

`A020639(A092346(n))*A292497(n)`
-/

namespace A292496.P6260746217646605855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A092346 n).toNat * A292497 n

end

end A292496.P6260746217646605855

/-! ## A292496.P11294019155355835098

`A060594(A000040(n+1))*A292497(n)`
-/

namespace A292496.P11294019155355835098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060594 (A000040 (n + 1)).toNat * A292497 n

end

end A292496.P11294019155355835098

/-! ## A292496.P13302777223720772453

`A077462(A008578(n+1))*A292497(n)`
-/

namespace A292496.P13302777223720772453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077462 (A008578 (n + 1)).toNat * A292497 n

end

end A292496.P13302777223720772453

/-! ## A292496.P6422470960660214089

`A077462(A020639(n+1))*A292497(n)`
-/

namespace A292496.P6422470960660214089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077462 (A020639 (n + 1)).toNat * A292497 n

end

end A292496.P6422470960660214089

/-! ## A292496.P1537376555561230278

`A060594(A060594(n+1)+1)*A292497(n)`
-/

namespace A292496.P1537376555561230278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060594 (A060594 (n + 1) + 1).toNat * A292497 n

end

end A292496.P1537376555561230278

/-!
# A292497: Number of solutions to 1^2 +- 3^2 +- 5^2 +- 7^2 +- ... +- (4*n-1)^2 = 0.

The programs for A292497, there is no canonical definition to state claims against.
-/

/-! ## A292497.P8383656649597020238

`ceil(A292496(n)/2)`
-/

namespace A292497.P8383656649597020238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A292496 n : ℚ) / 2⌉

end

end A292497.P8383656649597020238

/-! ## A292497.P7067108508475107815

`A292496(n)/A040000(n)`
-/

namespace A292497.P7067108508475107815
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292496 n : ℚ) / (A040000 n : ℚ)

end

end A292497.P7067108508475107815

/-! ## A292497.P18295114166356857322

`A292496(n)/A329683(n)`
-/

namespace A292497.P18295114166356857322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292496 n : ℚ) / (A329683 n : ℚ)

end

end A292497.P18295114166356857322

/-! ## A292497.P9010074296334213386

`A292496(n)/A036453(n+1)`
-/

namespace A292497.P9010074296334213386
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292496 n : ℚ) / (A036453 (n + 1) : ℚ)

end

end A292497.P9010074296334213386

/-! ## A292497.P2311855908705769737

`A292496(n)/A104435(n+1)`
-/

namespace A292497.P2311855908705769737
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292496 n : ℚ) / (A104435 (n + 1) : ℚ)

end

end A292497.P2311855908705769737

/-! ## A292497.P13834217691931495033

`A292496(n)/A040001(2*n)`
-/

namespace A292497.P13834217691931495033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292496 n : ℚ) / (A040001 (2 * n) : ℚ)

end

end A292497.P13834217691931495033

/-! ## A292497.P429172801672010585

`A292496(n)/gcd(2, A063865(n))`
-/

namespace A292497.P429172801672010585
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292496 n : ℚ) / (Int.gcd 2 (A063865 n) : ℚ)

end

end A292497.P429172801672010585

/-! ## A292497.P11938137813732535781

`A292496(n)/A014963(A001316(n))`
-/

namespace A292497.P11938137813732535781
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292496 n : ℚ) / (A014963 (A001316 n).toNat : ℚ)

end

end A292497.P11938137813732535781

/-! ## A292497.P14423265882444442101

`A292496(n)/A020639(A008574(n))`
-/

namespace A292497.P14423265882444442101
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292496 n : ℚ) / (A020639 (A008574 n).toNat : ℚ)

end

end A292497.P14423265882444442101

/-! ## A292497.P14652485781638525080

`A292496(n)/A020639(A037225(n))`
-/

namespace A292497.P14652485781638525080
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292496 n : ℚ) / (A020639 (A037225 n).toNat : ℚ)

end

end A292497.P14652485781638525080

/-! ## A292497.P5645261077758717513

`A292496(n)/A001227(A000040(n+1))`
-/

namespace A292497.P5645261077758717513
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292496 n : ℚ) / (A001227 (A000040 (n + 1)).toNat : ℚ)

end

end A292497.P5645261077758717513

/-! ## A292497.P15748811474269850944

`A292496(n)/A020639(A002322(n+1))`
-/

namespace A292497.P15748811474269850944
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292496 n : ℚ) / (A020639 (A002322 (n + 1)).toNat : ℚ)

end

end A292497.P15748811474269850944

/-!
# A292499: a(n) equals the sum of the Gaussian binomial coefficients [n,k] at q=n for n>=0.

The programs for A292499, there is no canonical definition to state claims against.
-/

/-! ## A292499.P7619819529880882114

`A135900(∑[2^n])+n`
-/

namespace A292499.P7619819529880882114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135900 (∑ j ∈ Finset.range (n + 1), f1 j) + (n : ℤ)

end

end A292499.P7619819529880882114

